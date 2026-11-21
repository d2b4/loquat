(** The cases of the weakening of D5-Ind's declarative judgments at the
    families and the telescopes: a family's formation, its constructors,
    its eliminator, ι and the three congruences, and the four rules of
    the telescope judgments. A weakening's renaming is taken as a
    substitution, the telescopes' conclusions are Families/Rules.v's
    and Families/Congruence.v's at the substituted lists, and the
    families' cases are Families/RulesSubst.v's and
    Families/CongruenceSubst.v's instances under a substitution. The
    signature's declarations are scoped, a class taken from the context.

    Source: Written here, following the six cases of the families in the
    weakening and substitution of the scratch file Subst.v of the
    experiment "Inductive families on a small system"
    (docs/experiments/inductive-families.md, its batch 2), given each
    declaration's scoping (docs/plans/d5-families.md, part (i7d3)).

    System: MLTTTarget_Ind. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import GenericTyping DeclarativeInstances
  DeclarativeFamilyInstances.
From Loquat.MLTTTarget.Families Require Import Schema SchemaLaws Rules Congruence
  RulesSubst CongruenceSubst.
From Loquat.LibLogRel.Syntax Require Import SubstitutionLaws.

Import DeclarativeTypingData.

(** Every declaration of the signature is scoped: its types live under
    the variables their positions give, and no others. *)
Class SignatureScoped {Σ : Signature} : Prop :=
  sig_scoped : forall d D, nth_error Σ d = Some D -> decl_scoped D.

Section FamilyWk.
  Context {Σ : Signature} {HΣ : SignatureScoped}.

  (** A weakening's renaming, as a substitution. *)
  Definition wk_subst {Δ Γ} (ρ : Δ ≤ Γ) : nat -> term := ρ >> tRel.

  Lemma wk_as_subst {Δ Γ} (ρ : Δ ≤ Γ) t : t⟨ρ⟩ = t[wk_subst ρ].
  Proof. apply ren_as_subst. Qed.

  (** The weakening's conclusions at the telescopes. *)
  Definition wk_tele Γ pre ts D := forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    tele_ty (ta := de) Δ (map (subst1 (wk_subst ρ)) pre) (map (subst1 (wk_subst ρ)) ts)
      (mapi (fun j A => subst1 (upn_subst j (wk_subst ρ)) A) (length pre) D).

  Definition wk_tele_conv Γ pre ts us D := forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    tele_conv (ta := de) Δ (map (subst1 (wk_subst ρ)) pre)
      (map (subst1 (wk_subst ρ)) ts) (map (subst1 (wk_subst ρ)) us)
      (mapi (fun j A => subst1 (upn_subst j (wk_subst ρ)) A) (length pre) D).

  Lemma wk_tele_nil Γ pre : wk_tele Γ pre nil nil.
  Proof. intros ???; exact tt. Qed.

  Lemma wk_tele_cons Γ pre t ts A D :
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ |- t⟨ρ⟩ : A[inst pre]⟨ρ⟩]) ->
    wk_tele Γ (pre ++ t :: nil) ts D -> wk_tele Γ pre (t :: ts) (A :: D).
  Proof.
    intros iht ihts Δ ρ HΔ. apply tele_ty_cons_subst; [|now apply ihts].
    rewrite <- !wk_as_subst. now apply iht.
  Qed.

  Lemma wk_tele_conv_nil Γ pre : wk_tele_conv Γ pre nil nil nil.
  Proof. intros ???; exact tt. Qed.

  Lemma wk_tele_conv_cons Γ pre t t' ts ts' A D :
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ |- t⟨ρ⟩ ≅ t'⟨ρ⟩ : A[inst pre]⟨ρ⟩]) ->
    wk_tele_conv Γ (pre ++ t :: nil) ts ts' D ->
    wk_tele_conv Γ pre (t :: ts) (t' :: ts') (A :: D).
  Proof.
    intros iht ihts Δ ρ HΔ. apply tele_conv_cons_subst; [|now apply ihts].
    rewrite <- !wk_as_subst. now apply iht.
  Qed.

  (** The families' rules. *)
  Lemma wk_ty_ind Γ d D ps ixs : nth_error Σ d = Some D ->
    wk_tele Γ nil ps (d_pars D) -> wk_tele Γ nil ixs (inst_tele ps (d_idx D)) ->
    forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ |- (tInd d ps ixs)⟨ρ⟩].
  Proof.
    intros HD ihps ihixs Δ ρ HΔ. rewrite wk_as_subst.
    eapply (fam_ind_subst Σ (FR := FamilyRules_Decl)); eauto using sig_scoped.
  Qed.

  Lemma wk_tm_con Γ d D k c ps xs :
    nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c ->
    wk_tele Γ nil ps (d_pars D) -> wk_tele Γ nil xs (inst_tele ps (arg_tele d D c)) ->
    forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    [Δ |- (tCon d k ps xs)⟨ρ⟩ : (tInd d ps (con_ret c ps xs))⟨ρ⟩].
  Proof.
    intros HD Hc ihps ihxs Δ ρ HΔ. rewrite !wk_as_subst.
    eapply (fam_con_subst Σ (FR := FamilyRules_Decl)); eauto using sig_scoped.
  Qed.

  Lemma wk_tm_elim Γ d D l ps P bs ixs t : nth_error Σ d = Some D ->
    wk_tele Γ nil ps (d_pars D) ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ |- P⟨ρ⟩ : (motive_ty d D ps l)⟨ρ⟩]) ->
    length bs = length (d_ctors D) ->
    (forall k c, nth_error (d_ctors D) k = Some c -> forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
       [Δ |- (nth k bs fam_dflt)⟨ρ⟩ : (branch_ty d D ps P k c)⟨ρ⟩]) ->
    wk_tele Γ nil ixs (inst_tele ps (d_idx D)) ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ |- t⟨ρ⟩ : (tInd d ps ixs)⟨ρ⟩]) ->
    forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    [Δ |- (tElim d ps P bs ixs t)⟨ρ⟩ : (motive_at P ixs t)⟨ρ⟩].
  Proof.
    intros HD ihps ihP Hbs ihbs ihixs iht Δ ρ HΔ. rewrite !wk_as_subst.
    eapply (fam_elim_subst Σ (FR := FamilyRules_Decl) Δ (wk_subst ρ) d D l); eauto using sig_scoped.
    - rewrite <- !wk_as_subst. now apply ihP.
    - intros k c Hc. rewrite <- !wk_as_subst. now apply ihbs.
    - rewrite <- !wk_as_subst. now apply iht.
  Qed.

  Lemma wk_tmeq_iota Γ d D l k c ps P bs xs :
    nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c ->
    wk_tele Γ nil ps (d_pars D) ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ |- P⟨ρ⟩ : (motive_ty d D ps l)⟨ρ⟩]) ->
    length bs = length (d_ctors D) ->
    (forall k c, nth_error (d_ctors D) k = Some c -> forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
       [Δ |- (nth k bs fam_dflt)⟨ρ⟩ : (branch_ty d D ps P k c)⟨ρ⟩]) ->
    wk_tele Γ nil xs (inst_tele ps (arg_tele d D c)) ->
    forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    [Δ |- (tElim d ps P bs (con_ret c ps xs) (tCon d k ps xs))⟨ρ⟩
      ≅ (iota_rhs d ps P bs k c xs)⟨ρ⟩ : (motive_at P (con_ret c ps xs) (tCon d k ps xs))⟨ρ⟩].
  Proof.
    intros HD Hc ihps ihP Hbs ihbs ihxs Δ ρ HΔ. rewrite !wk_as_subst.
    eapply (fam_iota_subst Σ (FR := FamilyRules_Decl) Δ (wk_subst ρ) d D l); eauto using sig_scoped.
    - rewrite <- !wk_as_subst. now apply ihP.
    - intros k' c' Hc'. rewrite <- !wk_as_subst. now apply ihbs.
  Qed.

  (** The families' congruences. *)
  Lemma wk_tyeq_ind Γ d D ps ps' ixs ixs' : nth_error Σ d = Some D ->
    wk_tele_conv Γ nil ps ps' (d_pars D) ->
    wk_tele_conv Γ nil ixs ixs' (inst_tele ps (d_idx D)) ->
    forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ |- (tInd d ps ixs)⟨ρ⟩ ≅ (tInd d ps' ixs')⟨ρ⟩].
  Proof.
    intros HD ihps ihixs Δ ρ HΔ. rewrite !wk_as_subst.
    eapply (fam_ind_cong_subst Σ (FC := FamilyCongruence_Decl)); eauto using sig_scoped.
  Qed.

  Lemma wk_tmeq_con Γ d D k c ps ps' xs xs' :
    nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c ->
    wk_tele_conv Γ nil ps ps' (d_pars D) ->
    wk_tele_conv Γ nil xs xs' (inst_tele ps (arg_tele d D c)) ->
    forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    [Δ |- (tCon d k ps xs)⟨ρ⟩ ≅ (tCon d k ps' xs')⟨ρ⟩ : (tInd d ps (con_ret c ps xs))⟨ρ⟩].
  Proof.
    intros HD Hc ihps ihxs Δ ρ HΔ. rewrite !wk_as_subst.
    eapply (fam_con_cong_subst Σ (FC := FamilyCongruence_Decl)); eauto using sig_scoped.
  Qed.

  Lemma wk_tmeq_elim Γ d D l ps ps' P P' bs bs' ixs ixs' t t' : nth_error Σ d = Some D ->
    wk_tele_conv Γ nil ps ps' (d_pars D) ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ |- P⟨ρ⟩ ≅ P'⟨ρ⟩ : (motive_ty d D ps l)⟨ρ⟩]) ->
    length bs = length (d_ctors D) -> length bs' = length (d_ctors D) ->
    (forall k c, nth_error (d_ctors D) k = Some c -> forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
       [Δ |- (nth k bs fam_dflt)⟨ρ⟩ ≅ (nth k bs' fam_dflt)⟨ρ⟩ : (branch_ty d D ps P k c)⟨ρ⟩]) ->
    wk_tele_conv Γ nil ixs ixs' (inst_tele ps (d_idx D)) ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> [Δ |- t⟨ρ⟩ ≅ t'⟨ρ⟩ : (tInd d ps ixs)⟨ρ⟩]) ->
    forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    [Δ |- (tElim d ps P bs ixs t)⟨ρ⟩ ≅ (tElim d ps' P' bs' ixs' t')⟨ρ⟩
      : (motive_at P ixs t)⟨ρ⟩].
  Proof.
    intros HD ihps ihP Hbs Hbs' ihbs ihixs iht Δ ρ HΔ. rewrite !wk_as_subst.
    eapply (fam_elim_cong_subst Σ (FC := FamilyCongruence_Decl) Δ (wk_subst ρ) d D l);
      eauto using sig_scoped.
    - rewrite <- !wk_as_subst. now apply ihP.
    - intros k c Hc. rewrite <- !wk_as_subst. now apply ihbs.
    - rewrite <- !wk_as_subst. now apply iht.
  Qed.

End FamilyWk.
