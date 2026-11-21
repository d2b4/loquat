(** The cases of the stability of D5-Ind's declarative judgments under
    well-typed substitutions at the families and the telescopes: a
    family's formation, its constructors, its eliminator, ι and the
    three congruences, and the four rules of the telescope judgments.
    The telescopes' conclusions are Families/Rules.v's and
    Families/Congruence.v's at the substituted lists, and the families'
    cases are Families/RulesSubst.v's and Families/CongruenceSubst.v's
    instances under the substitution. The signature's declarations are
    scoped, a class taken from the context.

    Source: Written here, following the six cases of the families in the
    substitution of the scratch file Subst.v of the experiment
    "Inductive families on a small system"
    (docs/experiments/inductive-families.md, its batch 2), as
    MLTTTarget_Ind.TypingProperties.WeakeningCasesFamily gives them for
    weakening (docs/plans/d5-families.md, part (i7d4b)).

    System: MLTTTarget_Ind. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import GenericTyping DeclarativeInstances
  DeclarativeFamilyInstances.
From Loquat.MLTTTarget_Ind.TypingProperties Require Import WeakeningCasesFamily.
From Loquat.MLTTTarget.Families Require Import Schema Rules Congruence
  RulesSubst CongruenceSubst.

Import DeclarativeTypingData.

Section FamilySubst.
  Context {Σ : Signature} {HΣ : SignatureScoped}.

  (** The substitution's conclusions at the telescopes. *)
  Definition sb_tele Γ pre ts D := forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
    tele_ty (ta := de) Δ (map (subst1 σ) pre) (map (subst1 σ) ts)
      (mapi (fun j A => subst1 (upn_subst j σ) A) (length pre) D).

  Definition sb_tele_conv Γ pre ts us D := forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
    tele_conv (ta := de) Δ (map (subst1 σ) pre)
      (map (subst1 σ) ts) (map (subst1 σ) us)
      (mapi (fun j A => subst1 (upn_subst j σ) A) (length pre) D).

  Lemma sb_tele_nil Γ pre : sb_tele Γ pre nil nil.
  Proof. intros ????; exact tt. Qed.

  Lemma sb_tele_cons Γ pre t ts A D :
    (forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] : A[inst pre][σ]]) ->
    sb_tele Γ (pre ++ t :: nil) ts D -> sb_tele Γ pre (t :: ts) (A :: D).
  Proof.
    intros iht ihts Δ σ HΔ Hσ. apply tele_ty_cons_subst; [|now apply ihts].
    now apply iht.
  Qed.

  Lemma sb_tele_conv_nil Γ pre : sb_tele_conv Γ pre nil nil nil.
  Proof. intros ????; exact tt. Qed.

  Lemma sb_tele_conv_cons Γ pre t t' ts ts' A D :
    (forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] ≅ t'[σ] : A[inst pre][σ]]) ->
    sb_tele_conv Γ (pre ++ t :: nil) ts ts' D ->
    sb_tele_conv Γ pre (t :: ts) (t' :: ts') (A :: D).
  Proof.
    intros iht ihts Δ σ HΔ Hσ. apply tele_conv_cons_subst; [|now apply ihts].
    now apply iht.
  Qed.

  (** The families' rules. *)
  Lemma sb_ty_ind Γ d D ps ixs : nth_error Σ d = Some D ->
    sb_tele Γ nil ps (d_pars D) -> sb_tele Γ nil ixs (inst_tele ps (d_idx D)) ->
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- (tInd d ps ixs)[σ]].
  Proof.
    intros HD ihps ihixs Δ σ HΔ Hσ.
    eapply (fam_ind_subst Σ (FR := FamilyRules_Decl)); eauto using sig_scoped.
  Qed.

  Lemma sb_tm_con Γ d D k c ps xs :
    nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c ->
    sb_tele Γ nil ps (d_pars D) -> sb_tele Γ nil xs (inst_tele ps (arg_tele d D c)) ->
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
    [Δ |- (tCon d k ps xs)[σ] : (tInd d ps (con_ret c ps xs))[σ]].
  Proof.
    intros HD Hc ihps ihxs Δ σ HΔ Hσ.
    eapply (fam_con_subst Σ (FR := FamilyRules_Decl)); eauto using sig_scoped.
  Qed.

  Lemma sb_tm_elim Γ d D l ps P bs ixs t : nth_error Σ d = Some D ->
    sb_tele Γ nil ps (d_pars D) ->
    (forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- P[σ] : (motive_ty d D ps l)[σ]]) ->
    length bs = length (d_ctors D) ->
    (forall k c, nth_error (d_ctors D) k = Some c -> forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
       [Δ |- (nth k bs fam_dflt)[σ] : (branch_ty d D ps P k c)[σ]]) ->
    sb_tele Γ nil ixs (inst_tele ps (d_idx D)) ->
    (forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] : (tInd d ps ixs)[σ]]) ->
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
    [Δ |- (tElim d ps P bs ixs t)[σ] : (motive_at P ixs t)[σ]].
  Proof.
    intros HD ihps ihP Hbs ihbs ihixs iht Δ σ HΔ Hσ.
    eapply (fam_elim_subst Σ (FR := FamilyRules_Decl) Δ σ d D l); eauto using sig_scoped.
  Qed.

  Lemma sb_tmeq_iota Γ d D l k c ps P bs xs :
    nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c ->
    sb_tele Γ nil ps (d_pars D) ->
    (forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- P[σ] : (motive_ty d D ps l)[σ]]) ->
    length bs = length (d_ctors D) ->
    (forall k c, nth_error (d_ctors D) k = Some c -> forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
       [Δ |- (nth k bs fam_dflt)[σ] : (branch_ty d D ps P k c)[σ]]) ->
    sb_tele Γ nil xs (inst_tele ps (arg_tele d D c)) ->
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
    [Δ |- (tElim d ps P bs (con_ret c ps xs) (tCon d k ps xs))[σ]
      ≅ (iota_rhs d ps P bs k c xs)[σ] : (motive_at P (con_ret c ps xs) (tCon d k ps xs))[σ]].
  Proof.
    intros HD Hc ihps ihP Hbs ihbs ihxs Δ σ HΔ Hσ.
    eapply (fam_iota_subst Σ (FR := FamilyRules_Decl) Δ σ d D l); eauto using sig_scoped.
  Qed.

  (** The families' congruences. *)
  Lemma sb_tyeq_ind Γ d D ps ps' ixs ixs' : nth_error Σ d = Some D ->
    sb_tele_conv Γ nil ps ps' (d_pars D) ->
    sb_tele_conv Γ nil ixs ixs' (inst_tele ps (d_idx D)) ->
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- (tInd d ps ixs)[σ] ≅ (tInd d ps' ixs')[σ]].
  Proof.
    intros HD ihps ihixs Δ σ HΔ Hσ.
    eapply (fam_ind_cong_subst Σ (FC := FamilyCongruence_Decl)); eauto using sig_scoped.
  Qed.

  Lemma sb_tmeq_con Γ d D k c ps ps' xs xs' :
    nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c ->
    sb_tele_conv Γ nil ps ps' (d_pars D) ->
    sb_tele_conv Γ nil xs xs' (inst_tele ps (arg_tele d D c)) ->
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
    [Δ |- (tCon d k ps xs)[σ] ≅ (tCon d k ps' xs')[σ] : (tInd d ps (con_ret c ps xs))[σ]].
  Proof.
    intros HD Hc ihps ihxs Δ σ HΔ Hσ.
    eapply (fam_con_cong_subst Σ (FC := FamilyCongruence_Decl)); eauto using sig_scoped.
  Qed.

  Lemma sb_tmeq_elim Γ d D l ps ps' P P' bs bs' ixs ixs' t t' : nth_error Σ d = Some D ->
    sb_tele_conv Γ nil ps ps' (d_pars D) ->
    (forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
       [Δ |- P[σ] ≅ P'[σ] : (motive_ty d D ps l)[σ]]) ->
    length bs = length (d_ctors D) -> length bs' = length (d_ctors D) ->
    (forall k c, nth_error (d_ctors D) k = Some c -> forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
       [Δ |- (nth k bs fam_dflt)[σ] ≅ (nth k bs' fam_dflt)[σ] : (branch_ty d D ps P k c)[σ]]) ->
    sb_tele_conv Γ nil ixs ixs' (inst_tele ps (d_idx D)) ->
    (forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] ≅ t'[σ] : (tInd d ps ixs)[σ]]) ->
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] ->
    [Δ |- (tElim d ps P bs ixs t)[σ] ≅ (tElim d ps' P' bs' ixs' t')[σ]
      : (motive_at P ixs t)[σ]].
  Proof.
    intros HD ihps ihP Hbs Hbs' ihbs ihixs iht Δ σ HΔ Hσ.
    eapply (fam_elim_cong_subst Σ (FC := FamilyCongruence_Decl) Δ σ d D l);
      eauto using sig_scoped.
  Qed.

End FamilySubst.
