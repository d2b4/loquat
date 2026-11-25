(** The premises of the cases of the substitution theorem proved by
    induction on the declarative derivations, generic over the terms
    and over the judgments of one tag: the predicates it proves, one
    for each judgment; the variable case; a well-typed substitution
    lifted under a binder; the context of the motive of J and the
    substitution lifted over it; and the substitution of the type of
    the successor case of the recursor on the natural numbers. Each
    system keeps the tactics that close a rule's premises from the
    induction hypotheses, since they call its own simplification of
    substitutions, and the induction itself.

    Source: Written here, moved from D3's
    MLTTUniverses/TypingProperties/Substitution.v and the
    TypingProperties/SubstitutionPremises.v of MLTTTarget and
    MLTTTarget_Ind, which stated them before their inductions, with the
    terms made a parameter and the substitution's laws rewritten in
    place of AutoSubst's tactics; the variable case by the class
    SubstBaseProperties of LibLogRel's SubstProperties, the lifted
    substitution by LibLogRel's SubstBasics. elimSuccHypTy_subst is
    adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Nat.v at commit 9ca549d,
    elimSuccHypTy unfolded by LibLogRel's ElimSuccHypLaws.

    System: LibLogRel. Layer: syntactic metatheory.

    License: MIT; elimSuccHypTy_subst adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations
  GenericJudgments GenericProperties TypingBaseProperties
  SigIdTypeProperties SubstProperties SubstBasics.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  WellWeakening WellWeakeningLemmas ContextAccess PiLaws SigIdLaws
  ElimSuccLaws SubstLemmas.
Import UnscopedNotations.

Open Scope asubst_scope.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SubstPremises.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {RLaws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  (** The predicates proved by substitution, one for each judgment. *)

  Definition SbTy (Γ : list term) (A : term) :=
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- A[σ]].
  Definition SbTm (Γ : list term) (A t : term) :=
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] : A[σ]].
  Definition SbTyEq (Γ : list term) (A B : term) :=
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- A[σ] ≅ B[σ]].
  Definition SbTmEq (Γ : list term) (A t u : term) :=
    forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] ≅ u[σ] : A[σ]].

  Context `{!WfContextProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!SubstBaseProperties (term := term) (ta := ta)}.

  (** The variable case: a variable of the source context is sent to a
      term of its type. *)
  Lemma sb_var {Γ Δ σ n decl} : in_ctx Γ n decl -> [Δ |-s σ : Γ] ->
    [Δ |- σ n : decl[σ]].
  Proof.
    intros hin; revert Δ σ; induction hin as [Γ d|Γ n d d' hin ih];
      intros Δ σ hσ; inversion hσ as [|? ? ? hσ' ht]; subst.
    - eapply typing_meta_conv; [exact ht|].
      rewrite ren_as_subst, subst_comp; apply subst_ext; intros k.
      cbn; now rewrite subst_var.
    - eapply typing_meta_conv; [exact (ih _ (↑ >> σ) hσ')|].
      rewrite (ren_as_subst _ _), subst_comp; apply subst_ext; intros k.
      cbn; now rewrite subst_var.
  Qed.

  Context (subst_fun : (nat -> term) -> term -> term)
    (up_ren_fun : (nat -> nat) -> nat -> nat)
    (up_subst_fun : (nat -> term) -> nat -> term)
    {FLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}.

  (** A well-typed substitution lifted under a binder, at the systems'
      lifting of substitutions, the binder's type given by an
      equation. *)
  Lemma sb_lift {Γ Δ A A' σ} : [Δ |- A'] -> [Δ |-s σ : Γ] -> A[σ] = A' ->
    [Δ,, A' |-s up_subst_fun σ : Γ,, A].
  Proof.
    intros hA hσ <-.
    eapply well_subst_ext; [|exact (well_subst_lift A σ hA hσ)].
    intros n; rewrite (up_subst_fun_eq (up_subst_fun := up_subst_fun)).
    now destruct n.
  Qed.

  Context `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
    `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeProperties (term := term) (Prod := Prod) (Sig := Sig) (Id := Id)
      (ta := ta)}.

  (** The context of the motive of J, and the substitution lifted over
      it. *)

  Lemma sb_idElim_ctx {Γ Δ A x σ} : [|- Δ] -> [Δ |-s σ : Γ] -> SbTy Γ A ->
    SbTm Γ A x ->
    [|- Δ,, A[σ],, Id A[σ]⟨@wk1 _ _ _ Δ A[σ]⟩ x[σ]⟨@wk1 _ _ _ Δ A[σ]⟩ (Rel 0)].
  Proof.
    intros wΔ hσ ihA ihx.
    assert (hA : [Δ |- A[σ]]) by exact (ihA Δ σ wΔ hσ).
    assert (wΔA : [|- Δ,, A[σ]]) by exact (wfc_cons wΔ hA).
    apply (wfc_cons wΔA), wft_Id.
    - exact (wft_wk _ wΔA hA).
    - exact (ty_wk _ wΔA (ihx Δ σ wΔ hσ)).
    - rewrite wk1_ren_on, (Rel_ids (PLaws := PLaws)).
      apply sbp_var; [exact wΔA|constructor].
  Qed.

  Lemma sb_idElim_subst {Γ Δ A x σ} : [|- Δ] -> [Δ |-s σ : Γ] -> SbTy Γ A ->
    SbTm Γ A x ->
    [Δ,, A[σ],, Id A[σ]⟨@wk1 _ _ _ Δ A[σ]⟩ x[σ]⟨@wk1 _ _ _ Δ A[σ]⟩ (Rel 0) |-s
      up_subst_fun (up_subst_fun σ) :
      Γ,, A,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0)].
  Proof.
    intros wΔ hσ ihA ihx.
    pose proof (sb_idElim_ctx wΔ hσ ihA ihx) as hctx.
    eapply sb_lift.
    - exact (snd (sbp_cons _ _ hctx)).
    - eapply sb_lift; [exact (ihA Δ σ wΔ hσ)|exact hσ|reflexivity].
    - rewrite !wk1_ren_on, (Id_subst (SigIdLaws := SILaws)),
        !(shift_up_eq subst_fun up_ren_fun up_subst_fun),
        (Rel_subst (PiLaws := PLaws)),
        (up_subst_fun_eq (up_subst_fun := up_subst_fun)).
      now rewrite (Rel_ids (PLaws := PLaws)).
  Qed.

  (** The type of the successor case of the recursor, substituted. *)

  Context `{Nat : HasNat term} `{Succ : HasSucc term}
    (elimSuccHypTy : term -> term)
    {ESLaws : ElimSuccHypLaws (Rel := Rel) (Prod := Prod) (Nat := Nat)
      (Succ := Succ) elimSuccHypTy}.

  Local Notation tNat := (Nat : term).

  Hypothesis Nat_subst : forall σ : nat -> term, tNat[σ] = tNat.

  Lemma elimSuccHypTy_subst {P} σ :
    elimSuccHypTy P[up_subst_fun σ] = (elimSuccHypTy P)[σ].
  Proof.
    rewrite !(elimSuccHypTy_eq (elimSuccHypTy := elimSuccHypTy)),
      !(subst_prod (PLaws := PLaws) subst_fun up_ren_fun up_subst_fun),
      Nat_subst, (shift_up_eq subst_fun up_ren_fun up_subst_fun).
    do 3 f_equal.
    rewrite !subst_comp; apply subst_ext; intros [|k]; cbn.
    - rewrite (up_subst_fun_eq (up_subst_fun := up_subst_fun)); cbn.
      rewrite subst_var, Succ_subst, (Rel_subst (PiLaws := PLaws)),
        (up_subst_fun_eq (up_subst_fun := up_subst_fun)); cbn.
      now rewrite (Rel_ids (PLaws := PLaws)).
    - rewrite (up_subst_fun_eq (up_subst_fun := up_subst_fun)); cbn.
      rewrite subst_var, (up_subst_fun_eq (up_subst_fun := up_subst_fun)); cbn.
      unfold funcomp.
      rewrite ren_as_subst, subst_comp; apply subst_ext; intros j; cbn.
      now rewrite subst_var.
  Qed.

End SubstPremises.
