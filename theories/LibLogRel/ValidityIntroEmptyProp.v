(** Validity of the empty type, for the Prop-valued logical relations
    of D3 and D5, generic over the terms and over the relation: in a
    valid context, the empty type is a valid type at every level
    ([VTyEq_empty_prop]), its code at a level is a valid term of the
    universe at that level ([VTmEq_code_prop]), and the eliminator maps
    valid arguments to valid results ([VTmEq_emptyElim_prop]). The
    relation's rules for the empty type, its code and its eliminator,
    and the laws that ValidityStructuralProp and
    ValiditySubstitutionProp take, are hypotheses, which each system
    proves of its own relation; so are the substitution laws of the
    empty type, its code and its eliminator.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Empty.v at commit 9ca549d
    (emptyValid, emptyValidU, emptyElimCongValid). Moved here from D3's
    Validity/Introductions/Empty.v and its copy in MLTTTarget, with the
    terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments GenericProperties
  ValidityProp ValidityStructuralProp ValiditySubstitutionProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws FormerLaws
  SubstLemmas WellWeakening.
Import UnscopedNotations.

Section ValidityIntroEmptyProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {subst_fun : (nat -> term) -> term -> term} {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    `{Sort : HasSort term} {FLaws : FormerLaws (Sort := Sort)}
    `{Empty : HasEmpty term} `{EmptyElim : HasEmptyElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Local Notation tEmpty := (Empty : term).

  (** The code of the empty type at each level. *)
  Variable code : nat -> term.

  Hypothesis Empty_subst : forall σ : nat -> term, tEmpty[σ] = tEmpty.
  Hypothesis code_subst : forall j (σ : nat -> term), (code j)[σ] = code j.
  Hypothesis EmptyElim_subst : forall P e (σ : nat -> term),
    (EmptyElim P e)[σ] = EmptyElim P[up_subst_fun σ] e[σ].

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The laws ValidityStructuralProp and ValiditySubstitutionProp take. *)
  Hypothesis tm_level : forall {l l' Γ t u A},
    RedTmEq l Γ t u A A -> RedTyEq l' Γ A A -> RedTmEq l' Γ t u A A.
  Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis ty_sym : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ B A.
  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_conv : forall {l l' Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis ty_trans : forall {l l' Γ A B C},
    RedTyEq l Γ A B -> RedTyEq l' Γ B C -> RedTyEq l Γ A C.
  Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ),
    [|- Δ] -> RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis var0 : forall {l Γ A A'}, RedTyEq l (A :: Γ) A' A' -> [A :: Γ |- A⟨↑⟩ ≅ A'] ->
    [Γ |- A] -> RedTmEq l (A :: Γ) (ids 0) (ids 0) A' A'.

  (** The relation's rules for the universe, the empty type, its code
      and its eliminator. *)
  Hypothesis ty_U : forall {l Γ j},
    [|- Γ] -> j < l -> RedTyEq l Γ (Sort j) (Sort j).
  Hypothesis ty_empty : forall {l Γ}, [|- Γ] -> RedTyEq l Γ tEmpty tEmpty.
  Hypothesis tm_code : forall {l Γ j},
    [|- Γ] -> j < l -> RedTmEq l Γ (code j) (code j) (Sort j) (Sort j).
  Hypothesis tm_emptyElim : forall {l Γ P Q e e'},
    [tEmpty :: Γ |- P] -> [tEmpty :: Γ |- Q] -> [tEmpty :: Γ |- P ≅ Q] ->
    (forall m m', RedTmEq l Γ m m' tEmpty tEmpty -> RedTyEq l Γ P[m..] Q[m'..]) ->
    RedTmEq l Γ e e' tEmpty tEmpty ->
    RedTmEq l Γ (EmptyElim P e) (EmptyElim Q e') P[e..] P[e..].

  Local Notation VCtxOk := (VCtxOk RedTyEq RedTmEq).
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation VAt X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VSym X := (X RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv)).
  Local Notation VLaws X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym)
    (@tm_trans) (@tm_conv)).
  Local Notation singleSubstComm' :=
    (@singleSubstComm' term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).
  Local Notation up_single_subst :=
    (@up_single_subst term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).

  Theorem VTyEq_empty_prop {l Γ} : VCtxOk Γ -> VTyEq l Γ tEmpty tEmpty.
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    rewrite !Empty_subst; exact (ty_empty wfΔ).
  Qed.

  Theorem VTmEq_code_prop {l Γ j} :
    VCtxOk Γ -> j < l -> VTmEq l Γ (code j) (code j) (Sort j).
  Proof.
    intros [S h] hj; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    rewrite !(Sort_subst (FormerLaws := FLaws)), !code_subst.
    split; [exact (ty_U wfΔ hj)|exact (tm_code wfΔ hj)].
  Qed.

  (** The eliminator. *)
  Theorem VTmEq_emptyElim_prop {l Γ P Q e e'} :
    VTyEq l (tEmpty :: Γ) P Q -> VTmEq l Γ e e' tEmpty ->
    VTmEq l Γ (EmptyElim P e) (EmptyElim Q e') P[e..].
  Proof.
    intros hPQ he.
    pose proof (VAt VTyEq_subst1_prop (VLaws (VTyEq_refl_l_prop) (@ty_trans) hPQ)
      (VLaws VTmEq_trans_prop he (VSym VTmEq_sym_prop he))) as hPe.
    destruct (VTyEq_ctx_prop RedTyEq RedTmEq hPQ) as [S' h'].
    destruct he as [S [h he]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; split; [exact (VAt VTyEq_at_prop hPe h _ _ _ hσ)|].
    destruct (VLaws VCtx_up_prop (@tm_wk) (@escape_ty) (@var0) h' h hσ) as [_ hup].
    destruct (escape_ty (VAt VTyEq_at_prop hPQ h' _ _ _ hup)) as [[tyP tyQ cPQ]].
    destruct (he _ _ _ hσ) as [_ heσ].
    rewrite Empty_subst in tyP, tyQ, cPQ, heσ.
    rewrite singleSubstComm', !EmptyElim_subst.
    refine (tm_emptyElim tyP tyQ cPQ _ heσ).
    intros m m' hm; rewrite 2!up_single_subst.
    apply (VAt VTyEq_at_prop hPQ h'), (VAt VCtx_scons_prop (l := l) h' h hσ).
    rewrite Empty_subst; exact hm.
  Qed.

End ValidityIntroEmptyProp.
