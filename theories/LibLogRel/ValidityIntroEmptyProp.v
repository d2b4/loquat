(** Validity of the empty type, for the Prop-valued logical relations
    of D3 and D5, generic over the terms and over the relation: in a
    valid context, the empty type is a valid type at every level
    ([VTyEq_empty_prop]), its code at a level is a valid term of the
    universe at that level ([VTmEq_code_prop]), and the eliminator maps
    valid arguments to valid results ([VTmEq_emptyElim_prop]). The
    relation's rules for the empty type, its code and its eliminator
    are hypotheses, which each system
    proves of its own relation; so are the substitution laws of the
    empty type and its code. The eliminator's is read from the class
    ElimLaws (Syntax/ElimLaws.v), of which each system has an instance.
    Of the relation's laws, its escape and those of the class RedRelPER
    are taken as the class RedRelLaws, and its weakening and last
    variable as the class RedRelWkVar (both in LogRelPropLaws.v).

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Empty.v at commit 9ca549d
    (emptyValid, emptyValidU, emptyElimCongValid). Moved here from D3's
    Validity/Introductions/Empty.v and its copy in MLTTTarget, with the
    terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments GenericProperties
  ValidityProp ValidityStructuralProp ValiditySubstitutionProp LogRelPropLaws.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws FormerLaws
  SubstLemmas WellWeakening PiLaws ElimLaws.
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
    `{Rel : HasRel term} `{NatElim : HasNatElim term}
    {ELaws : ElimLaws (Rel := Rel) (NatElim := NatElim) (EmptyElim := EmptyElim)}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Local Notation tEmpty := (Empty : term).

  (** The code of the empty type at each level. *)
  Variable code : nat -> term.

  Hypothesis Empty_subst : forall σ : nat -> term, tEmpty[σ] = tEmpty.
  Hypothesis code_subst : forall j (σ : nat -> term), (code j)[σ] = code j.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The laws ValidityStructuralProp and ValiditySubstitutionProp take. *)
  Context {RL : RedRelLaws RedTyEq RedTmEq} {RW : RedRelWkVar RedTyEq RedTmEq}.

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
  Local Notation VAt X := (X RedTyEq RedTmEq _).
  Local Notation VSym X := (X RedTyEq RedTmEq _).
  Local Notation VLaws X := (X RedTyEq RedTmEq _).
  Local Notation singleSubstComm' :=
    (@singleSubstComm' term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).
  Local Notation EmptyElim_subst :=
    (ElimLaws.subst_emptyElim subst_fun up_ren_fun up_subst_fun).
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
    pose proof (VAt VTyEq_subst1_prop (VLaws (VTyEq_refl_l_prop) hPQ)
      (VLaws VTmEq_trans_prop he (VSym VTmEq_sym_prop he))) as hPe.
    destruct (VTyEq_ctx_prop RedTyEq RedTmEq hPQ) as [S' h'].
    destruct he as [S [h he]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; split; [exact (VAt VTyEq_at_prop hPe h _ _ _ hσ)|].
    destruct (VLaws VCtx_up_prop h' h hσ) as [_ hup].
    destruct (rr_escape_ty (VAt VTyEq_at_prop hPQ h' _ _ _ hup)) as [[tyP tyQ cPQ]].
    destruct (he _ _ _ hσ) as [_ heσ].
    rewrite Empty_subst in tyP, tyQ, cPQ, heσ.
    rewrite singleSubstComm', !EmptyElim_subst.
    refine (tm_emptyElim tyP tyQ cPQ _ heσ).
    intros m m' hm; rewrite 2!up_single_subst.
    apply (VAt VTyEq_at_prop hPQ h'), (VAt VCtx_scons_prop (l := l) h' h hσ).
    rewrite Empty_subst; exact hm.
  Qed.

End ValidityIntroEmptyProp.
