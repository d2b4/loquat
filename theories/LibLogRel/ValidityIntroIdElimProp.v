(** Validity of the eliminator J of identity types, for the Prop-valued
    logical relations of D3 and D5, generic over the terms and over the
    relation: substituting valid terms into a motive valid over the
    context of J gives a valid type ([VTyEq_idElimMotive_subst_prop]),
    J maps valid arguments to valid results ([VTmEq_IdElim_prop]), and
    its β rule is valid ([VTmEq_IdElim_refl_prop]). The relation's rules
    for identity types and J, the laws of the validity modules the
    proofs read, the validity of reflexivity and of a reduction on the
    left, and the reduction of J at reflexivity are hypotheses, which
    each system proves of its own relation and typing; so are the
    substitution equations of identity types, reflexivity, J and the
    last type of the context of J's motive.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d
    (substIdElimMotive, IdElimValid, IdElimReflValid). Moved here from
    D3's Validity/Introductions/IdElim.v and its copy in MLTTTarget,
    with the terms and the relation made parameters. Validity here is
    homogeneous in contexts, so the right motive's typing over the right
    context comes from replacing the last two types of the motive's
    context ([VCtx_conv_snoc_prop]) rather than from heterogeneous
    validity; the β rule is closed under the reduction on the left
    ([red_valid]), where D3's file used the relation's closure under
    reduction at each substitution.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments GenericProperties
  ValidityProp ValidityStructuralProp ValiditySubstitutionProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws SubstLemmas WellWeakening.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section ValidityIntroIdElimProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {subst_fun : (nat -> term) -> term -> term} {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    `{Rel : HasRel term} `{Id : HasId term} `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Local Notation tId := (Id : term -> term -> term -> term).
  Local Notation tRefl := (Refl : term -> term -> term).
  Local Notation tIdElim := (IdElim : term -> term -> term -> term -> term -> term -> term).

  (** The last type of the context of J's motive. *)
  Local Notation idCtx Γ A x := (tId A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0)).

  Hypothesis Id_subst : forall A x y (σ : nat -> term), (tId A x y)[σ] = tId A[σ] x[σ] y[σ].
  Hypothesis Refl_subst : forall A x (σ : nat -> term), (tRefl A x)[σ] = tRefl A[σ] x[σ].
  Hypothesis IdElim_subst : forall A x P hr y e (σ : nat -> term),
    (tIdElim A x P hr y e)[σ] =
      tIdElim A[σ] x[σ] P[up_subst_fun (up_subst_fun σ)] hr[σ] y[σ] e[σ].
  Hypothesis idCtx_up : forall Γ Δ A x (σ : nat -> term),
    (idCtx Γ A x)[up_subst_fun σ] = idCtx Δ A[σ] x[σ].
  Hypothesis idCtx_scons : forall Γ A x z (σ : nat -> term),
    (idCtx Γ A x)[z .: σ] = tId A[σ] x[σ] z.
  Hypothesis idCtx_shift : forall Γ A x (σ : nat -> term),
    (idCtx Γ A x)[σ] = tId A[↑ >> σ] x[↑ >> σ] (σ 0).

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The laws of ValidityProp, ValidityStructuralProp and
      ValiditySubstitutionProp that the proofs read. *)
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
  Hypothesis escape_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
  Hypothesis var0 : forall {l Γ A A'}, RedTyEq l (A :: Γ) A' A' -> [A :: Γ |- A⟨↑⟩ ≅ A'] ->
    [Γ |- A] -> RedTmEq l (A :: Γ) (ids 0) (ids 0) A' A'.

  (** The relation's rules for identity types and J. *)
  Hypothesis ty_Id : forall {l Γ A A' x x' y y'},
    RedTyEq l Γ A A' -> RedTmEq l Γ x x' A A -> RedTmEq l Γ y y' A A ->
    RedTyEq l Γ (tId A x y) (tId A' x' y').
  Hypothesis tm_idElim : forall {l Γ A A' x x' P P' hr hr' y y' e e'},
    RedTyEq l Γ A A' -> RedTmEq l Γ x x' A A ->
    [Γ ,, A ,, idCtx Γ A x |- P] -> [Γ ,, A' ,, idCtx Γ A' x' |- P'] ->
    [Γ ,, A ,, idCtx Γ A x |- P ≅ P'] ->
    (forall z z' f f', RedTmEq l Γ z z' A A -> RedTmEq l Γ f f' (tId A x z) (tId A x z) ->
      RedTyEq l Γ P[f .: z..] P'[f' .: z'..]) ->
    RedTmEq l Γ hr hr' P[tRefl A x .: x..] P[tRefl A x .: x..] ->
    RedTmEq l Γ y y' A A -> RedTmEq l Γ e e' (tId A x y) (tId A x y) ->
    RedTmEq l Γ (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') P[e .: y..] P[e .: y..].

  (** The reduction of the β rule. *)
  Variable RedTm : list term -> term -> term -> term -> Type.
  Hypothesis red_idElimRefl : forall {Γ A x P hr y A' z},
    [Γ |- A] -> [Γ |- x : A] -> [Γ ,, A ,, idCtx Γ A x |- P] ->
    [Γ |- hr : P[tRefl A x .: x..]] -> [Γ |- y : A] -> [Γ |- A'] -> [Γ |- z : A] ->
    [Γ |- A ≅ A'] -> [Γ |- x ≅ y : A] -> [Γ |- x ≅ z : A] ->
    RedTm Γ (tIdElim A x P hr y (tRefl A' z)) hr P[tRefl A' z .: y..].

  Local Notation scons2_subst := (SubstLemmas.subst_scons2 subst_fun up_ren_fun up_subst_fun).
  Local Notation upup_scons2 :=
    (SubstLemmas.subst_upup_scons2 subst_fun up_ren_fun up_subst_fun).

  Local Notation VCtx := (VCtx RedTyEq RedTmEq).
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

  (** Reflexivity is valid, and validity is closed under a reduction on
      the left. *)
  Hypothesis refl_valid : forall {l Γ A A' x x'},
    VTyEq l Γ A A' -> VTmEq l Γ x x' A -> VTmEq l Γ (tRefl A x) (tRefl A' x') (tId A x x).
  Hypothesis red_valid : forall {l Γ t t' u A S},
    VCtx Γ S -> VTmEq l Γ t u A ->
    (forall Δ σ σ', S Δ σ σ' -> inhabited (RedTm Δ t'[σ] t[σ] A[σ])) ->
    VTmEq l Γ t' u A.

  Local Notation VAt X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VSym X := (X RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv)).
  Local Notation VLaws X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym)
    (@tm_trans) (@tm_conv)).
  Local Notation crefl := (VCtx_refl_l_prop RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_trans) (@tm_conv)).
  Local Notation csym := (VSym VCtx_sym_prop).
  Local Notation irrel := (VAt VCtx_irrel_prop).
  Local Notation VCtx_scons := (VAt VCtx_scons_prop).
  Local Notation VCtx_up := (VLaws VCtx_up_prop (@tm_wk) (@escape_ty) (@var0)).
  Local Notation VTyEq_at := (VAt VTyEq_at_prop).
  Local Notation VTmEq_at := (VAt VTmEq_at_prop).
  Local Notation VTyEq_refl_l := (VLaws VTyEq_refl_l_prop (@ty_trans)).
  Local Notation VTyEq_sym := (VSym VTyEq_sym_prop).
  Local Notation VTmEq_sym := (VSym VTmEq_sym_prop).
  Local Notation VTmEq_trans := (VLaws VTmEq_trans_prop).
  Local Notation VTmEq_conv := (VLaws VTmEq_conv_prop (@ty_trans)).

  (** Related substitutions extended by reducibly equal heads are
      related by the context of J's motive. *)
  Lemma VCtx_scons2_prop {l Γ A x S S1 S2 Δ σ σ' z z' f f'} :
    VCtx (Γ ,, A ,, idCtx Γ A x) S2 -> VCtx (Γ ,, A) S1 -> VCtx Γ S -> S Δ σ σ' ->
    RedTmEq l Δ z z' A[σ] A[σ] -> RedTmEq l Δ f f' (tId A[σ] x[σ] z) (tId A[σ] x[σ] z) ->
    S2 Δ (f .: (z .: σ)) (f' .: (z' .: σ')).
  Proof.
    intros h2 h1 h hσ hz hf.
    apply (VAt VCtx_scons_prop (l := l) h2 h1 (VCtx_scons h1 h hσ hz)).
    rewrite idCtx_scons; exact hf.
  Qed.

  (** The relations of the context of J's motive. *)
  Lemma VCtx_idElimMotive_inv_prop {Γ A B S2} :
    VCtx (Γ ,, A ,, B) S2 -> exists S1 S, VCtx (Γ ,, A) S1 /\ VCtx Γ S.
  Proof.
    intros h2; inversion h2 as [|Γ0 B0 l0 S1 S2' h1 hB hS2]; subst.
    inversion h1 as [|Γ0 A0 l0' S S1' h hA hS1]; subst.
    exists S1, S; exact (conj h1 h).
  Qed.

  Theorem VTyEq_idElimMotive_subst_prop {l Γ A x P P' y y' e e'} :
    VTyEq l (Γ ,, A ,, idCtx Γ A x) P P' -> VTmEq l Γ y y' A -> VTmEq l Γ e e' (tId A x y) ->
    VTyEq l Γ P[e .: y..] P'[e' .: y'..].
  Proof.
    intros [S2 [h2 hP]] hy he.
    destruct (VCtx_idElimMotive_inv_prop h2) as [S1 [S [h1 h]]].
    exists S; split; [exact h|]; intros Δ σ σ' hσ.
    rewrite 2!scons2_subst; apply hP.
    pose proof (proj2 (VTmEq_at he h _ _ _ hσ)) as heσ; rewrite Id_subst in heσ.
    exact (VCtx_scons2_prop h2 h1 h hσ (proj2 (VTmEq_at hy h _ _ _ hσ)) heσ).
  Qed.
  Theorem VTmEq_IdElim_prop {l Γ A A' x x' P P' hr hr' y y' e e'} :
    VTyEq l Γ A A' -> VTmEq l Γ x x' A ->
    VTyEq l (Γ ,, A ,, idCtx Γ A x) P P' ->
    VTmEq l Γ hr hr' P[tRefl A x .: x..] -> VTmEq l Γ y y' A ->
    VTmEq l Γ e e' (tId A x y) ->
    VTmEq l Γ (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e') P[e .: y..].
  Proof.
    intros hA hx hP hhr hy he.
    pose proof (VTyEq_idElimMotive_subst_prop (VTyEq_refl_l hP)
      (VTmEq_trans hy (VTmEq_sym hy)) (VTmEq_trans he (VTmEq_sym he))) as hPe.
    destruct (VTyEq_ctx_prop RedTyEq RedTmEq hP) as [S2 h2].
    destruct (VCtx_idElimMotive_inv_prop h2) as [S1 [S [h1 h]]].
    (** The right motive over the right context. *)
    pose proof (VLaws VCtx_conv_snoc_prop (@ty_trans) h h h1 (VTyEq_at hA h)) as h1'.
    assert (h2' : VCtx (Γ ,, A' ,, idCtx Γ A' x') S2).
    { apply (VLaws VCtx_conv_snoc_prop (@ty_trans) (l := l) h1 h1' h2).
      intros Δ σ σ' hσ.
      inversion h1 as [|Γ0 A0 l0 S0 S1' h0 hA0 hS1]; subst.
      destruct (proj1 (hS1 _ _ _) hσ) as [htl hhd].
      rewrite (irrel h0 h) in htl.
      rewrite !idCtx_shift.
      apply (ty_Id (VTyEq_at hA h _ _ _ htl) (proj2 (VTmEq_at hx h _ _ _ htl))).
      exact (tm_level hhd (VTyEq_at (VTyEq_refl_l hA) h _ _ _ (crefl h htl))). }
    pose proof (VAt VTyEq_ctx_conv_prop h2 h2' (VTyEq_refl_l (VTyEq_sym hP))) as hP'.
    exists S; split; [exact h|]; intros Δ σ σ' hσ.
    split; [exact (VTyEq_at hPe h _ _ _ hσ)|].
    (** The motives under the substitutions. *)
    destruct (VCtx_up h2 h1 (proj2 (VCtx_up h1 h hσ))) as [_ hup].
    destruct (escape_ty (VTyEq_at hP h2 _ _ _ hup)) as [[tyP _ cPP']].
    pose proof (crefl h (csym h hσ)) as hσ'.
    destruct (VCtx_up h2' h1' (proj2 (VCtx_up h1' h hσ'))) as [_ hup'].
    destruct (escape_ty (VTyEq_at hP' h2' _ _ _ hup')) as [[tyP' _ _]].
    rewrite (idCtx_up _ Δ) in tyP, cPP', tyP'.
    destruct (VTmEq_at hhr h _ _ _ hσ) as [_ hhrσ].
    destruct (VTmEq_at he h _ _ _ hσ) as [_ heσ].
    rewrite scons2_subst, <- upup_scons2, Refl_subst in hhrσ.
    rewrite Id_subst in heσ.
    rewrite scons2_subst, <- upup_scons2, !IdElim_subst.
    apply (tm_idElim (VTyEq_at hA h _ _ _ hσ) (proj2 (VTmEq_at hx h _ _ _ hσ)) tyP tyP' cPP');
      [| exact hhrσ | exact (proj2 (VTmEq_at hy h _ _ _ hσ)) | exact heσ].
    intros z z' f f' hz hf; rewrite 2!upup_scons2.
    exact (VTyEq_at hP h2 _ _ _ (VCtx_scons2_prop h2 h1 h hσ hz hf)).
  Qed.

  (** The β rule of J. *)
  Theorem VTmEq_IdElim_refl_prop {l Γ A A' x y z P hr} :
    VTyEq l Γ A A' -> VTmEq l Γ x y A -> VTmEq l Γ x z A ->
    VTyEq l (Γ ,, A ,, idCtx Γ A x) P P ->
    VTmEq l Γ hr hr P[tRefl A x .: x..] ->
    VTmEq l Γ (tIdElim A x P hr y (tRefl A' z)) hr P[tRefl A' z .: y..].
  Proof.
    intros hA hxy hxz hP hhr.
    pose proof (VTyEq_idElimMotive_subst_prop hP hxy (refl_valid hA hxz)) as hPeq.
    pose proof (VTmEq_conv (VTyEq_sym hPeq) hhr) as hhr'.
    destruct (VTyEq_ctx_prop RedTyEq RedTmEq hP) as [S2 h2].
    destruct (VCtx_idElimMotive_inv_prop h2) as [S1 [S [h1 h]]].
    apply (red_valid h hhr'); intros Δ σ σ' hσ.
    pose proof (crefl h hσ) as hσσ.
    destruct (VCtx_up h2 h1 (proj2 (VCtx_up h1 h hσσ))) as [_ hup].
    destruct (escape_ty (VTyEq_at hP h2 _ _ _ hup)) as [[tyP _ _]].
    rewrite (idCtx_up _ Δ) in tyP.
    destruct (escape_ty (VTyEq_at hA h _ _ _ hσσ)) as [[tyA tyA' cA]].
    destruct (escape_tm (proj2 (VTmEq_at hxy h _ _ _ hσσ))) as [[tyx tyy cxy]].
    destruct (escape_tm (proj2 (VTmEq_at hxz h _ _ _ hσσ))) as [[_ tyz cxz]].
    destruct (escape_tm (proj2 (VTmEq_at hhr h _ _ _ hσσ))) as [[tyhr _ _]].
    rewrite scons2_subst, <- upup_scons2, Refl_subst in tyhr.
    rewrite scons2_subst, <- upup_scons2, IdElim_subst, !Refl_subst.
    exact (inhabits (red_idElimRefl tyA tyx tyP tyhr tyy tyA' tyz cA cxy cxz)).
  Qed.
End ValidityIntroIdElimProp.
