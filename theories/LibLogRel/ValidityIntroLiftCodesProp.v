(** Validity of the computation rules of lifts, for the Prop-valued
    logical relations of D3 and D5, generic over the terms and over the
    relation: the lift of each code is valid-equal to the code of the
    next universe whose parts are the lifts of its parts
    ([VTmEq_Lift_code_U_prop] to [VTmEq_Lift_code_Id_prop]). The codes
    and the lift are variables; their substitution laws, the reductions
    of the lifts, the relation's laws and the validity of the codes, of
    lifts, of the decoding of a lift, of a code family's typing under a
    substitution and of a reduction on the left, which each system
    proves of its own relation, are hypotheses.

    Source: Written here, following the use of weak-head expansion for
    computation rules in LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Nat.v at commit 9ca549d,
    natElimZeroValid. Moved here from D3's
    Validity/Introductions/LiftCodes.v and its copy in MLTTTarget, with
    the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations GenericJudgments
  GenericProperties ValidityProp ValidityStructuralProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws FormerLaws.
Import UnscopedNotations.

Section ValidityIntroLiftCodesProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {subst_fun : (nat -> term) -> term -> term} {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    `{Sort : HasSort term} {FLaws : FormerLaws (Sort := Sort)} `{El : HasEl term}
    `{Lift : HasLift term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  (** The codes, as in ValidityIntroDecodingProp.v. *)
  Variable code_U : nat -> nat -> term.
  Variables code_Nat code_Empty : nat -> term.
  Variables code_Prod code_Sig : term -> term -> term.
  Variable code_Id : term -> term -> term -> term.

  Hypothesis El_subst : forall a (σ : nat -> term), (El a)[σ] = El a[σ].
  Hypothesis Lift_subst : forall a (σ : nat -> term), (Lift a)[σ] = Lift a[σ].
  Hypothesis code_U_subst : forall j k (σ : nat -> term), (code_U j k)[σ] = code_U j k.
  Hypothesis code_Nat_subst : forall j (σ : nat -> term), (code_Nat j)[σ] = code_Nat j.
  Hypothesis code_Empty_subst : forall j (σ : nat -> term), (code_Empty j)[σ] = code_Empty j.
  Hypothesis code_Prod_subst : forall a b (σ : nat -> term),
    (code_Prod a b)[σ] = code_Prod a[σ] b[up_subst_fun σ].
  Hypothesis code_Sig_subst : forall a b (σ : nat -> term),
    (code_Sig a b)[σ] = code_Sig a[σ] b[up_subst_fun σ].
  Hypothesis code_Id_subst : forall a x y (σ : nat -> term),
    (code_Id a x y)[σ] = code_Id a[σ] x[σ] y[σ].

  (** The reductions of the lift of each code. *)
  Hypothesis red_lift_U : forall {Γ j k}, [|- Γ] -> k < j ->
    [Γ |- Lift (code_U j k) ⤳* code_U (S j) k : Sort (S j)].
  Hypothesis red_lift_Nat : forall {Γ j}, [|- Γ] ->
    [Γ |- Lift (code_Nat j) ⤳* code_Nat (S j) : Sort (S j)].
  Hypothesis red_lift_Empty : forall {Γ j}, [|- Γ] ->
    [Γ |- Lift (code_Empty j) ⤳* code_Empty (S j) : Sort (S j)].
  Hypothesis red_lift_Prod : forall {Γ j a b}, [Γ |- a : Sort j] -> [El a :: Γ |- b : Sort j] ->
    [Γ |- Lift (code_Prod a b) ⤳* code_Prod (Lift a) (Lift b) : Sort (S j)].
  Hypothesis red_lift_Sig : forall {Γ j a b}, [Γ |- a : Sort j] -> [El a :: Γ |- b : Sort j] ->
    [Γ |- Lift (code_Sig a b) ⤳* code_Sig (Lift a) (Lift b) : Sort (S j)].
  Hypothesis red_lift_Id : forall {Γ j a x y},
    [Γ |- a : Sort j] -> [Γ |- x : El a] -> [Γ |- y : El a] ->
    [Γ |- Lift (code_Id a x y) ⤳* code_Id (Lift a) x y : Sort (S j)].

  (** The relation and the laws of it that the structural lemmas take. *)
  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.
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
  Hypothesis ty_cumu : forall {l l' Γ A B}, l <= l' -> RedTyEq l Γ A B -> RedTyEq l' Γ A B.
  Hypothesis tm_cumu : forall {l l' Γ t u A},
    l <= l' -> RedTmEq l Γ t u A A -> RedTmEq l' Γ t u A A.
  Hypothesis escape_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).

  Local Notation VCtx := (VCtx RedTyEq RedTmEq).
  Local Notation VCtxOk := (VCtxOk RedTyEq RedTmEq).
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

  (** The validity of the codes, of lifts, of the decoding of a lift, of
      the typing of a code family under a substitution and of a
      reduction on the left, which each system proves of its relation. *)
  Hypothesis code_U_valid : forall {l Γ j k}, VCtxOk Γ -> k < j -> j < l ->
    VTmEq l Γ (code_U j k) (code_U j k) (Sort j).
  Hypothesis code_Nat_valid : forall {l Γ j}, VCtxOk Γ -> j < l ->
    VTmEq l Γ (code_Nat j) (code_Nat j) (Sort j).
  Hypothesis code_Empty_valid : forall {l Γ j}, VCtxOk Γ -> j < l ->
    VTmEq l Γ (code_Empty j) (code_Empty j) (Sort j).
  Hypothesis code_Prod_valid : forall {l Γ j a a' b b'},
    VTmEq l Γ a a' (Sort j) -> VTmEq l (El a :: Γ) b b' (Sort j) -> j < l ->
    VTmEq l Γ (code_Prod a b) (code_Prod a' b') (Sort j).
  Hypothesis code_Sig_valid : forall {l Γ j a a' b b'},
    VTmEq l Γ a a' (Sort j) -> VTmEq l (El a :: Γ) b b' (Sort j) -> j < l ->
    VTmEq l Γ (code_Sig a b) (code_Sig a' b') (Sort j).
  Hypothesis code_Id_valid : forall {l Γ j a a' x x' y y'},
    VTmEq l Γ a a' (Sort j) -> VTmEq j Γ x x' (El a) -> VTmEq j Γ y y' (El a) -> j < l ->
    VTmEq l Γ (code_Id a x y) (code_Id a' x' y') (Sort j).
  Hypothesis Lift_valid : forall {l l' Γ j a a'}, S j < l' ->
    VTmEq l Γ a a' (Sort j) -> VTmEq l' Γ (Lift a) (Lift a') (Sort (S j)).
  Hypothesis El_Lift_valid : forall {l Γ j a a'},
    VTmEq l Γ a a' (Sort j) -> VTyEq j Γ (El (Lift a)) (El a').
  Hypothesis code_fam_ty : forall {l Γ j a b S S' Δ σ σ'},
    VTmEq l Γ a a (Sort j) -> VTmEq l (El a :: Γ) b b (Sort j) ->
    VCtx Γ S -> VCtx (El a :: Γ) S' -> S Δ σ σ' ->
    inhabited ([Δ |- a[σ] : Sort j] × [El a[σ] :: Δ |- b[up_subst_fun σ] : Sort j]).
  Hypothesis red_valid : forall {l Γ t t' u A S},
    VCtx Γ S -> VTmEq l Γ t u A ->
    (forall Δ σ σ', S Δ σ σ' -> inhabited ([Δ |- t'[σ] ⤳* t[σ] : A[σ]])) ->
    VTmEq l Γ t' u A.

  Local Notation VAt X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VLaws X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym)
    (@tm_trans) (@tm_conv)).

  (** ** Codes without parts *)

  Theorem VTmEq_Lift_code_U_prop {l Γ j k} :
    VCtxOk Γ -> k < j -> S j < l ->
    VTmEq l Γ (Lift (code_U j k)) (code_U (S j) k) (Sort (S j)).
  Proof.
    intros [S h] hk hl.
    apply (red_valid h (code_U_valid (ex_intro _ S h) (Nat.lt_lt_succ_r _ _ hk) hl)).
    intros Δ σ σ' hσ; destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    rewrite Lift_subst, !code_U_subst, (Sort_subst (FormerLaws := FLaws)).
    exact (inhabits (red_lift_U wfΔ hk)).
  Qed.

  Theorem VTmEq_Lift_code_Nat_prop {l Γ j} :
    VCtxOk Γ -> S j < l -> VTmEq l Γ (Lift (code_Nat j)) (code_Nat (S j)) (Sort (S j)).
  Proof.
    intros [S h] hl; apply (red_valid h (code_Nat_valid (ex_intro _ S h) hl)).
    intros Δ σ σ' hσ; destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    rewrite Lift_subst, !code_Nat_subst, (Sort_subst (FormerLaws := FLaws)).
    exact (inhabits (red_lift_Nat wfΔ)).
  Qed.

  Theorem VTmEq_Lift_code_Empty_prop {l Γ j} :
    VCtxOk Γ -> S j < l -> VTmEq l Γ (Lift (code_Empty j)) (code_Empty (S j)) (Sort (S j)).
  Proof.
    intros [S h] hl; apply (red_valid h (code_Empty_valid (ex_intro _ S h) hl)).
    intros Δ σ σ' hσ; destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    rewrite Lift_subst, !code_Empty_subst, (Sort_subst (FormerLaws := FLaws)).
    exact (inhabits (red_lift_Empty wfΔ)).
  Qed.

  (** ** Codes with parts *)

  (** The lift of a code family is a family over the decoding of the
      lifted code. *)
  Lemma VTmEq_Lift_fam_prop {l Γ j a b} :
    VTmEq l Γ a a (Sort j) -> VTmEq l (El a :: Γ) b b (Sort j) -> S j < l ->
    VTmEq l (El (Lift a) :: Γ) (Lift b) (Lift b) (Sort (S j)).
  Proof.
    intros ha hb hl.
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq ha) as [S h].
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq hb) as [S' h'].
    pose proof (VAt VTyEq_at_prop (VTyEq_sym_prop RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv) (El_Lift_valid ha)) h) as hEl.
    exact (VAt VTmEq_ctx_conv_prop h'
      (VLaws VCtx_conv_snoc_prop (@ty_trans) h h h' hEl) (Lift_valid hl hb)).
  Qed.

  Theorem VTmEq_Lift_code_Prod_prop {l Γ j a b} :
    VTmEq l Γ a a (Sort j) -> VTmEq l (El a :: Γ) b b (Sort j) -> S j < l ->
    VTmEq l Γ (Lift (code_Prod a b)) (code_Prod (Lift a) (Lift b)) (Sort (S j)).
  Proof.
    intros ha hb hl.
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq ha) as [S h].
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq hb) as [S' h'].
    apply (red_valid h
      (code_Prod_valid (Lift_valid hl ha) (VTmEq_Lift_fam_prop ha hb hl) hl)).
    intros Δ σ σ' hσ.
    destruct (code_fam_ty ha hb h h' hσ) as [[tya tyb]].
    rewrite Lift_subst, !code_Prod_subst, !Lift_subst, (Sort_subst (FormerLaws := FLaws)).
    exact (inhabits (red_lift_Prod tya tyb)).
  Qed.

  Theorem VTmEq_Lift_code_Sig_prop {l Γ j a b} :
    VTmEq l Γ a a (Sort j) -> VTmEq l (El a :: Γ) b b (Sort j) -> S j < l ->
    VTmEq l Γ (Lift (code_Sig a b)) (code_Sig (Lift a) (Lift b)) (Sort (S j)).
  Proof.
    intros ha hb hl.
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq ha) as [S h].
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq hb) as [S' h'].
    apply (red_valid h
      (code_Sig_valid (Lift_valid hl ha) (VTmEq_Lift_fam_prop ha hb hl) hl)).
    intros Δ σ σ' hσ.
    destruct (code_fam_ty ha hb h h' hσ) as [[tya tyb]].
    rewrite Lift_subst, !code_Sig_subst, !Lift_subst, (Sort_subst (FormerLaws := FLaws)).
    exact (inhabits (red_lift_Sig tya tyb)).
  Qed.

  Theorem VTmEq_Lift_code_Id_prop {l Γ j a x y} :
    VTmEq l Γ a a (Sort j) -> VTmEq j Γ x x (El a) -> VTmEq j Γ y y (El a) -> S j < l ->
    VTmEq l Γ (Lift (code_Id a x y)) (code_Id (Lift a) x y) (Sort (S j)).
  Proof.
    intros ha hx hy hl; destruct (VTmEq_ctx_prop RedTyEq RedTmEq ha) as [S h].
    pose proof (El_Lift_valid ha) as hEl.
    pose proof (VTmEq_cumu_prop RedTyEq RedTmEq (@ty_cumu) (@tm_cumu) (Nat.le_succ_diag_r j)
      (VLaws VTmEq_conv_prop (@ty_trans) hEl hx)) as hx'.
    pose proof (VTmEq_cumu_prop RedTyEq RedTmEq (@ty_cumu) (@tm_cumu) (Nat.le_succ_diag_r j)
      (VLaws VTmEq_conv_prop (@ty_trans) hEl hy)) as hy'.
    apply (red_valid h (code_Id_valid (Lift_valid hl ha) hx' hy' hl)).
    intros Δ σ σ' hσ.
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop ha h _ _ _ hσ))) as [[tya _ _]].
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop hx h _ _ _ hσ))) as [[tyx _ _]].
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop hy h _ _ _ hσ))) as [[tyy _ _]].
    rewrite (Sort_subst (FormerLaws := FLaws)) in tya; rewrite El_subst in tyx, tyy.
    rewrite Lift_subst, !code_Id_subst, Lift_subst, (Sort_subst (FormerLaws := FLaws)).
    exact (inhabits (red_lift_Id tya tyx tyy)).
  Qed.

End ValidityIntroLiftCodesProp.
