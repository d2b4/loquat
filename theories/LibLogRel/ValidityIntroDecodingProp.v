(** Validity of the codes of universes and of the computation rules of
    decoding, for the Prop-valued logical relations of D3 and D5,
    generic over the terms and over the relation: the code of a
    universe is a valid term of the universe above it
    ([VTmEq_code_U_prop]), and the decoding of each code is
    valid-convertible to the type it names ([VTyEq_El_code_U_prop] to
    [VTyEq_El_code_Id_prop]). The codes are variables, the reductions
    of their decodings and the relation's rules for the universe and
    its code are hypotheses, and so is the validity of the types the
    codes name, of decodings and of a reduction on the left, which each
    system proves of its own relation.

    Source: Written here, following the use of weak-head expansion for
    computation rules in LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Nat.v at commit 9ca549d,
    natElimZeroValid. Moved here from D3's
    Validity/Introductions/Decoding.v and its copy in MLTTTarget, with
    the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations GenericJudgments
  GenericProperties ValidityProp ValidityStructuralProp ValiditySubstitutionProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws FormerLaws
  WellWeakening.
Import UnscopedNotations.

Section ValidityIntroDecodingProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {subst_fun : (nat -> term) -> term -> term} {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    `{Sort : HasSort term} {FLaws : FormerLaws (Sort := Sort)} `{El : HasEl term}
    `{Nat : HasNat term} `{Empty : HasEmpty term} `{Prod : HasProd term}
    `{Sig : HasSig term} `{Id : HasId term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Local Notation tNat := (Nat : term).
  Local Notation tEmpty := (Empty : term).

  (** The codes: of the universe [k] in the universe [j], of ℕ and of
      the empty type in the universe [j], and of Π, Σ and identity
      types. *)
  Variable code_U : nat -> nat -> term.
  Variables code_Nat code_Empty : nat -> term.
  Variables code_Prod code_Sig : term -> term -> term.
  Variable code_Id : term -> term -> term -> term.

  Hypothesis El_subst : forall a (σ : nat -> term), (El a)[σ] = El a[σ].
  Hypothesis Nat_subst : forall σ : nat -> term, tNat[σ] = tNat.
  Hypothesis Empty_subst : forall σ : nat -> term, tEmpty[σ] = tEmpty.
  Hypothesis Prod_subst : forall A B (σ : nat -> term),
    (Prod A B)[σ] = Prod A[σ] B[up_subst_fun σ].
  Hypothesis Sig_subst : forall A B (σ : nat -> term),
    (Sig A B)[σ] = Sig A[σ] B[up_subst_fun σ].
  Hypothesis Id_subst : forall A x y (σ : nat -> term), (Id A x y)[σ] = Id A[σ] x[σ] y[σ].
  Hypothesis code_U_subst : forall j k (σ : nat -> term), (code_U j k)[σ] = code_U j k.
  Hypothesis code_Nat_subst : forall j (σ : nat -> term), (code_Nat j)[σ] = code_Nat j.
  Hypothesis code_Empty_subst : forall j (σ : nat -> term), (code_Empty j)[σ] = code_Empty j.
  Hypothesis code_Prod_subst : forall a b (σ : nat -> term),
    (code_Prod a b)[σ] = code_Prod a[σ] b[up_subst_fun σ].
  Hypothesis code_Sig_subst : forall a b (σ : nat -> term),
    (code_Sig a b)[σ] = code_Sig a[σ] b[up_subst_fun σ].
  Hypothesis code_Id_subst : forall a x y (σ : nat -> term),
    (code_Id a x y)[σ] = code_Id a[σ] x[σ] y[σ].

  (** The reductions of the decodings of the codes. *)
  Hypothesis red_El_U : forall {Γ j k}, [|- Γ] -> k < j -> [Γ |- El (code_U j k) ⤳* Sort k].
  Hypothesis red_El_Nat : forall {Γ j}, [|- Γ] -> [Γ |- El (code_Nat j) ⤳* tNat].
  Hypothesis red_El_Empty : forall {Γ j}, [|- Γ] -> [Γ |- El (code_Empty j) ⤳* tEmpty].
  Hypothesis red_El_Prod : forall {Γ j a b}, [Γ |- a : Sort j] -> [El a :: Γ |- b : Sort j] ->
    [Γ |- El (code_Prod a b) ⤳* Prod (El a) (El b)].
  Hypothesis red_El_Sig : forall {Γ j a b}, [Γ |- a : Sort j] -> [El a :: Γ |- b : Sort j] ->
    [Γ |- El (code_Sig a b) ⤳* Sig (El a) (El b)].
  Hypothesis red_El_Id : forall {Γ j a x y},
    [Γ |- a : Sort j] -> [Γ |- x : El a] -> [Γ |- y : El a] ->
    [Γ |- El (code_Id a x y) ⤳* Id (El a) x y].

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
  Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ),
    [|- Δ] -> RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis escape_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
  Hypothesis var0 : forall {l Γ A A'}, RedTyEq l (A :: Γ) A' A' -> [A :: Γ |- A⟨↑⟩ ≅ A'] ->
    [Γ |- A] -> RedTmEq l (A :: Γ) (ids 0) (ids 0) A' A'.

  (** The relation's rules for the universe and its code. *)
  Hypothesis ty_U : forall {l Γ j}, [|- Γ] -> j < l -> RedTyEq l Γ (Sort j) (Sort j).
  Hypothesis tm_code_U : forall {l Γ j k},
    [|- Γ] -> k < j -> j < l -> RedTmEq l Γ (code_U j k) (code_U j k) (Sort j) (Sort j).

  Local Notation VCtx := (VCtx RedTyEq RedTmEq).
  Local Notation VCtxOk := (VCtxOk RedTyEq RedTmEq).
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

  (** The validity of the types the codes name, of decodings and of a
      reduction on the left. *)
  Hypothesis U_valid : forall {l Γ j}, VCtxOk Γ -> j < l -> VTyEq l Γ (Sort j) (Sort j).
  Hypothesis nat_valid : forall {l Γ}, VCtxOk Γ -> VTyEq l Γ tNat tNat.
  Hypothesis empty_valid : forall {l Γ}, VCtxOk Γ -> VTyEq l Γ tEmpty tEmpty.
  Hypothesis prod_valid : forall {l Γ F F' G G'},
    VTyEq l Γ F F' -> VTyEq l (F :: Γ) G G' -> VTyEq l Γ (Prod F G) (Prod F' G').
  Hypothesis sig_valid : forall {l Γ F F' G G'},
    VTyEq l Γ F F' -> VTyEq l (F :: Γ) G G' -> VTyEq l Γ (Sig F G) (Sig F' G').
  Hypothesis Id_valid : forall {l Γ A A' x x' y y'},
    VTyEq l Γ A A' -> VTmEq l Γ x x' A -> VTmEq l Γ y y' A -> VTyEq l Γ (Id A x y) (Id A' x' y').
  Hypothesis El_valid : forall {l Γ j a a'}, VTmEq l Γ a a' (Sort j) -> VTyEq j Γ (El a) (El a').
  Hypothesis red_valid : forall {l Γ A A' B S},
    VCtx Γ S -> VTyEq l Γ A B ->
    (forall Δ σ σ', S Δ σ σ' -> inhabited ([Δ |- A'[σ] ⤳* A[σ]])) ->
    VTyEq l Γ A' B.

  Local Notation VAt X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VLaws X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym)
    (@tm_trans) (@tm_conv)).

  Theorem VTmEq_code_U_prop {l Γ j k} :
    VCtxOk Γ -> k < j -> j < l -> VTmEq l Γ (code_U j k) (code_U j k) (Sort j).
  Proof.
    intros [S h] hk hj; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    rewrite !(Sort_subst (FormerLaws := FLaws)), !code_U_subst.
    split; [exact (ty_U wfΔ hj)|exact (tm_code_U wfΔ hk hj)].
  Qed.

  (** ** Decoding of codes without parts *)

  Theorem VTyEq_El_code_U_prop {Γ j k} :
    VCtxOk Γ -> k < j -> VTyEq j Γ (El (code_U j k)) (Sort k).
  Proof.
    intros [S h] hk; apply (red_valid h (U_valid (ex_intro _ S h) hk)).
    intros Δ σ σ' hσ; destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    rewrite El_subst, code_U_subst, (Sort_subst (FormerLaws := FLaws)).
    exact (inhabits (red_El_U wfΔ hk)).
  Qed.

  Theorem VTyEq_El_code_Nat_prop {l Γ j} :
    VCtxOk Γ -> VTyEq l Γ (El (code_Nat j)) tNat.
  Proof.
    intros [S h]; apply (red_valid h (nat_valid (ex_intro _ S h))).
    intros Δ σ σ' hσ; destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    rewrite El_subst, code_Nat_subst, Nat_subst.
    exact (inhabits (red_El_Nat wfΔ)).
  Qed.

  Theorem VTyEq_El_code_Empty_prop {l Γ j} :
    VCtxOk Γ -> VTyEq l Γ (El (code_Empty j)) tEmpty.
  Proof.
    intros [S h]; apply (red_valid h (empty_valid (ex_intro _ S h))).
    intros Δ σ σ' hσ; destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    rewrite El_subst, code_Empty_subst, Empty_subst.
    exact (inhabits (red_El_Empty wfΔ)).
  Qed.

  (** ** Decoding of codes with parts *)

  (** The typing of a code family under a substitution. *)
  Lemma VTmEq_code_fam_ty_prop {l Γ j a b S S' Δ σ σ'} :
    VTmEq l Γ a a (Sort j) -> VTmEq l (El a :: Γ) b b (Sort j) ->
    VCtx Γ S -> VCtx (El a :: Γ) S' -> S Δ σ σ' ->
    inhabited ([Δ |- a[σ] : Sort j] × [El a[σ] :: Δ |- b[up_subst_fun σ] : Sort j]).
  Proof.
    intros ha hb h h' hσ.
    destruct (VLaws VCtx_up_prop (@tm_wk) (@escape_ty) (@var0) h' h hσ) as [_ hup].
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop ha h _ _ _ hσ))) as [[tya _ _]].
    pose proof (VCtx_refl_l_prop RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_trans) (@tm_conv)
      h' hup) as hup'.
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop hb h' _ _ _ hup'))) as [[tyb _ _]].
    rewrite (Sort_subst (FormerLaws := FLaws)) in tya, tyb; rewrite El_subst in tyb.
    exact (inhabits (tya, tyb)).
  Qed.

  Theorem VTyEq_El_code_Prod_prop {l Γ j a b} :
    VTmEq l Γ a a (Sort j) -> VTmEq l (El a :: Γ) b b (Sort j) ->
    VTyEq j Γ (El (code_Prod a b)) (Prod (El a) (El b)).
  Proof.
    intros ha hb.
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq ha) as [S h].
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq hb) as [S' h'].
    apply (red_valid h (prod_valid (El_valid ha) (El_valid hb))).
    intros Δ σ σ' hσ.
    destruct (VTmEq_code_fam_ty_prop ha hb h h' hσ) as [[tya tyb]].
    rewrite El_subst, code_Prod_subst, Prod_subst, El_subst, El_subst.
    exact (inhabits (red_El_Prod tya tyb)).
  Qed.

  Theorem VTyEq_El_code_Sig_prop {l Γ j a b} :
    VTmEq l Γ a a (Sort j) -> VTmEq l (El a :: Γ) b b (Sort j) ->
    VTyEq j Γ (El (code_Sig a b)) (Sig (El a) (El b)).
  Proof.
    intros ha hb.
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq ha) as [S h].
    destruct (VTmEq_ctx_prop RedTyEq RedTmEq hb) as [S' h'].
    apply (red_valid h (sig_valid (El_valid ha) (El_valid hb))).
    intros Δ σ σ' hσ.
    destruct (VTmEq_code_fam_ty_prop ha hb h h' hσ) as [[tya tyb]].
    rewrite El_subst, code_Sig_subst, Sig_subst, El_subst, El_subst.
    exact (inhabits (red_El_Sig tya tyb)).
  Qed.

  Theorem VTyEq_El_code_Id_prop {l Γ j a x y} :
    VTmEq l Γ a a (Sort j) -> VTmEq j Γ x x (El a) -> VTmEq j Γ y y (El a) ->
    VTyEq j Γ (El (code_Id a x y)) (Id (El a) x y).
  Proof.
    intros ha hx hy; destruct (VTmEq_ctx_prop RedTyEq RedTmEq ha) as [S h].
    apply (red_valid h (Id_valid (El_valid ha) hx hy)).
    intros Δ σ σ' hσ.
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop ha h _ _ _ hσ))) as [[tya _ _]].
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop hx h _ _ _ hσ))) as [[tyx _ _]].
    destruct (escape_tm (proj2 (VAt VTmEq_at_prop hy h _ _ _ hσ))) as [[tyy _ _]].
    rewrite (Sort_subst (FormerLaws := FLaws)) in tya; rewrite El_subst in tyx, tyy.
    rewrite El_subst, code_Id_subst, Id_subst, El_subst.
    exact (inhabits (red_El_Id tya tyx tyy)).
  Qed.

End ValidityIntroDecodingProp.
