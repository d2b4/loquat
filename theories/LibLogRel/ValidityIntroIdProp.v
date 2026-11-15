(** Validity of identity types, for the Prop-valued logical relations
    of D3 and D5, generic over the terms and over the relation: the
    identity type of valid endpoints is a valid type ([VTyEq_Id_prop]),
    reflexivity at a valid endpoint is a valid term of it
    ([VTmEq_refl_prop]), and the code of identity types at a valid code
    and endpoints is a valid term of the universe ([VTmEq_code_Id_prop]).
    The relation's rules for the universe, identity types, reflexivity
    and the code, and the laws that ValidityStructuralProp takes, are
    hypotheses, which each system proves of its own relation; so are
    the substitution laws of identity types, reflexivity, decodings and
    the code.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d (IdValid,
    IdValidU, reflValid). Moved here from D3's
    Validity/Introductions/Id.v and its copy in MLTTTarget, with the
    terms and the relation made parameters. The code takes its
    endpoints at the level of its universe.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations ValidityProp
  ValidityStructuralProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws FormerLaws.
Import UnscopedNotations.

Section ValidityIntroIdProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Sort : HasSort term} {FLaws : FormerLaws (Sort := Sort)} `{El : HasEl term}
    `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag} `{!WfContext term ta}.

  (** The code of identity types, at a code and two endpoints. *)
  Variable code : term -> term -> term -> term.

  Hypothesis Id_subst : forall A x y (σ : nat -> term), (Id A x y)[σ] = Id A[σ] x[σ] y[σ].
  Hypothesis Refl_subst : forall A x (σ : nat -> term), (Refl A x)[σ] = Refl A[σ] x[σ].
  Hypothesis El_subst : forall a (σ : nat -> term), (El a)[σ] = El a[σ].
  Hypothesis code_subst : forall a x y (σ : nat -> term),
    (code a x y)[σ] = code a[σ] x[σ] y[σ].

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The laws ValidityStructuralProp takes. *)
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

  (** The relation's rules for the universe, identity types,
      reflexivity and the code. *)
  Hypothesis ty_U : forall {l Γ j},
    [|- Γ] -> j < l -> RedTyEq l Γ (Sort j) (Sort j).
  Hypothesis ty_Id : forall {l Γ A A' x x' y y'},
    RedTyEq l Γ A A' -> RedTmEq l Γ x x' A A -> RedTmEq l Γ y y' A A ->
    RedTyEq l Γ (Id A x y) (Id A' x' y').
  Hypothesis tm_refl : forall {l Γ A A' x x'},
    RedTyEq l Γ A A' -> RedTmEq l Γ x x' A A ->
    RedTmEq l Γ (Refl A x) (Refl A' x') (Id A x x) (Id A x x).
  Hypothesis tm_code : forall {l Γ j a a' x x' y y'},
    j < l -> RedTmEq l Γ a a' (Sort j) (Sort j) ->
    RedTmEq j Γ x x' (El a) (El a) -> RedTmEq j Γ y y' (El a) (El a) ->
    RedTmEq l Γ (code a x y) (code a' x' y') (Sort j) (Sort j).

  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation VAt X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation VSym X := (X RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv)).
  Local Notation VLaws X := (X RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym)
    (@tm_trans) (@tm_conv)).

  Theorem VTyEq_Id_prop {l Γ A A' x x' y y'} :
    VTyEq l Γ A A' -> VTmEq l Γ x x' A -> VTmEq l Γ y y' A ->
    VTyEq l Γ (Id A x y) (Id A' x' y').
  Proof.
    intros [S [h hA]] hx hy; exists S; split; [exact h|].
    intros Δ σ σ' hσ; rewrite !Id_subst.
    exact (ty_Id (hA _ _ _ hσ) (proj2 (VAt VTmEq_at_prop hx h _ _ _ hσ))
      (proj2 (VAt VTmEq_at_prop hy h _ _ _ hσ))).
  Qed.

  Theorem VTmEq_refl_prop {l Γ A A' x x'} :
    VTyEq l Γ A A' -> VTmEq l Γ x x' A ->
    VTmEq l Γ (Refl A x) (Refl A' x') (Id A x x).
  Proof.
    intros hA hx.
    pose proof (VLaws VTmEq_trans_prop hx (VSym VTmEq_sym_prop hx)) as hxx.
    pose proof (VTyEq_Id_prop (VLaws VTyEq_refl_l_prop (@ty_trans) hA) hxx hxx) as hId.
    destruct hA as [S [h hA]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; split; [exact (VAt VTyEq_at_prop hId h _ _ _ hσ)|].
    rewrite !Refl_subst, Id_subst.
    exact (tm_refl (hA _ _ _ hσ) (proj2 (VAt VTmEq_at_prop hx h _ _ _ hσ))).
  Qed.

  (** The code of identity types. *)
  Theorem VTmEq_code_Id_prop {l Γ j a a' x x' y y'} :
    VTmEq l Γ a a' (Sort j) -> VTmEq j Γ x x' (El a) -> VTmEq j Γ y y' (El a) -> j < l ->
    VTmEq l Γ (code a x y) (code a' x' y') (Sort j).
  Proof.
    intros [S [h ha]] hx hy hj; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    pose proof (proj2 (ha _ _ _ hσ)) as haσ.
    pose proof (proj2 (VAt VTmEq_at_prop hx h _ _ _ hσ)) as hxσ.
    pose proof (proj2 (VAt VTmEq_at_prop hy h _ _ _ hσ)) as hyσ.
    rewrite (Sort_subst (FormerLaws := FLaws)) in haσ.
    rewrite El_subst in hxσ, hyσ.
    rewrite !(Sort_subst (FormerLaws := FLaws)), !code_subst.
    split; [exact (ty_U wfΔ hj)|exact (tm_code hj haσ hxσ hyσ)].
  Qed.

End ValidityIntroIdProp.
