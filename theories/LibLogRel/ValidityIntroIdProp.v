(** Validity of identity types, for the Prop-valued logical relations
    of D3 and D5, generic over the terms and over the relation: the
    identity type of valid endpoints is a valid type ([VTyEq_Id_prop]),
    reflexivity at a valid endpoint is a valid term of it
    ([VTmEq_refl_prop]), and the code of identity types at a valid code
    and endpoints is a valid term of the universe ([VTmEq_code_Id_prop]).
    The relation's rules for the universe, identity types, reflexivity
    and the code, and the laws that ValidityStructuralProp takes, are
    hypotheses, which each system proves of its own relation; so is
    the substitution law of the code. Those of identity types,
    reflexivity and decodings are read from the classes SigIdLaws and
    LiftLaws (Syntax/SigIdLaws.v, Syntax/Lifts.v), of which each system
    has an instance.
    Of the relation's laws, those of the class RedRelPER
    (LogRelPropLaws.v) are taken as that class.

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
  ValidityStructuralProp LogRelPropLaws.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws FormerLaws Lifts
  SigIdLaws.
Import UnscopedNotations.

Section ValidityIntroIdProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Sort : HasSort term} {FLaws : FormerLaws (Sort := Sort)} `{El : HasEl term}
    `{Lift : HasLift term} {LLaws : LiftLaws (Lift := Lift) (El := El)}
    `{Rel : HasRel term} `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term} `{IdElim : HasIdElim term}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst) (Snd := Snd)
      (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    `{ta : tag} `{!WfContext term ta}.

  (** The code of identity types, at a code and two endpoints. *)
  Variable code : term -> term -> term -> term.

  Local Notation Id_subst := (SigIdLaws.Id_subst (SigIdLaws := SILaws)).
  Local Notation Refl_subst := (SigIdLaws.Refl_subst (SigIdLaws := SILaws)).
  Local Notation El_subst := (Lifts.El_subst (LiftLaws := LLaws)).
  Hypothesis code_subst : forall a x y (σ : nat -> term),
    (code a x y)[σ] = code a[σ] x[σ] y[σ].

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The laws ValidityStructuralProp takes. *)
  Context {RP : RedRelPER RedTyEq RedTmEq}.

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
  Local Notation VAt X := (X RedTyEq RedTmEq _).
  Local Notation VSym X := (X RedTyEq RedTmEq _).
  Local Notation VLaws X := (X RedTyEq RedTmEq _).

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
    pose proof (VTyEq_Id_prop (VLaws VTyEq_refl_l_prop hA) hxx hxx) as hId.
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
