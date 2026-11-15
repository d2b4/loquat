(** Π types in the Prop-valued logical relations of D3 and D5, generic
    over the terms and over the relation: simple arrows of related
    types are related, a codomain is related at related arguments under
    a weakening, and the bodies of abstractions that map related
    arguments to related results are each related to themselves. The
    relation's escape, weakening, symmetry, transitivity and
    conversion, and its Π types from a related domain and codomain
    family and their codomains at related arguments, are hypotheses,
    which each system proves of its own relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/SimpleArr.v (ArrRedTy) and
    theories/Validity/Introductions/Lambda.v (lamPiRedTm) at commit
    9ca549d, here over the Prop-valued relation. Moved here from D3's
    LogicalRelation/Introductions/Pi.v and Lambda.v and their copies in
    MLTTTarget, with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws
  RawWeakening WellWeakening WeakeningSubstLemmas.
Import UnscopedNotations.

Section IntroPiProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis ty_wk : forall {l Γ Δ A B} (ρ : Δ ≤ Γ), [|- Δ] ->
    RedTyEq l Γ A B -> RedTyEq l Δ A⟨ρ⟩ B⟨ρ⟩.
  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_refl_l : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ t t A A.
  Hypothesis tm_conv : forall {l Γ t u A B}, RedTyEq l Γ A B -> RedTmEq l Γ t u B B -> RedTmEq l Γ t u A A.
  (** The Π type of a domain related in every weakening and a codomain
      related at every pair of related arguments. *)
  Hypothesis prod_intro : forall {l Γ F F' G G'}, [|- Γ] ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RedTyEq l Δ F⟨ρ⟩ F'⟨ρ⟩) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTyEq l Δ G[a .: (ρ >> ids)] G'[b .: (ρ >> ids)]) ->
    RedTyEq l Γ (Prod F G) (Prod F' G').
  (** The codomains of related Π types at related arguments. *)
  Hypothesis cod_subst : forall {l Γ F F' G G' u u'},
    RedTyEq l Γ (Prod F G) (Prod F' G') -> RedTmEq l Γ u u' F F -> RedTyEq l Γ G[u..] G'[u'..].

  (** ** Simple arrows *)

  Theorem RedTyEq_arr_prop {l Γ A A' B B'} :
    RedTyEq l Γ A A' -> RedTyEq l Γ B B' -> RedTyEq l Γ (Prod A B⟨↑⟩) (Prod A' B'⟨↑⟩).
  Proof.
    intros hA hB.
    destruct (escape_ty hA) as [[tyA _ _]].
    apply prod_intro; [eapply wfc_wft; exact tyA| |].
    - intros Δ ρ wfΔ; exact (ty_wk ρ wfΔ hA).
    - intros Δ a b ρ wfΔ _.
      rewrite 2!(shift_subst_scons ρ); exact (ty_wk ρ wfΔ hB).
  Qed.

  (** ** Codomains under a weakening *)

  Lemma RedTyEq_cod_wk_prop {l Γ Δ F G a b} (ρ : Δ ≤ Γ) :
    [|- Δ] -> RedTyEq l Γ (Prod F G) (Prod F G) -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
    RedTyEq l Δ G[a .: (ρ >> ids)] G[b .: (ρ >> ids)].
  Proof.
    intros wfΔ hΠ hab.
    pose proof (ty_wk ρ wfΔ hΠ) as hΠρ.
    rewrite <- (wk_prod ρ) in hΠρ.
    rewrite 2!(subst1_ren_wk_up (A := F) ρ); exact (cod_subst hΠρ hab).
  Qed.

  (** ** The bodies of abstractions *)

  Section Body.
    Context {l Γ F G t u} (hΠ : RedTyEq l Γ (Prod F G) (Prod F G))
      (htu : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
        RedTmEq l Δ t[a .: (ρ >> ids)] u[b .: (ρ >> ids)]
          G[a .: (ρ >> ids)] G[a .: (ρ >> ids)]).

    (** Each body is related to itself. *)
    Lemma lam_body_l_prop {Δ a b} (ρ : Δ ≤ Γ) :
      [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTmEq l Δ t[a .: (ρ >> ids)] t[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)].
    Proof.
      intros wfΔ hab.
      pose proof (htu _ _ _ ρ wfΔ (tm_refl_l (tm_sym hab))) as hbb.
      exact (tm_trans (htu _ _ _ ρ wfΔ hab)
        (tm_conv (RedTyEq_cod_wk_prop ρ wfΔ hΠ hab) (tm_sym hbb))).
    Qed.

    Lemma lam_body_r_prop {Δ a b} (ρ : Δ ≤ Γ) :
      [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ F⟨ρ⟩ ->
      RedTmEq l Δ u[a .: (ρ >> ids)] u[b .: (ρ >> ids)] G[a .: (ρ >> ids)] G[a .: (ρ >> ids)].
    Proof.
      intros wfΔ hab.
      pose proof (htu _ _ _ ρ wfΔ (tm_refl_l hab)) as haa.
      exact (tm_trans (tm_sym haa) (htu _ _ _ ρ wfΔ hab)).
    Qed.

  End Body.

End IntroPiProp.
