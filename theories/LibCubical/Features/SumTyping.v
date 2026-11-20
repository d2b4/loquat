(** The judgments' rules of binary sums in the feature pilot: the types
    of [sumrec]'s branches, the rules of sums, of their code in the
    universes, and of composition at a sum, by the tube's and the
    base's injections of one side. Each set of rules is the fields of
    its own module type, over the base's typing of [Typing.v]; the
    typing of the left injection of a variable is proved once, over the
    module types. A product's judgments are closed mutual inductive
    types, and its rows of these module types give their constructors.

    Source: Written here, following C5's [Typing.v] (CartesianTarget),
    whose rules at sums, their code and composition at a sum ([W_sum] to
    [E_sumrec_inr], [T_csum] to [E_lift_sum], [E_com_inl] and
    [E_com_inr]) and whose [sumrec_inl_ty] and [sumrec_inr_ty] these
    are; C5's sums are D5's, and its composition at a sum Cohen,
    Coquand, Huber and Mörtberg's (arXiv 1611.02108v1, §4.5, p. 11), as
    its header says. Part (p4) of the reuse plan, version (ii): one
    module type per former.

    System: LibCubical. Layer: specification.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export Typing Sum SumCode.

(** * The types of [sumrec]'s branches

    The types of the branches of [sumrec C l r s], [C[inl(x)/u]] and
    [C[inr(x)/u]] in the context extended by [x], index 0. *)

Module SumDefs (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Su : SumSyntax I B).
  Definition sumrec_inl_ty (C : ty) : ty :=
    ty_subst (scons (tinl (var 0)) (fun n => var (S n))) C.
  Definition sumrec_inr_ty (C : ty) : ty :=
    ty_subst (scons (tinr (var 0)) (fun n => var (S n))) C.
End SumDefs.

Module Type SumDefsT (I : Interval) (D : IntervalDefsT I) (B : Base I)
    (BD : BaseDefsT I D B) (Su : SumSyntax I B).
  Include SumDefs I D B BD Su.
End SumDefsT.

(** * Binary sums *)

Module Type SumTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import Su : SumSyntax I B)
    (Import SD : SumDefsT I D B BD Su).
  Parameter Inline W_sum : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> wf_ty phi Gamma (TSum A B).
  Parameter Inline T_inl : forall phi Gamma A B t,
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> has_ty phi Gamma t A ->
    has_ty phi Gamma (tinl t) (TSum A B).
  Parameter Inline T_inr : forall phi Gamma A B t,
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> has_ty phi Gamma t B ->
    has_ty phi Gamma (tinr t) (TSum A B).
  Parameter Inline T_sumrec : forall phi Gamma A B C l r s,
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma s (TSum A B) ->
    has_ty phi Gamma (sumrec C l r s) (ty_subst1 s C).
  Parameter Inline TE_sum : forall phi Gamma A A' B B',
    ty_eq phi Gamma A A' -> ty_eq phi Gamma B B' ->
    ty_eq phi Gamma (TSum A B) (TSum A' B').
  Parameter Inline E_inl : forall phi Gamma A B t t',
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> tm_eq phi Gamma t t' A ->
    tm_eq phi Gamma (tinl t) (tinl t') (TSum A B).
  Parameter Inline E_inr : forall phi Gamma A B t t',
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> tm_eq phi Gamma t t' B ->
    tm_eq phi Gamma (tinr t) (tinr t') (TSum A B).
  Parameter Inline E_sumrec : forall phi Gamma A B C C' l l' r r' s s',
    ty_eq phi (TSum A B :: Gamma) C C' ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    tm_eq phi (A :: Gamma) l l' (sumrec_inl_ty C) ->
    tm_eq phi (B :: Gamma) r r' (sumrec_inr_ty C) ->
    tm_eq phi Gamma s s' (TSum A B) ->
    tm_eq phi Gamma (sumrec C l r s) (sumrec C' l' r' s') (ty_subst1 s C).
  Parameter Inline E_sumrec_inl : forall phi Gamma A B C l r t,
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma t A ->
    tm_eq phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C).
  Parameter Inline E_sumrec_inr : forall phi Gamma A B C l r t,
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma t B ->
    tm_eq phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C).
End SumTyping.

(** The left injection of a variable, from sums' rules and the base's. *)
Module SumTypingFacts (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD) (Import Su : SumSyntax I B)
    (Import SD : SumDefsT I D B BD Su) (Import JS : SumTyping I D B BD J Su SD).
  Lemma inl_var_typed phi Gamma A B :
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) (ty_ren S A) ->
    wf_ty phi (A :: Gamma) B ->
    has_ty phi (A :: Gamma) (tinl (var 0)) (TSum (ty_ren S A) B).
  Proof.
    intros HG HA HA' HB; apply T_inl; [exact HA' | exact HB |].
    apply T_var; [apply C_cons; assumption | apply in_here].
  Qed.
End SumTypingFacts.

(** * Sums' code *)

Module Type SumCodeTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import Su : SumSyntax I B)
    (Import U : UnivSyntax I B) (Import C : SumCodeSyntax I B).
  Parameter Inline T_csum : forall phi Gamma l a b,
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
    has_ty phi Gamma (csum a b) (TU l).
  Parameter Inline TE_El_sum : forall phi Gamma l a b,
    has_ty phi Gamma (csum a b) (TU l) ->
    ty_eq phi Gamma (TEl (csum a b)) (TSum (TEl a) (TEl b)).
  Parameter Inline E_csum : forall phi Gamma l a a' b b',
    tm_eq phi Gamma a a' (TU l) -> tm_eq phi Gamma b b' (TU l) ->
    tm_eq phi Gamma (csum a b) (csum a' b') (TU l).
  Parameter Inline E_lift_sum : forall phi Gamma l a b,
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
    tm_eq phi Gamma (clift (csum a b)) (csum (clift a) (clift b)) (TU (S l)).
End SumCodeTyping.

(** * Composition at a sum, by the tube's and base's injections *)

Module Type KanSumTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import K : KanSyntax I B)
    (Import Su : SumSyntax I B).
  Parameter Inline E_com_inl : forall phi Gamma A B r r' a t b t' b',
    has_ty phi Gamma (com (TSum A B) r r' a t b) (ty_dsubst1 r' (TSum A B)) ->
    has_ty phi Gamma (com A r r' a t' b') (ty_dsubst1 r' A) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinl t') (TSum A B) ->
    tm_eq phi Gamma b (tinl b') (ty_dsubst1 r (TSum A B)) ->
    tm_eq phi Gamma (com (TSum A B) r r' a t b) (tinl (com A r r' a t' b'))
      (ty_dsubst1 r' (TSum A B)).
  Parameter Inline E_com_inr : forall phi Gamma A B r r' a t b t' b',
    has_ty phi Gamma (com (TSum A B) r r' a t b) (ty_dsubst1 r' (TSum A B)) ->
    has_ty phi Gamma (com B r r' a t' b') (ty_dsubst1 r' B) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinr t') (TSum A B) ->
    tm_eq phi Gamma b (tinr b') (ty_dsubst1 r (TSum A B)) ->
    tm_eq phi Gamma (com (TSum A B) r r' a t b) (tinr (com B r r' a t' b'))
      (ty_dsubst1 r' (TSum A B)).
End KanSumTyping.
