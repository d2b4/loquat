(** The judgments of the feature pilot at stage 1: the five judgments
    of C5, well-formed contexts, types and terms and judgmental equality
    of types and of terms, each under a context of cofibrations and a
    context of types; the base's rules (contexts, variables, conversion
    and the laws of an equivalence), and the rules of each former: Kan
    composition with the empty and split systems, the booleans, Π, the
    universes, the codes of the booleans and of Π, and composition at
    the booleans and at Π.
    Each former's rules are the fields of its own module type, over the
    base's, whose fields are the judgments; Π's typing of the identity
    is proved once, over the module types. A product's judgments are
    closed mutual inductive types, and its rows of these module types
    give their constructors.

    Source: Written here, following C5's [Typing.v] (CartesianTarget),
    whose rules at these formers these are, with [E_com_U] left out with
    the universe's composition, and Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.1 (the judgments, p. 435), §2.5 and §2.6
    (judgmental equality and the structural rules, pp. 440–441), §2.7
    (Kan operation, p. 441), §2.9 (Π types, p. 445), §2.12 (universes,
    p. 449) and §2.13 (strict booleans, p. 451).
    Part (p4) of the reuse plan, version (ii): one module type per
    former.

    System: LibCubical. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.Features Require Export KanPi Bool Univ BoolCode PiCode.
Import ListNotations.

(** * The judgments and the base's rules *)

Module Type BaseTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B).
  Parameter Inline wf_ctx : list cof -> list ty -> Prop.
  Parameter Inline wf_ty : list cof -> list ty -> ty -> Prop.
  Parameter Inline has_ty : list cof -> list ty -> tm -> ty -> Prop.
  Parameter Inline ty_eq : list cof -> list ty -> ty -> ty -> Prop.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline C_nil : forall phi,
    wf_ctx phi [].
  Parameter Inline C_cons : forall phi Gamma A,
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma).
  Parameter Inline T_var : forall phi Gamma n A,
    wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A.
  Parameter Inline T_conv : forall phi Gamma t A B,
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B.
  Parameter Inline TE_refl : forall phi Gamma A,
    wf_ty phi Gamma A -> ty_eq phi Gamma A A.
  Parameter Inline TE_sym : forall phi Gamma A B,
    ty_eq phi Gamma A B -> ty_eq phi Gamma B A.
  Parameter Inline TE_trans : forall phi Gamma A B C,
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C.
  Parameter Inline E_refl : forall phi Gamma t A,
    has_ty phi Gamma t A -> tm_eq phi Gamma t t A.
  Parameter Inline E_sym : forall phi Gamma t u A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A.
  Parameter Inline E_trans : forall phi Gamma t u v A,
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A.
  Parameter Inline E_conv : forall phi Gamma t u A B,
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B.
End BaseTyping.

(** * Kan composition, the empty system and the split *)

Module Type KanTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import K : KanSyntax I B).
  Parameter Inline T_com : forall phi Gamma A r r' a t b,
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma b (ty_dsubst1 r A) ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Parameter Inline T_abort : forall phi Gamma A,
    entails phi cbot -> wf_ty phi Gamma A -> has_ty phi Gamma abort A.
  Parameter Inline T_split : forall phi Gamma A a t b u,
    entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
    tm_eq (b :: a :: phi) Gamma t u A ->
    has_ty phi Gamma (tsplit a t b u) A.
  Parameter Inline TE_absurd : forall phi Gamma A B,
    entails phi cbot -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq phi Gamma A B.
  Parameter Inline TE_split : forall phi Gamma A B a b,
    entails phi (cor a b) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq (a :: phi) Gamma A B -> ty_eq (b :: phi) Gamma A B ->
    ty_eq phi Gamma A B.
  Parameter Inline E_com : forall phi Gamma A A' r r1 r' r1' a a' t t' b b',
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
    tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
    tm_eq phi Gamma (com A r r' a t b) (com A' r1 r1' a' t' b')
      (ty_dsubst1 r' A).
  Parameter Inline E_split : forall phi Gamma A a a' t t' b b' u u',
    has_ty phi Gamma (tsplit a t b u) A ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    entails (b :: phi) b' -> entails (b' :: phi) b ->
    tm_eq (a :: phi) Gamma t t' A -> tm_eq (b :: phi) Gamma u u' A ->
    tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A.
  Parameter Inline E_com_refl : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi (ceq r r') ->
    tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
  Parameter Inline E_com_tube : forall phi Gamma A r r' a t b,
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
  Parameter Inline E_absurd : forall phi Gamma t A,
    entails phi cbot -> has_ty phi Gamma t A -> tm_eq phi Gamma t abort A.
  Parameter Inline E_split_l : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    tm_eq phi Gamma (tsplit a t b u) t A.
  Parameter Inline E_split_r : forall phi Gamma A a t b u,
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b ->
    tm_eq phi Gamma (tsplit a t b u) u A.
  Parameter Inline E_split_eta : forall phi Gamma A a t b,
    has_ty phi Gamma t A -> entails phi (cor a b) ->
    tm_eq phi Gamma t (tsplit a t b t) A.
End KanTyping.

(** * The booleans *)

Module Type BoolTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import Bo : BoolSyntax I B).
  Parameter Inline W_bool : forall phi Gamma,
    wf_ctx phi Gamma -> wf_ty phi Gamma TBool.
  Parameter Inline T_true : forall phi Gamma,
    wf_ctx phi Gamma -> has_ty phi Gamma ttrue TBool.
  Parameter Inline T_false : forall phi Gamma,
    wf_ctx phi Gamma -> has_ty phi Gamma tfalse TBool.
  Parameter Inline T_if : forall phi Gamma C u v1 v2,
    wf_ty phi (TBool :: Gamma) C ->
    has_ty phi Gamma u TBool ->
    has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
    has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
    has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C).
  Parameter Inline E_if : forall phi Gamma C C' u u' v1 v1' v2 v2',
    ty_eq phi (TBool :: Gamma) C C' ->
    tm_eq phi Gamma u u' TBool ->
    tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C) ->
    tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C).
  Parameter Inline E_if_true : forall phi Gamma C v1 v2,
    has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C).
  Parameter Inline E_if_false : forall phi Gamma C v1 v2,
    has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C).
End BoolTyping.

(** * Π *)

Module Type PiTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import P : PiSyntax I B).
  Parameter Inline W_pi : forall phi Gamma A B,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    wf_ty phi Gamma (TPi A B).
  Parameter Inline T_lam : forall phi Gamma A B t,
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi (A :: Gamma) t B ->
    has_ty phi Gamma (lam t) (TPi A B).
  Parameter Inline T_app : forall phi Gamma A B t u,
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A ->
    has_ty phi Gamma (app t u) (ty_subst1 u B).
  Parameter Inline TE_pi : forall phi Gamma A A' B B',
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TPi A B) (TPi A' B').
  Parameter Inline E_lam : forall phi Gamma A B t t',
    wf_ty phi Gamma A -> tm_eq phi (A :: Gamma) t t' B ->
    tm_eq phi Gamma (lam t) (lam t') (TPi A B).
  Parameter Inline E_app : forall phi Gamma A B t t' u u',
    tm_eq phi Gamma t t' (TPi A B) -> tm_eq phi Gamma u u' A ->
    tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B).
  Parameter Inline E_app_beta : forall phi Gamma A B t u,
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma u A ->
    tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B).
  Parameter Inline E_lam_eta : forall phi Gamma A B t,
    has_ty phi Gamma t (TPi A B) ->
    tm_eq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B).
End PiTyping.

(** Π's typing of the identity, from its rules and the base's. *)
Module PiTypingFacts (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD) (Import P : PiSyntax I B)
    (Import JP : PiTyping I D B BD J P).
  Lemma lam_id_typed phi Gamma A :
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) (ty_ren S A) ->
    has_ty phi Gamma (lam (var 0)) (TPi A (ty_ren S A)).
  Proof.
    intros HG HA HA'; apply T_lam; [exact HA | exact HA' |].
    apply T_var; [apply C_cons; assumption | apply in_here].
  Qed.
End PiTypingFacts.

(** * The universes, their codes and lifts *)

Module Type UnivTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import U : UnivSyntax I B).
  Parameter Inline W_U : forall phi Gamma l,
    wf_ctx phi Gamma -> wf_ty phi Gamma (TU l).
  Parameter Inline W_El : forall phi Gamma l a,
    has_ty phi Gamma a (TU l) -> wf_ty phi Gamma (TEl a).
  Parameter Inline T_cU : forall phi Gamma l j,
    wf_ctx phi Gamma -> j < l -> has_ty phi Gamma (cU l j) (TU l).
  Parameter Inline T_clift : forall phi Gamma l a,
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma (clift a) (TU (S l)).
  Parameter Inline TE_El : forall phi Gamma l a a',
    tm_eq phi Gamma a a' (TU l) -> ty_eq phi Gamma (TEl a) (TEl a').
  Parameter Inline TE_El_U : forall phi Gamma l j,
    wf_ctx phi Gamma -> j < l -> ty_eq phi Gamma (TEl (cU l j)) (TU j).
  Parameter Inline TE_El_lift : forall phi Gamma l a,
    has_ty phi Gamma a (TU l) -> ty_eq phi Gamma (TEl (clift a)) (TEl a).
  Parameter Inline E_clift : forall phi Gamma l a a',
    tm_eq phi Gamma a a' (TU l) -> tm_eq phi Gamma (clift a) (clift a') (TU (S l)).
  Parameter Inline E_lift_U : forall phi Gamma l j,
    wf_ctx phi Gamma -> j < l ->
    tm_eq phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l)).
End UnivTyping.

(** * The booleans' code *)

Module Type BoolCodeTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import Bo : BoolSyntax I B)
    (Import U : UnivSyntax I B) (Import C : BoolCodeSyntax I B).
  Parameter Inline T_cbool : forall phi Gamma l,
    wf_ctx phi Gamma -> has_ty phi Gamma (cbool l) (TU l).
  Parameter Inline TE_El_bool : forall phi Gamma l,
    wf_ctx phi Gamma -> ty_eq phi Gamma (TEl (cbool l)) TBool.
  Parameter Inline E_lift_bool : forall phi Gamma l,
    wf_ctx phi Gamma -> tm_eq phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l)).
End BoolCodeTyping.

(** * Π's code *)

Module Type PiCodeTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import P : PiSyntax I B)
    (Import U : UnivSyntax I B) (Import C : PiCodeSyntax I B).
  Parameter Inline T_cpi : forall phi Gamma l a b,
    has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    has_ty phi Gamma (cpi a b) (TU l).
  Parameter Inline TE_El_pi : forall phi Gamma l a b,
    has_ty phi Gamma (cpi a b) (TU l) ->
    ty_eq phi Gamma (TEl (cpi a b)) (TPi (TEl a) (TEl b)).
  Parameter Inline E_cpi : forall phi Gamma l a a' b b',
    has_ty phi Gamma a (TU l) -> tm_eq phi Gamma a a' (TU l) ->
    tm_eq phi (TEl a :: Gamma) b b' (TU l) ->
    tm_eq phi Gamma (cpi a b) (cpi a' b') (TU l).
  Parameter Inline E_lift_pi : forall phi Gamma l a b,
    has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    tm_eq phi Gamma (clift (cpi a b)) (cpi (clift a) (clift b)) (TU (S l)).
End PiCodeTyping.

(** * Composition at the booleans, by the tube's and base's value *)

Module Type KanBoolTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import K : KanSyntax I B)
    (Import Bo : BoolSyntax I B).
  Parameter Inline E_com_true : forall phi Gamma r r' a t b,
    has_ty phi Gamma (com TBool r r' a t b) TBool ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t ttrue TBool ->
    tm_eq phi Gamma b ttrue TBool ->
    tm_eq phi Gamma (com TBool r r' a t b) ttrue TBool.
  Parameter Inline E_com_false : forall phi Gamma r r' a t b,
    has_ty phi Gamma (com TBool r r' a t b) TBool ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tfalse TBool ->
    tm_eq phi Gamma b tfalse TBool ->
    tm_eq phi Gamma (com TBool r r' a t b) tfalse TBool.
End KanBoolTyping.

(** * Composition at Π, Π's composition *)

Module Type KanPiTyping (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import K : KanSyntax I B)
    (Import KD : KanDefsT I D B K) (Import P : PiSyntax I B)
    (Import KPD : KanPiDefsT I D B BD K KD P).
  Parameter Inline E_com_pi : forall phi Gamma A B r r' a t b,
    has_ty phi Gamma (com (TPi A B) r r' a t b)
      (ty_dsubst1 r' (TPi A B)) ->
    tm_eq phi Gamma (com (TPi A B) r r' a t b)
      (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B)).
End KanPiTyping.
