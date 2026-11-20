(** The judgments of the feature pilot at stage 1: the five judgments
    of C5, well-formed contexts, types and terms and judgmental equality
    of types and of terms, each under a context of cofibrations and a
    context of types; the base's rules (contexts, variables, conversion
    and the laws of an equivalence), and the rules of each former: Kan
    composition with the empty and split systems, the booleans, Π, the
    universes, the codes of the booleans and of Π, and composition at
    the booleans and at Π.
    Each former's rules are the fields of its own class, over the
    base's, whose fields are the judgments; Π's typing of the identity
    is proved once, over the classes. A product's judgments are closed
    mutual inductive types, and its instances of these classes give
    their constructors.

    Source: Written here, following C5's [Typing.v] (CartesianTarget),
    whose rules at these formers these are, with [E_com_U] left out with
    the universe's composition, and Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.1 (the judgments, p. 435), §2.5 and §2.6
    (judgmental equality and the structural rules, pp. 440–441), §2.7
    (Kan operation, p. 441), §2.9 (Π types, p. 445), §2.12 (universes,
    p. 449) and §2.13 (strict booleans, p. 451).
    Part (p4) of the reuse plan, version (i): one class per former.

    System: LibCubical. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureClasses Require Export KanPi Bool Univ BoolCode PiCode.
Import ListNotations.

(** * The judgments and the base's rules *)

Class BaseTyping (dim cof ty tm : Type)
    {HI : Interval dim cof} {HB : Base dim ty tm} := {
  wf_ctx : list cof -> list ty -> Prop;
  wf_ty : list cof -> list ty -> ty -> Prop;
  has_ty : list cof -> list ty -> tm -> ty -> Prop;
  ty_eq : list cof -> list ty -> ty -> ty -> Prop;
  tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop;
  C_nil : forall phi,
      wf_ctx phi [];
  C_cons : forall phi Gamma A,
      wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma);
  T_var : forall phi Gamma n A,
      wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A;
  T_conv : forall phi Gamma t A B,
      has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B;
  TE_refl : forall phi Gamma A,
      wf_ty phi Gamma A -> ty_eq phi Gamma A A;
  TE_sym : forall phi Gamma A B,
      ty_eq phi Gamma A B -> ty_eq phi Gamma B A;
  TE_trans : forall phi Gamma A B C,
      ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C;
  E_refl : forall phi Gamma t A,
      has_ty phi Gamma t A -> tm_eq phi Gamma t t A;
  E_sym : forall phi Gamma t u A,
      tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A;
  E_trans : forall phi Gamma t u v A,
      tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A;
  E_conv : forall phi Gamma t u A B,
      tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B }.

(** * Kan composition, the empty system and the split *)

Class KanTyping (dim cof ty tm : Type)
    {HI : Interval dim cof} {HB : Base dim ty tm} {HJ : BaseTyping dim cof ty tm}
    {HK : KanSyntax dim cof ty tm} := {
  T_com : forall phi Gamma A r r' a t b,
      wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
      has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
      has_ty phi Gamma b (ty_dsubst1 r A) ->
      tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
      has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A);
  T_abort : forall phi Gamma A,
      entails phi cbot -> wf_ty phi Gamma A -> has_ty phi Gamma abort A;
  T_split : forall phi Gamma A a t b u,
      entails phi (cor a b) -> wf_ty phi Gamma A ->
      has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
      tm_eq (b :: a :: phi) Gamma t u A ->
      has_ty phi Gamma (tsplit a t b u) A;
  TE_absurd : forall phi Gamma A B,
      entails phi cbot -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
      ty_eq phi Gamma A B;
  TE_split : forall phi Gamma A B a b,
      entails phi (cor a b) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
      ty_eq (a :: phi) Gamma A B -> ty_eq (b :: phi) Gamma A B ->
      ty_eq phi Gamma A B;
  E_com : forall phi Gamma A A' r r1 r' r1' a a' t t' b b',
      has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
      ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
      entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
      entails (a :: phi) a' -> entails (a' :: phi) a ->
      tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
      tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
      tm_eq phi Gamma (com A r r' a t b) (com A' r1 r1' a' t' b')
        (ty_dsubst1 r' A);
  E_split : forall phi Gamma A a a' t t' b b' u u',
      has_ty phi Gamma (tsplit a t b u) A ->
      entails (a :: phi) a' -> entails (a' :: phi) a ->
      entails (b :: phi) b' -> entails (b' :: phi) b ->
      tm_eq (a :: phi) Gamma t t' A -> tm_eq (b :: phi) Gamma u u' A ->
      tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A;
  E_com_refl : forall phi Gamma A r r' a t b,
      has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
      entails phi (ceq r r') ->
      tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A);
  E_com_tube : forall phi Gamma A r r' a t b,
      has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
      entails phi a ->
      tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A);
  E_absurd : forall phi Gamma t A,
      entails phi cbot -> has_ty phi Gamma t A -> tm_eq phi Gamma t abort A;
  E_split_l : forall phi Gamma A a t b u,
      has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
      tm_eq phi Gamma (tsplit a t b u) t A;
  E_split_r : forall phi Gamma A a t b u,
      has_ty phi Gamma (tsplit a t b u) A -> entails phi b ->
      tm_eq phi Gamma (tsplit a t b u) u A;
  E_split_eta : forall phi Gamma A a t b,
      has_ty phi Gamma t A -> entails phi (cor a b) ->
      tm_eq phi Gamma t (tsplit a t b t) A }.

(** * The booleans *)

Class BoolTyping (dim cof ty tm : Type)
    {HI : Interval dim cof} {HB : Base dim ty tm} {HJ : BaseTyping dim cof ty tm}
    {HBo : BoolSyntax dim ty tm} := {
  W_bool : forall phi Gamma,
      wf_ctx phi Gamma -> wf_ty phi Gamma TBool;
  T_true : forall phi Gamma,
      wf_ctx phi Gamma -> has_ty phi Gamma ttrue TBool;
  T_false : forall phi Gamma,
      wf_ctx phi Gamma -> has_ty phi Gamma tfalse TBool;
  T_if : forall phi Gamma C u v1 v2,
      wf_ty phi (TBool :: Gamma) C ->
      has_ty phi Gamma u TBool ->
      has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
      has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
      has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C);
  E_if : forall phi Gamma C C' u u' v1 v1' v2 v2',
      ty_eq phi (TBool :: Gamma) C C' ->
      tm_eq phi Gamma u u' TBool ->
      tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C) ->
      tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C) ->
      tm_eq phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C);
  E_if_true : forall phi Gamma C v1 v2,
      has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
      tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C);
  E_if_false : forall phi Gamma C v1 v2,
      has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
      tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C) }.

(** * Π *)

Class PiTyping (dim cof ty tm : Type)
    {HI : Interval dim cof} {HB : Base dim ty tm} {HJ : BaseTyping dim cof ty tm}
    {HP : PiSyntax dim ty tm} := {
  W_pi : forall phi Gamma A B,
      wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
      wf_ty phi Gamma (TPi A B);
  T_lam : forall phi Gamma A B t,
      wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi (A :: Gamma) t B ->
      has_ty phi Gamma (lam t) (TPi A B);
  T_app : forall phi Gamma A B t u,
      has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A ->
      has_ty phi Gamma (app t u) (ty_subst1 u B);
  TE_pi : forall phi Gamma A A' B B',
      wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
      ty_eq phi Gamma (TPi A B) (TPi A' B');
  E_lam : forall phi Gamma A B t t',
      wf_ty phi Gamma A -> tm_eq phi (A :: Gamma) t t' B ->
      tm_eq phi Gamma (lam t) (lam t') (TPi A B);
  E_app : forall phi Gamma A B t t' u u',
      tm_eq phi Gamma t t' (TPi A B) -> tm_eq phi Gamma u u' A ->
      tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B);
  E_app_beta : forall phi Gamma A B t u,
      wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma u A ->
      tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B);
  E_lam_eta : forall phi Gamma A B t,
      has_ty phi Gamma t (TPi A B) ->
      tm_eq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B) }.

(** Π's typing of the identity, from its rules and the base's. *)
Section PiTypingFacts.
Context {dim cof : Type} {HI : Interval dim cof} {ty tm : Type} {HB : Base dim ty tm}
  {HJ : BaseTyping dim cof ty tm} {HP : PiSyntax dim ty tm} {HJP : PiTyping dim cof ty tm}.
Lemma lam_id_typed phi Gamma A :
  wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) (ty_ren S A) ->
  has_ty phi Gamma (lam (var 0)) (TPi A (ty_ren S A)).
Proof.
  intros HG HA HA'; apply T_lam; [exact HA | exact HA' |].
  apply T_var; [apply C_cons; assumption | apply in_here].
Qed.
End PiTypingFacts.

(** * The universes, their codes and lifts *)

Class UnivTyping (dim cof ty tm : Type)
    {HI : Interval dim cof} {HB : Base dim ty tm} {HJ : BaseTyping dim cof ty tm}
    {HU : UnivSyntax dim ty tm} := {
  W_U : forall phi Gamma l,
      wf_ctx phi Gamma -> wf_ty phi Gamma (TU l);
  W_El : forall phi Gamma l a,
      has_ty phi Gamma a (TU l) -> wf_ty phi Gamma (TEl a);
  T_cU : forall phi Gamma l j,
      wf_ctx phi Gamma -> j < l -> has_ty phi Gamma (cU l j) (TU l);
  T_clift : forall phi Gamma l a,
      has_ty phi Gamma a (TU l) -> has_ty phi Gamma (clift a) (TU (S l));
  TE_El : forall phi Gamma l a a',
      tm_eq phi Gamma a a' (TU l) -> ty_eq phi Gamma (TEl a) (TEl a');
  TE_El_U : forall phi Gamma l j,
      wf_ctx phi Gamma -> j < l -> ty_eq phi Gamma (TEl (cU l j)) (TU j);
  TE_El_lift : forall phi Gamma l a,
      has_ty phi Gamma a (TU l) -> ty_eq phi Gamma (TEl (clift a)) (TEl a);
  E_clift : forall phi Gamma l a a',
      tm_eq phi Gamma a a' (TU l) -> tm_eq phi Gamma (clift a) (clift a') (TU (S l));
  E_lift_U : forall phi Gamma l j,
      wf_ctx phi Gamma -> j < l ->
      tm_eq phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l)) }.

(** * The booleans' code *)

Class BoolCodeTyping (dim cof ty tm : Type)
    {HI : Interval dim cof} {HB : Base dim ty tm} {HJ : BaseTyping dim cof ty tm}
    {HBo : BoolSyntax dim ty tm} {HU : UnivSyntax dim ty tm}
    {HC : BoolCodeSyntax dim ty tm} := {
  T_cbool : forall phi Gamma l,
      wf_ctx phi Gamma -> has_ty phi Gamma (cbool l) (TU l);
  TE_El_bool : forall phi Gamma l,
      wf_ctx phi Gamma -> ty_eq phi Gamma (TEl (cbool l)) TBool;
  E_lift_bool : forall phi Gamma l,
      wf_ctx phi Gamma -> tm_eq phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l)) }.

(** * Π's code *)

Class PiCodeTyping (dim cof ty tm : Type)
    {HI : Interval dim cof} {HB : Base dim ty tm} {HJ : BaseTyping dim cof ty tm}
    {HP : PiSyntax dim ty tm} {HU : UnivSyntax dim ty tm}
    {HC : PiCodeSyntax dim ty tm} := {
  T_cpi : forall phi Gamma l a b,
      has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
      has_ty phi Gamma (cpi a b) (TU l);
  TE_El_pi : forall phi Gamma l a b,
      has_ty phi Gamma (cpi a b) (TU l) ->
      ty_eq phi Gamma (TEl (cpi a b)) (TPi (TEl a) (TEl b));
  E_cpi : forall phi Gamma l a a' b b',
      has_ty phi Gamma a (TU l) -> tm_eq phi Gamma a a' (TU l) ->
      tm_eq phi (TEl a :: Gamma) b b' (TU l) ->
      tm_eq phi Gamma (cpi a b) (cpi a' b') (TU l);
  E_lift_pi : forall phi Gamma l a b,
      has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
      tm_eq phi Gamma (clift (cpi a b)) (cpi (clift a) (clift b)) (TU (S l)) }.

(** * Composition at the booleans, by the tube's and base's value *)

Class KanBoolTyping (dim cof ty tm : Type)
    {HI : Interval dim cof} {HB : Base dim ty tm} {HJ : BaseTyping dim cof ty tm}
    {HK : KanSyntax dim cof ty tm} {HBo : BoolSyntax dim ty tm} := {
  E_com_true : forall phi Gamma r r' a t b,
      has_ty phi Gamma (com TBool r r' a t b) TBool ->
      tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t ttrue TBool ->
      tm_eq phi Gamma b ttrue TBool ->
      tm_eq phi Gamma (com TBool r r' a t b) ttrue TBool;
  E_com_false : forall phi Gamma r r' a t b,
      has_ty phi Gamma (com TBool r r' a t b) TBool ->
      tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tfalse TBool ->
      tm_eq phi Gamma b tfalse TBool ->
      tm_eq phi Gamma (com TBool r r' a t b) tfalse TBool }.

(** * Composition at Π, Π's composition *)

Class KanPiTyping (dim cof ty tm : Type)
    {HI : Interval dim cof} {HB : Base dim ty tm} {HJ : BaseTyping dim cof ty tm}
    {HK : KanSyntax dim cof ty tm} {HP : PiSyntax dim ty tm} := {
  E_com_pi : forall phi Gamma A B r r' a t b,
      has_ty phi Gamma (com (TPi A B) r r' a t b)
        (ty_dsubst1 r' (TPi A B)) ->
      tm_eq phi Gamma (com (TPi A B) r r' a t b)
        (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B)) }.
