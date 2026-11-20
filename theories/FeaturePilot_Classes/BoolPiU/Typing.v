(** The judgments of the feature pilot's product of booleans and Π with
    their codes in the universes, over C1a-Conj's interval: its well-
    formed contexts, types and terms and judgmental equality of types
    and of terms, at the rules of these formers, and its instances of
    the base's and of each former's class of typing; an example
    derivation by Π's lemma over the classes.

    Source: Written here, following C5's [Typing.v] (CartesianTarget),
    whose rules at these formers these are, with [E_com_U] left out with
    the universe's composition. Part (p4) of the reuse plan, version
    (i): one class per former.

    System: FeaturePilot_Classes. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureClasses Require Import Typing.
From Loquat.FeaturePilot_Classes Require Import Intervals BoolPiU.Syntax.
Import ListNotations.

Module BoolPiU.
Import C1aConj Syntax.BoolPiU.

(** * The judgments

    In a module of their own, since their constructors have the names
    of the classes' fields. *)

Module J.

Inductive wf_ctx : list cof -> list S.ty -> Prop :=
| C_nil phi : wf_ctx phi []
| C_cons phi Gamma A : wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma)
with wf_ty : list cof -> list S.ty -> S.ty -> Prop :=
| W_bool phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma TBool
| W_pi phi Gamma A B :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    wf_ty phi Gamma (TPi A B)
| W_U phi Gamma l : wf_ctx phi Gamma -> wf_ty phi Gamma (TU l)
| W_El phi Gamma l a : has_ty phi Gamma a (TU l) -> wf_ty phi Gamma (TEl a)
with has_ty : list cof -> list S.ty -> S.tm -> S.ty -> Prop :=
| T_var phi Gamma n A :
    wf_ctx phi Gamma -> in_ctx Gamma n A -> has_ty phi Gamma (var n) A
| T_true phi Gamma : wf_ctx phi Gamma -> has_ty phi Gamma ttrue TBool
| T_false phi Gamma : wf_ctx phi Gamma -> has_ty phi Gamma tfalse TBool
| T_if phi Gamma C u v1 v2 :
    wf_ty phi (TBool :: Gamma) C ->
    has_ty phi Gamma u TBool ->
    has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
    has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
    has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C)
| T_lam phi Gamma A B t :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi (A :: Gamma) t B ->
    has_ty phi Gamma (lam t) (TPi A B)
| T_app phi Gamma A B t u :
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A ->
    has_ty phi Gamma (app t u) (ty_subst1 u B)
| T_com phi Gamma A r r' a t b :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma b (ty_dsubst1 r A) ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A)
| T_abort phi Gamma A :
    entails phi cbot -> wf_ty phi Gamma A -> has_ty phi Gamma abort A
| T_split phi Gamma A a t b u :
    entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
    tm_eq (b :: a :: phi) Gamma t u A ->
    has_ty phi Gamma (tsplit a t b u) A
| T_conv phi Gamma t A B :
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B
| T_cU phi Gamma l j : wf_ctx phi Gamma -> j < l -> has_ty phi Gamma (cU l j) (TU l)
| T_cbool phi Gamma l : wf_ctx phi Gamma -> has_ty phi Gamma (cbool l) (TU l)
| T_cpi phi Gamma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    has_ty phi Gamma (cpi a b) (TU l)
| T_clift phi Gamma l a :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma (clift a) (TU (S l))
with ty_eq : list cof -> list S.ty -> S.ty -> S.ty -> Prop :=
| TE_refl phi Gamma A : wf_ty phi Gamma A -> ty_eq phi Gamma A A
| TE_sym phi Gamma A B : ty_eq phi Gamma A B -> ty_eq phi Gamma B A
| TE_trans phi Gamma A B C :
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C
| TE_pi phi Gamma A A' B B' :
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TPi A B) (TPi A' B')
| TE_absurd phi Gamma A B :
    entails phi cbot -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq phi Gamma A B
| TE_split phi Gamma A B a b :
    entails phi (cor a b) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq (a :: phi) Gamma A B -> ty_eq (b :: phi) Gamma A B ->
    ty_eq phi Gamma A B
| TE_El phi Gamma l a a' :
    tm_eq phi Gamma a a' (TU l) -> ty_eq phi Gamma (TEl a) (TEl a')
| TE_El_U phi Gamma l j :
    wf_ctx phi Gamma -> j < l -> ty_eq phi Gamma (TEl (cU l j)) (TU j)
| TE_El_bool phi Gamma l : wf_ctx phi Gamma -> ty_eq phi Gamma (TEl (cbool l)) TBool
| TE_El_pi phi Gamma l a b :
    has_ty phi Gamma (cpi a b) (TU l) ->
    ty_eq phi Gamma (TEl (cpi a b)) (TPi (TEl a) (TEl b))
| TE_El_lift phi Gamma l a :
    has_ty phi Gamma a (TU l) -> ty_eq phi Gamma (TEl (clift a)) (TEl a)
with tm_eq : list cof -> list S.ty -> S.tm -> S.tm -> S.ty -> Prop :=
| E_refl phi Gamma t A : has_ty phi Gamma t A -> tm_eq phi Gamma t t A
| E_sym phi Gamma t u A : tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A
| E_trans phi Gamma t u v A :
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A
| E_conv phi Gamma t u A B :
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B
| E_if phi Gamma C C' u u' v1 v1' v2 v2' :
    ty_eq phi (TBool :: Gamma) C C' ->
    tm_eq phi Gamma u u' TBool ->
    tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C) ->
    tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C)
| E_lam phi Gamma A B t t' :
    wf_ty phi Gamma A -> tm_eq phi (A :: Gamma) t t' B ->
    tm_eq phi Gamma (lam t) (lam t') (TPi A B)
| E_app phi Gamma A B t t' u u' :
    tm_eq phi Gamma t t' (TPi A B) -> tm_eq phi Gamma u u' A ->
    tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B)
| E_com phi Gamma A A' r r1 r' r1' a a' t t' b b' :
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
    tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
    tm_eq phi Gamma (com A r r' a t b) (com A' r1 r1' a' t' b')
      (ty_dsubst1 r' A)
| E_split phi Gamma A a a' t t' b b' u u' :
    has_ty phi Gamma (tsplit a t b u) A ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    entails (b :: phi) b' -> entails (b' :: phi) b ->
    tm_eq (a :: phi) Gamma t t' A -> tm_eq (b :: phi) Gamma u u' A ->
    tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A
| E_cpi phi Gamma l a a' b b' :
    has_ty phi Gamma a (TU l) -> tm_eq phi Gamma a a' (TU l) ->
    tm_eq phi (TEl a :: Gamma) b b' (TU l) ->
    tm_eq phi Gamma (cpi a b) (cpi a' b') (TU l)
| E_clift phi Gamma l a a' :
    tm_eq phi Gamma a a' (TU l) -> tm_eq phi Gamma (clift a) (clift a') (TU (S l))
| E_if_true phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C)
| E_if_false phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C)
| E_app_beta phi Gamma A B t u :
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma u A ->
    tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B)
| E_lam_eta phi Gamma A B t :
    has_ty phi Gamma t (TPi A B) ->
    tm_eq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B)
| E_com_refl phi Gamma A r r' a t b :
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi (ceq r r') ->
    tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A)
| E_com_tube phi Gamma A r r' a t b :
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi a ->
    tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A)
| E_com_true phi Gamma r r' a t b :
    has_ty phi Gamma (com TBool r r' a t b) TBool ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t ttrue TBool ->
    tm_eq phi Gamma b ttrue TBool ->
    tm_eq phi Gamma (com TBool r r' a t b) ttrue TBool
| E_com_false phi Gamma r r' a t b :
    has_ty phi Gamma (com TBool r r' a t b) TBool ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tfalse TBool ->
    tm_eq phi Gamma b tfalse TBool ->
    tm_eq phi Gamma (com TBool r r' a t b) tfalse TBool
| E_com_pi phi Gamma A B r r' a t b :
    has_ty phi Gamma (com (TPi A B) r r' a t b)
      (ty_dsubst1 r' (TPi A B)) ->
    tm_eq phi Gamma (com (TPi A B) r r' a t b)
      (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B))
| E_lift_U phi Gamma l j :
    wf_ctx phi Gamma -> j < l ->
    tm_eq phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l))
| E_lift_bool phi Gamma l :
    wf_ctx phi Gamma -> tm_eq phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l))
| E_lift_pi phi Gamma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    tm_eq phi Gamma (clift (cpi a b)) (cpi (clift a) (clift b)) (TU (S l))
| E_absurd phi Gamma t A :
    entails phi cbot -> has_ty phi Gamma t A -> tm_eq phi Gamma t abort A
| E_split_l phi Gamma A a t b u :
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    tm_eq phi Gamma (tsplit a t b u) t A
| E_split_r phi Gamma A a t b u :
    has_ty phi Gamma (tsplit a t b u) A -> entails phi b ->
    tm_eq phi Gamma (tsplit a t b u) u A
| E_split_eta phi Gamma A a t b :
    has_ty phi Gamma t A -> entails phi (cor a b) ->
    tm_eq phi Gamma t (tsplit a t b t) A.
End J.

(** * Instances

    Each rule is a constructor. *)

#[export] Instance typing : BaseTyping dim cof S.ty S.tm := {|
  wf_ctx := J.wf_ctx; wf_ty := J.wf_ty; has_ty := J.has_ty; ty_eq := J.ty_eq;
  tm_eq := J.tm_eq; C_nil := J.C_nil; C_cons := J.C_cons; T_var := J.T_var;
  T_conv := J.T_conv; TE_refl := J.TE_refl; TE_sym := J.TE_sym;
  TE_trans := J.TE_trans; E_refl := J.E_refl; E_sym := J.E_sym;
  E_trans := J.E_trans; E_conv := J.E_conv |}.
Canonical Structure typing.

#[export] Instance kanTyping : KanTyping dim cof S.ty S.tm := {|
  T_com := J.T_com; T_abort := J.T_abort; T_split := J.T_split;
  TE_absurd := J.TE_absurd; TE_split := J.TE_split; E_com := J.E_com;
  E_split := J.E_split; E_com_refl := J.E_com_refl; E_com_tube := J.E_com_tube;
  E_absurd := J.E_absurd; E_split_l := J.E_split_l; E_split_r := J.E_split_r;
  E_split_eta := J.E_split_eta |}.
Canonical Structure kanTyping.

#[export] Instance boolTyping : BoolTyping dim cof S.ty S.tm := {|
  W_bool := J.W_bool; T_true := J.T_true; T_false := J.T_false; T_if := J.T_if;
  E_if := J.E_if; E_if_true := J.E_if_true; E_if_false := J.E_if_false |}.
Canonical Structure boolTyping.

#[export] Instance piTyping : PiTyping dim cof S.ty S.tm := {|
  W_pi := J.W_pi; T_lam := J.T_lam; T_app := J.T_app; TE_pi := J.TE_pi;
  E_lam := J.E_lam; E_app := J.E_app; E_app_beta := J.E_app_beta;
  E_lam_eta := J.E_lam_eta |}.
Canonical Structure piTyping.

#[export] Instance univTyping : UnivTyping dim cof S.ty S.tm := {|
  W_U := J.W_U; W_El := J.W_El; T_cU := J.T_cU; T_clift := J.T_clift;
  TE_El := J.TE_El; TE_El_U := J.TE_El_U; TE_El_lift := J.TE_El_lift;
  E_clift := J.E_clift; E_lift_U := J.E_lift_U |}.
Canonical Structure univTyping.

#[export] Instance boolCodeTyping : BoolCodeTyping dim cof S.ty S.tm := {|
  T_cbool := J.T_cbool; TE_El_bool := J.TE_El_bool;
  E_lift_bool := J.E_lift_bool |}.
Canonical Structure boolCodeTyping.

#[export] Instance piCodeTyping : PiCodeTyping dim cof S.ty S.tm := {|
  T_cpi := J.T_cpi; TE_El_pi := J.TE_El_pi; E_cpi := J.E_cpi;
  E_lift_pi := J.E_lift_pi |}.
Canonical Structure piCodeTyping.

#[export] Instance kanBoolTyping : KanBoolTyping dim cof S.ty S.tm := {|
  E_com_true := J.E_com_true; E_com_false := J.E_com_false |}.
Canonical Structure kanBoolTyping.

#[export] Instance kanPiTyping : KanPiTyping dim cof S.ty S.tm := {|
  E_com_pi := J.E_com_pi |}.
Canonical Structure kanPiTyping.

(** The identity of the universe's elements, by Π's lemma over the
    classes. *)
Example lam_id : has_ty [] [] (lam (var 0)) (TPi (TU 0) (TU 0)).
Proof.
  change (TPi (TU 0) (TU 0)) with (TPi (TU 0) (ty_ren S (TU 0))).
  apply lam_id_typed; repeat first [apply C_cons | apply C_nil | apply W_U].
Qed.

End BoolPiU.
