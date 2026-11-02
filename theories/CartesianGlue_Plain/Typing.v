(** The judgments of C2-Plain, the fragment of C2 that the experiment
    "Lifting plainness from C2's Dec" runs on: booleans with a
    dependent [if], Glue types with [glue] and [unglue], [abort] and
    systems, under a context of cofibrations and a context of types,
    over C2's syntax.

    Source: Written here, following the rules of
    CartesianGlue.Typing (C2) for the same formers, which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, MSCS 31, 2021,
    published version, §2.4 (abort and systems, p. 440), §2.11 (Glue
    types, pp. 447–449) and §2.13 (booleans, p. 451). Departures from
    C2:
    - No Π, Σ or path types, and no Kan composition.
    - An equivalence is a pair [qeqv f g] of open terms, [f] from [T]
      to [B] and [g] from [B] to [T], in C2's syntax a pair of
      λ-abstractions. Only [f] acts, in [unglue] where the cofibration
      holds and in the boundary of [glue], as only C2's [equiv_fun]
      does outside Kan composition; [g] stands for the rest of C2's
      equivalence, which [TE_glue] still asks equal. A Glue type and
      [unglue] are typed only at such a pair.
    - Without Π, the function of an equivalence is applied by
      substitution: [unglue a (qeqv f g) h] where [a] holds is
      [f[h/x]].
    - The congruence of [unglue] asks that the Glue type be a type,
      which C2's presupposes, so that the open terms of the two
      equivalences are judged in contexts that are well formed; and
      so does [T_unglue], as C2's asks that its equivalence be typed,
      so that functionality of substitution (Functionality.v) needs
      no presupposition (decisions.md, 2026-11-01).
    The other departures of C2's rules are kept.

    System: CartesianGlue_Plain. Layer: specification.
    Dependencies: CartesianGlue.ContextLaws, CartesianInterval.Entailment,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Entailment.
From Loquat.CartesianGlue Require Export ContextLaws.
Import ListNotations.

(** An equivalence of the fragment: [f] from [T] to [B] and [g] from
    [B] to [T], each with its argument as the variable 0. *)
Definition qeqv (f g : tm) : tm := pair (lam f) (lam g).

(** * The judgments *)

Inductive wf_ctx : list cof -> list ty -> Prop :=
| C_nil phi : wf_ctx phi []
| C_cons phi Gamma A :
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma)

with wf_ty : list cof -> list ty -> ty -> Prop :=
| W_bool phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma TBool
| W_glue phi Gamma a T f g B :
    wf_ty phi Gamma B -> wf_ty (a :: phi) Gamma T ->
    has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) ->
    has_ty (a :: phi) (B :: Gamma) g (ty_ren S T) ->
    wf_ty phi Gamma (TGlue a T (qeqv f g) B)

with has_ty : list cof -> list ty -> tm -> ty -> Prop :=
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
| T_glue phi Gamma a T f g B t u :
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
    has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (tm_subst1 t f) u B ->
    has_ty phi Gamma (glue a t u) (TGlue a T (qeqv f g) B)
| T_unglue phi Gamma a T f g B h :
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
    has_ty phi Gamma h (TGlue a T (qeqv f g) B) ->
    has_ty phi Gamma (unglue a (qeqv f g) h) B
| T_abort phi Gamma A :
    entails phi cbot -> wf_ty phi Gamma A -> has_ty phi Gamma abort A
| T_split phi Gamma A a t b u :
    entails phi (cor a b) -> wf_ty phi Gamma A ->
    has_ty (a :: phi) Gamma t A -> has_ty (b :: phi) Gamma u A ->
    tm_eq (b :: a :: phi) Gamma t u A ->
    has_ty phi Gamma (tsplit a t b u) A
| T_conv phi Gamma t A B :
    has_ty phi Gamma t A -> ty_eq phi Gamma A B -> has_ty phi Gamma t B

with ty_eq : list cof -> list ty -> ty -> ty -> Prop :=
| TE_refl phi Gamma A : wf_ty phi Gamma A -> ty_eq phi Gamma A A
| TE_sym phi Gamma A B : ty_eq phi Gamma A B -> ty_eq phi Gamma B A
| TE_trans phi Gamma A B C :
    ty_eq phi Gamma A B -> ty_eq phi Gamma B C -> ty_eq phi Gamma A C
| TE_glue phi Gamma a a' T T' f f' g g' B B' :
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    ty_eq (a :: phi) Gamma T T' ->
    tm_eq (a :: phi) (T :: Gamma) f f' (ty_ren S B) ->
    tm_eq (a :: phi) (B :: Gamma) g g' (ty_ren S T) ->
    ty_eq phi Gamma B B' ->
    ty_eq phi Gamma (TGlue a T (qeqv f g) B) (TGlue a' T' (qeqv f' g') B')
| TE_glue_face phi Gamma a T e B :
    wf_ty phi Gamma (TGlue a T e B) -> entails phi a ->
    ty_eq phi Gamma (TGlue a T e B) T
| TE_absurd phi Gamma A B :
    entails phi cbot -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq phi Gamma A B
| TE_split phi Gamma A B a b :
    entails phi (cor a b) -> wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    ty_eq (a :: phi) Gamma A B -> ty_eq (b :: phi) Gamma A B ->
    ty_eq phi Gamma A B

with tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop :=
(* Equivalence and conversion *)
| E_refl phi Gamma t A : has_ty phi Gamma t A -> tm_eq phi Gamma t t A
| E_sym phi Gamma t u A : tm_eq phi Gamma t u A -> tm_eq phi Gamma u t A
| E_trans phi Gamma t u v A :
    tm_eq phi Gamma t u A -> tm_eq phi Gamma u v A -> tm_eq phi Gamma t v A
| E_conv phi Gamma t u A B :
    tm_eq phi Gamma t u A -> ty_eq phi Gamma A B -> tm_eq phi Gamma t u B
(* Congruence *)
| E_if phi Gamma C C' u u' v1 v1' v2 v2' :
    ty_eq phi (TBool :: Gamma) C C' ->
    tm_eq phi Gamma u u' TBool ->
    tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C) ->
    tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C)
| E_split phi Gamma A a a' t t' b b' u u' :
    has_ty phi Gamma (tsplit a t b u) A ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    entails (b :: phi) b' -> entails (b' :: phi) b ->
    tm_eq (a :: phi) Gamma t t' A -> tm_eq (b :: phi) Gamma u u' A ->
    tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A
| E_glue phi Gamma a a' T f g B t t' u u' :
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (a :: phi) Gamma t t' T -> tm_eq phi Gamma u u' B ->
    tm_eq (a :: phi) Gamma (tm_subst1 t f) u B ->
    tm_eq phi Gamma (glue a t u) (glue a' t' u') (TGlue a T (qeqv f g) B)
| E_unglue phi Gamma a a' T f f' g g' B h h' :
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
    has_ty phi Gamma h (TGlue a T (qeqv f g) B) ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (a :: phi) (T :: Gamma) f f' (ty_ren S B) ->
    tm_eq (a :: phi) (B :: Gamma) g g' (ty_ren S T) ->
    tm_eq phi Gamma h h' (TGlue a T (qeqv f g) B) ->
    tm_eq phi Gamma (unglue a (qeqv f g) h) (unglue a' (qeqv f' g') h') B
(* Booleans *)
| E_if_true phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C)
| E_if_false phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C)
(* Glue *)
| E_glue_face phi Gamma a T e B t u :
    has_ty phi Gamma (glue a t u) (TGlue a T e B) -> entails phi a ->
    tm_eq phi Gamma (glue a t u) t (TGlue a T e B)
| E_unglue_face phi Gamma a T f g B h :
    has_ty phi Gamma h (TGlue a T (qeqv f g) B) -> entails phi a ->
    tm_eq phi Gamma (unglue a (qeqv f g) h) (tm_subst1 h f) B
| E_unglue_beta phi Gamma a T f g B t u :
    wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
    has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (tm_subst1 t f) u B ->
    tm_eq phi Gamma (unglue a (qeqv f g) (glue a t u)) u B
| E_glue_eta phi Gamma a T f g B h :
    has_ty phi Gamma h (TGlue a T (qeqv f g) B) ->
    tm_eq phi Gamma h (glue a h (unglue a (qeqv f g) h))
      (TGlue a T (qeqv f g) B)
(* Cofibrations *)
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

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
  with wf_ty_mut := Induction for wf_ty Sort Prop
  with has_ty_mut := Induction for has_ty Sort Prop
  with ty_eq_mut := Induction for ty_eq Sort Prop
  with tm_eq_mut := Induction for tm_eq Sort Prop.
Combined Scheme judg_mut from wf_ctx_mut, wf_ty_mut, has_ty_mut, ty_eq_mut,
  tm_eq_mut.
