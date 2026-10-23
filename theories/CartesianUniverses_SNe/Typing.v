(** The judgments of C4-SNe, C1b-SNe's fragment with one Tarski
    universe: booleans with a non-dependent [if], path types, path
    abstraction and path application, and the universe [TU 0] with the
    codes [cbool 0] of booleans and [cpath a a0 a1] of path types,
    decoded by [TEl], over C4's syntax. It is the variant of the
    experiment "Injectivity under a cubical universe"
    (docs/system-map.md, "Experiments"): with [TEl], two types with
    different heads can be equal, as Examples.v shows.

    Source: Written here, following the rules of
    CartesianPaths_SNe.Typing (C1b-SNe) for booleans and paths, and
    those of CartesianUniverses.Typing (C4) for the universe, its codes
    and their decoding, and for [E_path_beta], which takes the typing of
    the body, as C4's does, so that presupposition (Presupposition.v)
    needs no injectivity of path types, and for [TE_El_path], which
    takes the premises of [T_cpath] rather than its conclusion, an
    equivalent rule (Presupposition.v's [cpath_inv]) whose premises
    the soundness proof's induction reaches; these follow Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, MSCS 31, 2021, §2.10 (path types),
    §2.12 (universes) and §2.13 (booleans). Departures from C4:
    - As in C1b-SNe, judgments have no context of cofibrations, [if] is
      non-dependent and congruence of path application asks for the
      same dimension term on both sides.
    - One universe, [TU 0], with only the codes of booleans and of
      path types: no [cU], no lifts, and no code of a type outside the
      fragment.
    - The universe has no composition, since the fragment has none, so
      it needs no Glue types.

    System: CartesianUniverses_SNe. Layer: specification.
    Dependencies: CartesianUniverses.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export ContextLaws.
Import ListNotations.

(** * The judgments *)

Inductive wf_ctx : list ty -> Prop :=
| C_nil : wf_ctx []
| C_cons Gamma A : wf_ctx Gamma -> wf_ty Gamma A -> wf_ctx (A :: Gamma)

with wf_ty : list ty -> ty -> Prop :=
| W_bool Gamma : wf_ctx Gamma -> wf_ty Gamma TBool
| W_path Gamma A a0 a1 :
    wf_ty (dshift_ctx Gamma) A ->
    has_ty Gamma a0 (ty_dsubst1 d0 A) ->
    has_ty Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty Gamma (TPath A a0 a1)
| W_U Gamma : wf_ctx Gamma -> wf_ty Gamma (TU 0)
| W_El Gamma a : has_ty Gamma a (TU 0) -> wf_ty Gamma (TEl a)

with has_ty : list ty -> tm -> ty -> Prop :=
| T_var Gamma n A : wf_ctx Gamma -> in_ctx Gamma n A -> has_ty Gamma (var n) A
| T_true Gamma : wf_ctx Gamma -> has_ty Gamma ttrue TBool
| T_false Gamma : wf_ctx Gamma -> has_ty Gamma tfalse TBool
| T_if Gamma C u v1 v2 :
    wf_ty Gamma C -> has_ty Gamma u TBool ->
    has_ty Gamma v1 C -> has_ty Gamma v2 C ->
    has_ty Gamma (tif (ty_ren S C) u v1 v2) C
| T_plam Gamma A t a0 a1 :
    has_ty (dshift_ctx Gamma) t A ->
    tm_eq Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
    tm_eq Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
    has_ty Gamma (plam t) (TPath A a0 a1)
| T_papp Gamma A a0 a1 t r :
    has_ty Gamma t (TPath A a0 a1) ->
    has_ty Gamma (papp t r) (ty_dsubst1 r A)
| T_cbool Gamma : wf_ctx Gamma -> has_ty Gamma (cbool 0) (TU 0)
| T_cpath Gamma a a0 a1 :
    has_ty (dshift_ctx Gamma) a (TU 0) ->
    has_ty Gamma a0 (TEl (tm_dsubst1 d0 a)) ->
    has_ty Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
    has_ty Gamma (cpath a a0 a1) (TU 0)
| T_conv Gamma t A B :
    has_ty Gamma t A -> ty_eq Gamma A B -> has_ty Gamma t B

with ty_eq : list ty -> ty -> ty -> Prop :=
| TE_refl Gamma A : wf_ty Gamma A -> ty_eq Gamma A A
| TE_sym Gamma A B : ty_eq Gamma A B -> ty_eq Gamma B A
| TE_trans Gamma A B C :
    ty_eq Gamma A B -> ty_eq Gamma B C -> ty_eq Gamma A C
| TE_path Gamma A A' a0 a0' a1 a1' :
    ty_eq (dshift_ctx Gamma) A A' ->
    tm_eq Gamma a0 a0' (ty_dsubst1 d0 A) ->
    tm_eq Gamma a1 a1' (ty_dsubst1 d1 A) ->
    ty_eq Gamma (TPath A a0 a1) (TPath A' a0' a1')
| TE_El Gamma a a' :
    tm_eq Gamma a a' (TU 0) -> ty_eq Gamma (TEl a) (TEl a')
| TE_El_bool Gamma : wf_ctx Gamma -> ty_eq Gamma (TEl (cbool 0)) TBool
| TE_El_path Gamma a a0 a1 :
    has_ty (dshift_ctx Gamma) a (TU 0) ->
    has_ty Gamma a0 (TEl (tm_dsubst1 d0 a)) ->
    has_ty Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
    ty_eq Gamma (TEl (cpath a a0 a1)) (TPath (TEl a) a0 a1)

with tm_eq : list ty -> tm -> tm -> ty -> Prop :=
| E_refl Gamma t A : has_ty Gamma t A -> tm_eq Gamma t t A
| E_sym Gamma t u A : tm_eq Gamma t u A -> tm_eq Gamma u t A
| E_trans Gamma t u v A :
    tm_eq Gamma t u A -> tm_eq Gamma u v A -> tm_eq Gamma t v A
| E_conv Gamma t u A B :
    tm_eq Gamma t u A -> ty_eq Gamma A B -> tm_eq Gamma t u B
(* Congruences *)
| E_if Gamma C C' u u' v1 v1' v2 v2' :
    ty_eq Gamma C C' -> tm_eq Gamma u u' TBool ->
    tm_eq Gamma v1 v1' C -> tm_eq Gamma v2 v2' C ->
    tm_eq Gamma (tif (ty_ren S C) u v1 v2) (tif (ty_ren S C') u' v1' v2') C
| E_plam Gamma A t t' a0 a1 :
    tm_eq (dshift_ctx Gamma) t t' A ->
    tm_eq Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
    tm_eq Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
    tm_eq Gamma (plam t) (plam t') (TPath A a0 a1)
| E_papp Gamma A a0 a1 t t' r :
    tm_eq Gamma t t' (TPath A a0 a1) ->
    tm_eq Gamma (papp t r) (papp t' r) (ty_dsubst1 r A)
| E_cpath Gamma a a' a0 a0' a1 a1' :
    tm_eq (dshift_ctx Gamma) a a' (TU 0) ->
    tm_eq Gamma a0 a0' (TEl (tm_dsubst1 d0 a)) ->
    tm_eq Gamma a1 a1' (TEl (tm_dsubst1 d1 a)) ->
    tm_eq Gamma (cpath a a0 a1) (cpath a' a0' a1') (TU 0)
(* Booleans *)
| E_if_true Gamma C v1 v2 :
    wf_ty Gamma C -> has_ty Gamma v1 C -> has_ty Gamma v2 C ->
    tm_eq Gamma (tif (ty_ren S C) ttrue v1 v2) v1 C
| E_if_false Gamma C v1 v2 :
    wf_ty Gamma C -> has_ty Gamma v1 C -> has_ty Gamma v2 C ->
    tm_eq Gamma (tif (ty_ren S C) tfalse v1 v2) v2 C
(* Paths *)
| E_path_beta Gamma A a0 a1 t r :
    has_ty Gamma (plam t) (TPath A a0 a1) ->
    has_ty (dshift_ctx Gamma) t A ->
    tm_eq Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A)
| E_path_eta Gamma A a0 a1 t :
    has_ty Gamma t (TPath A a0 a1) ->
    tm_eq Gamma t (plam (papp (tm_dshift t) (dvar 0))) (TPath A a0 a1)
| E_papp0 Gamma A a0 a1 t :
    has_ty Gamma t (TPath A a0 a1) ->
    tm_eq Gamma (papp t d0) a0 (ty_dsubst1 d0 A)
| E_papp1 Gamma A a0 a1 t :
    has_ty Gamma t (TPath A a0 a1) ->
    tm_eq Gamma (papp t d1) a1 (ty_dsubst1 d1 A).

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
  with wf_ty_mut := Induction for wf_ty Sort Prop
  with has_ty_mut := Induction for has_ty Sort Prop
  with ty_eq_mut := Induction for ty_eq Sort Prop
  with tm_eq_mut := Induction for tm_eq Sort Prop.
Combined Scheme judg_mut from wf_ctx_mut, wf_ty_mut, has_ty_mut, ty_eq_mut,
  tm_eq_mut.
