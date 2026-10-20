(** The judgments of C1b-SNe, the fragment of C1b without Kan
    composition, systems or cofibration hypotheses: booleans with a
    non-dependent [if], path types, path abstraction and path
    application, over C1b's syntax.

    Source: Written here, following the rules of
    CartesianPaths.Typing (C1b) for the same formers, which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, MSCS 31, 2021, §2.10
    (path types) and §2.13 (booleans). Departures from C1b:
    - Judgments have no context of cofibrations: no rule of the
      fragment adds one, so every judgment of C1b over its terms that
      needs no [com], system or [abort] is judged under none.
    - [if] is non-dependent: its motive is a type [C] of the context,
      written [tif (ty_ren S C) u v1 v2] in C1b's syntax, so that no
      judgment of the fragment binds a term variable.
    - Congruence of path application asks for the same dimension term
      on both sides: without cofibrations, two dimension terms are
      equal only when they are the same term.

    System: CartesianPaths_SNe. Layer: specification.
    Dependencies: CartesianPaths.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export SyntaxLaws.
Import ListNotations.

(** * Contexts *)

(** [in_ctx Γ n A]: variable [n] has type [A] in [Γ], weakened past the
    entries after it. *)
Inductive in_ctx : list ty -> nat -> ty -> Prop :=
| in_here Gamma A : in_ctx (A :: Gamma) 0 (ty_ren S A)
| in_there Gamma A B n :
    in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A).

(** Weaken the types of a context by one dimension variable, to go
    under a binder of a dimension. *)
Definition dshift_ctx (Gamma : list ty) : list ty := map ty_dshift Gamma.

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

(** * Examples *)

(** The constant path at [true], [Λx.true]. *)
Definition refl_true : tm := plam ttrue.

Example wf_ctx_example : wf_ctx [TBool].
Proof. apply C_cons; [apply C_nil | apply W_bool, C_nil]. Qed.

Example refl_true_typed : has_ty [] refl_true (TPath TBool ttrue ttrue).
Proof.
  apply T_plam.
  - apply T_true, C_nil.
  - apply E_refl, T_true, C_nil.
  - apply E_refl, T_true, C_nil.
Qed.

Example wf_ty_example : wf_ty [] (TPath TBool ttrue ttrue).
Proof. apply W_path; [apply W_bool, C_nil | apply T_true, C_nil ..]. Qed.

(** A variable [p] of a path type from [true] to [false], applied to
    the dimension variable [x]: the term on which Sterling and Angiuli's
    neutrals are unstable, at [x = 0] and [x = 1]. *)
Definition ctx_p : list ty := [TPath TBool ttrue tfalse].

Lemma wf_ctx_p : wf_ctx ctx_p.
Proof.
  apply C_cons; [apply C_nil |].
  apply W_path; [apply W_bool, C_nil | apply T_true, C_nil | apply T_false, C_nil].
Qed.

Lemma p_typed : has_ty ctx_p (var 0) (TPath TBool ttrue tfalse).
Proof. apply (T_var _ _ _ wf_ctx_p (in_here [] _)). Qed.

Example papp_var_typed : has_ty ctx_p (papp (var 0) (dvar 0)) TBool.
Proof. exact (T_papp _ _ _ _ _ _ p_typed). Qed.

Example ty_eq_example :
  ty_eq [] (TPath TBool (tif (ty_ren S TBool) ttrue ttrue tfalse) ttrue)
    (TPath TBool ttrue ttrue).
Proof.
  apply TE_path.
  - apply TE_refl, W_bool, C_nil.
  - apply E_if_true; [apply W_bool, C_nil | apply T_true, C_nil | apply T_false, C_nil].
  - apply E_refl, T_true, C_nil.
Qed.

(** At [0], [p] is [true]. *)
Example papp0_example : tm_eq ctx_p (papp (var 0) d0) ttrue TBool.
Proof. exact (E_papp0 _ _ _ _ _ p_typed). Qed.
