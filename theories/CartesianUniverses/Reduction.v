(** The reduction of C4: C3's typed weak-head reduction of terms, with
    the steps of lifts on codes and of the composition in a universe,
    and examples of them.

    Source: Written here, following C3's [Reduction.v]
    (CartesianCircle), whose rules and departures from Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §2
    (pp. 2–4), these keep, with the universes of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.12 (pp. 449–450), in place
    of Huber's one universe [U], whose reductions and composition are
    on pp. 4–5.

    [red φ Γ t t' A] is C3's relation, whose departures from Huber's
    are kept: among them, path types dependent over their dimension,
    whose β and congruence rules give the line's type at [r] where
    Huber's [Path] gives its one type, and [com] by its type in the
    Cartesian forms of Angiuli et al.'s equations. These rules are
    added:
    - [com] in [U l] reduces to [com_u], the right side of the equation
      [E_com_U] of [Typing.v], a Glue code along a system of codes.
      Huber's rule for [comp] in [U] (p. 5) gives a Glue type along the
      composition's cofibration [φ] alone; [com_u]'s cofibration also
      has the face [r = r']. The rule takes the typing of the redex as
      premise, as C3's rules of [com] by its type do.
    - A lift of a code of a type former reduces to that code with its
      code arguments lifted, by the equations [E_lift_*] of
      [Typing.v], each taking the premises of the code's typing rule
      as its equation does; a lift reduces in its argument otherwise.
    - The β step of paths takes the typing of the body, as [E_path_beta]
      does, beside C3's typing of the redex.
    Codes are values: a code is a type in [U l] read by [TEl], and, as
    C3 has no reduction of types, C4 does not reduce [TEl] of a code to
    the type it decodes to, so no rule reduces [com] at [TEl a].

    System: CartesianUniverses. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export Examples.
Import ListNotations.

(** * The relation *)

Inductive red (phi : list cof) (Gamma : list ty) : tm -> tm -> ty -> Prop :=
| R_conv t t' A B :
    red phi Gamma t t' A -> ty_eq phi Gamma A B -> red phi Gamma t t' B
(* Booleans *)
| R_if_true C v1 v2 :
    has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    red phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C)
| R_if_false C v1 v2 :
    has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    red phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C)
| R_if C u u' v1 v2 :
    wf_ty phi (TBool :: Gamma) C ->
    has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
    has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
    red phi Gamma u u' TBool ->
    red phi Gamma (tif C u v1 v2) (tif C u' v1 v2) (ty_subst1 u C)
(* Π and Σ *)
| R_app_beta A B t u :
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma u A ->
    red phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B)
| R_app A B t t' u :
    red phi Gamma t t' (TPi A B) -> has_ty phi Gamma u A ->
    red phi Gamma (app t u) (app t' u) (ty_subst1 u B)
| R_fst_beta A B u v :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
    red phi Gamma (fst (pair u v)) u A
| R_snd_beta A B u v :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
    has_ty phi Gamma (snd (pair u v)) (ty_subst1 u B) ->
    red phi Gamma (snd (pair u v)) v (ty_subst1 u B)
| R_fst A B t t' :
    red phi Gamma t t' (TSigma A B) -> red phi Gamma (fst t) (fst t') A
| R_snd A B t t' :
    red phi Gamma t t' (TSigma A B) ->
    red phi Gamma (snd t) (snd t') (ty_subst1 (fst t) B)
(* Paths *)
| R_path_beta A a0 a1 t r :
    has_ty phi Gamma (plam t) (TPath A a0 a1) ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    red phi Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A)
| R_papp A a0 a1 t t' r :
    red phi Gamma t t' (TPath A a0 a1) ->
    red phi Gamma (papp t r) (papp t' r) (ty_dsubst1 r A)
(* The Kan operation, by its type *)
| R_com_true r r' a t :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) TBool ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
    has_ty phi Gamma ttrue TBool ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) ttrue TBool ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t ttrue TBool ->
    red phi Gamma (com TBool r r' a t ttrue) ttrue TBool
| R_com_false r r' a t :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) TBool ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
    has_ty phi Gamma tfalse TBool ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) tfalse TBool ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tfalse TBool ->
    red phi Gamma (com TBool r r' a t tfalse) tfalse TBool
| R_com_bool r r' a t b b' :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) TBool ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
    has_ty phi Gamma b TBool ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b TBool ->
    red phi Gamma b b' TBool ->
    red phi Gamma (com TBool r r' a t b) (com TBool r r' a t b') TBool
| R_com_path A a0 a1 r r' a t b :
    has_ty phi Gamma (com (TPath A a0 a1) r r' a t b)
      (ty_dsubst1 r' (TPath A a0 a1)) ->
    red phi Gamma (com (TPath A a0 a1) r r' a t b)
      (com_path A a0 a1 r r' a t b) (ty_dsubst1 r' (TPath A a0 a1))
| R_com_pi A B r r' a t b :
    has_ty phi Gamma (com (TPi A B) r r' a t b)
      (ty_dsubst1 r' (TPi A B)) ->
    red phi Gamma (com (TPi A B) r r' a t b)
      (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B))
| R_com_sigma A B r r' a t b :
    has_ty phi Gamma (com (TSigma A B) r r' a t b)
      (ty_dsubst1 r' (TSigma A B)) ->
    red phi Gamma (com (TSigma A B) r r' a t b)
      (com_sigma A B r r' a t b) (ty_dsubst1 r' (TSigma A B))
| R_com_glue a T f B r r' c t b :
    has_ty phi Gamma (com (TGlue a T f B) r r' c t b)
      (ty_dsubst1 r' (TGlue a T f B)) ->
    red phi Gamma (com (TGlue a T f B) r r' c t b)
      (com_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B))
| R_com_U l r r' a t b :
    has_ty phi Gamma (com (TU l) r r' a t b) (ty_dsubst1 r' (TU l)) ->
    red phi Gamma (com (TU l) r r' a t b) (com_u r r' a t b)
      (ty_dsubst1 r' (TU l))
(* Glue *)
| R_glue_face a T f B t u :
    has_ty phi Gamma (glue a t u) (TGlue a T f B) -> entails phi a ->
    red phi Gamma (glue a t u) t (TGlue a T f B)
| R_unglue_beta a T f B t u :
    wf_ty phi Gamma (TGlue a T f B) ->
    has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B -> ~ entails phi a ->
    red phi Gamma (unglue a f (glue a t u)) u B
| R_unglue_face a T f B g :
    has_ty (a :: phi) Gamma f (equiv T B) ->
    has_ty phi Gamma g (TGlue a T f B) -> entails phi a ->
    red phi Gamma (unglue a f g) (app (equiv_fun f) g) B
| R_unglue a T f B g g' :
    has_ty (a :: phi) Gamma f (equiv T B) ->
    red phi Gamma g g' (TGlue a T f B) -> ~ entails phi a ->
    red phi Gamma (unglue a f g) (unglue a f g') B
(* The circle *)
| R_s1ind_base C b l :
    has_ty phi Gamma (s1ind C b l tbase) (ty_subst1 tbase C) ->
    red phi Gamma (s1ind C b l tbase) b (ty_subst1 tbase C)
| R_s1ind_loop C b l r :
    has_ty phi Gamma (s1ind C b l (tloop r)) (ty_subst1 (tloop r) C) ->
    red phi Gamma (s1ind C b l (tloop r)) (tm_dsubst1 r l)
      (ty_subst1 (tloop r) C)
| R_s1ind_com C b l r r' a t u :
    has_ty phi Gamma (s1ind C b l (com TS1 r r' a t u))
      (ty_subst1 (com TS1 r r' a t u) C) ->
    red phi Gamma (s1ind C b l (com TS1 r r' a t u))
      (s1ind_com C b l r r' a t u) (ty_subst1 (com TS1 r r' a t u) C)
| R_s1ind C b l x x' :
    wf_ty phi (TS1 :: Gamma) C ->
    has_ty phi Gamma b (ty_subst1 tbase C) ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) l
      (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
    tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
    tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
    red phi Gamma x x' TS1 ->
    red phi Gamma (s1ind C b l x) (s1ind C b l x') (ty_subst1 x C)
(* Lifts *)
| R_lift_U l j :
    wf_ctx phi Gamma -> j < l ->
    red phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l))
| R_lift_bool l :
    wf_ctx phi Gamma -> red phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l))
| R_lift_s1 l :
    wf_ctx phi Gamma -> red phi Gamma (clift (cs1 l)) (cs1 (S l)) (TU (S l))
| R_lift_pi l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    red phi Gamma (clift (cpi a b)) (cpi (clift a) (clift b)) (TU (S l))
| R_lift_sigma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    red phi Gamma (clift (csigma a b)) (csigma (clift a) (clift b)) (TU (S l))
| R_lift_path l a a0 a1 :
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) ->
    has_ty phi Gamma a0 (TEl (tm_dsubst1 d0 a)) ->
    has_ty phi Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
    red phi Gamma (clift (cpath a a0 a1)) (cpath (clift a) a0 a1) (TU (S l))
| R_lift_glue l c t f b :
    has_ty phi Gamma b (TU l) -> has_ty (c :: phi) Gamma t (TU l) ->
    has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
    red phi Gamma (clift (cglue c t f b)) (cglue c (clift t) f (clift b))
      (TU (S l))
| R_clift l a a' :
    red phi Gamma a a' (TU l) -> red phi Gamma (clift a) (clift a') (TU (S l))
(* Systems *)
| R_split_l A a t b u :
    has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    red phi Gamma (tsplit a t b u) t A
| R_split_r A a t b u :
    has_ty phi Gamma (tsplit a t b u) A -> ~ entails phi a -> entails phi b ->
    red phi Gamma (tsplit a t b u) u A.

(** Sequences of steps, each at the type of the first term. *)
Inductive reds (phi : list cof) (Gamma : list ty) : tm -> tm -> ty -> Prop :=
| reds_refl t A : has_ty phi Gamma t A -> reds phi Gamma t t A
| reds_step t u v A :
    red phi Gamma t u A -> reds phi Gamma u v A -> reds phi Gamma t v A.

(** * Examples *)

(** A lift of the code of [bool] reduces to the code one level up, and
    a composition in a universe to [com_u]; C3's [Reduction.v] has
    examples of the rules C4 shares with C3. *)
Example red_clift_cbool : red [] [] (clift (cbool 0)) (cbool 1) (TU 1).
Proof. exact (R_lift_bool _ _ _ (C_nil _)). Qed.

Example red_com_U phi l r r' a t b :
  has_ty phi [] (com (TU l) r r' a t b) (TU l) ->
  red phi [] (com (TU l) r r' a t b) (com_u r r' a t b) (TU l).
Proof. exact (R_com_U _ _ l r r' a t b). Qed.
