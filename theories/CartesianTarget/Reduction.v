(** The reduction of C5: C4's typed weak-head reduction of terms, with
    the steps of its new types, and examples of them.

    Source: Written here, following C4's [Reduction.v]
    (CartesianUniverses), whose rules and departures, from Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §2
    (pp. 2–4) and from Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.12 (pp. 449–450), these keep, with the steps
    of [nat] (§2.14, pp. 451–452), J on a pair (§2.16, p. 454) and the composition
    in an identity type (§2.16, p. 455).

    [red φ Γ t t' A] is C4's relation, whose departures from Huber's
    are kept: among them, path types dependent over their dimension,
    whose β and congruence rules give the line's type at [r] where
    Huber's [Path] gives its one type, [com] by its type in the
    Cartesian forms of Angiuli et al.'s equations, and no reduction of
    types. These rules are added, each
    the left-to-right direction of an equation of [Typing.v], taking
    that equation's premises, or the typing of its left side where the
    equation does:
    - [natrec] on [zero] and on [succ], [sumrec] on an injection, and J
      on [idpair], the equations of [E_natrec_zero], [E_natrec_succ],
      [E_sumrec_inl], [E_sumrec_inr] and [E_idJ_pair]; each eliminator,
      and [emptyrec], reduces in its scrutinee otherwise;
    - [com] at [nat] on the base [zero], as C4's at [bool]: the tube
      equals [zero], and the result is [zero]. [com] at [unit] reduces
      to [tstar], by η;
    - [com] at [nat], a sum and an identity type where the tube and the
      base are syntactically [succ], the same injection or [idpair],
      the equations [E_com_succ], [E_com_inl], [E_com_inr] and
      [E_com_id] read on those syntactic forms, since they name the
      tube's parts, which an equation for an arbitrary tube equal to
      such a form could choose only up to equality; such a com also
      reduces in its base. The tube of [E_com_zero] is not named, so
      the step of [zero] keeps its equation, as C4's at [bool] does.
      The empty type has no rule of [com]: no head form of its base
      decides a step;
    - a lift of a code of a new type former, by the equations [E_lift_*].
    A [com] at one of these types whose base is in head form and whose
    tube does not match it stays a value, as at [bool] when the tube
    does not equal the base's boolean: the composition is a formal
    constructor there, and the eliminators do not compute on it
    ([Typing.v]).

    System: CartesianTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Typing.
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
| R_com_zero r r' a t :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) TNat ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TNat ->
    has_ty phi Gamma tzero TNat ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) tzero TNat ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tzero TNat ->
    red phi Gamma (com TNat r r' a t tzero) tzero TNat
| R_com_succ r r' a t b :
    has_ty phi Gamma (com TNat r r' a (tsucc t) (tsucc b)) TNat ->
    has_ty phi Gamma (com TNat r r' a t b) TNat ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (tsucc t) TNat ->
    has_ty phi Gamma (tsucc b) TNat ->
    red phi Gamma (com TNat r r' a (tsucc t) (tsucc b))
      (tsucc (com TNat r r' a t b)) TNat
| R_com_nat r r' a t b b' :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) TNat ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TNat ->
    has_ty phi Gamma b TNat ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b TNat ->
    red phi Gamma b b' TNat ->
    red phi Gamma (com TNat r r' a t b) (com TNat r r' a t b') TNat
| R_com_unit r r' a t b :
    has_ty phi Gamma (com TUnit r r' a t b) (ty_dsubst1 r' TUnit) ->
    red phi Gamma (com TUnit r r' a t b) tstar (ty_dsubst1 r' TUnit)
| R_com_inl A B r r' a t b :
    has_ty phi Gamma (com (TSum A B) r r' a (tinl t) (tinl b))
      (ty_dsubst1 r' (TSum A B)) ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (tinl t) (TSum A B) ->
    has_ty phi Gamma (tinl b) (ty_dsubst1 r (TSum A B)) ->
    red phi Gamma (com (TSum A B) r r' a (tinl t) (tinl b))
      (tinl (com A r r' a t b)) (ty_dsubst1 r' (TSum A B))
| R_com_inr A B r r' a t b :
    has_ty phi Gamma (com (TSum A B) r r' a (tinr t) (tinr b))
      (ty_dsubst1 r' (TSum A B)) ->
    has_ty phi Gamma (com B r r' a t b) (ty_dsubst1 r' B) ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (tinr t) (TSum A B) ->
    has_ty phi Gamma (tinr b) (ty_dsubst1 r (TSum A B)) ->
    red phi Gamma (com (TSum A B) r r' a (tinr t) (tinr b))
      (tinr (com B r r' a t b)) (ty_dsubst1 r' (TSum A B))
| R_com_sum A B r r' a t b b' :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (TSum A B) ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TSum A B) ->
    has_ty phi Gamma b (ty_dsubst1 r (TSum A B)) ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TSum A B)) ->
    red phi Gamma b b' (ty_dsubst1 r (TSum A B)) ->
    red phi Gamma (com (TSum A B) r r' a t b) (com (TSum A B) r r' a t b')
      (ty_dsubst1 r' (TSum A B))
| R_com_idpair A a0 a1 r r' a ct t cb b :
    has_ty phi Gamma (com (TId A a0 a1) r r' a (idpair ct t) (idpair cb b))
      (ty_dsubst1 r' (TId A a0 a1)) ->
    has_ty phi Gamma (com_id A a0 a1 r r' a ct t cb b) (ty_dsubst1 r' (TId A a0 a1)) ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (idpair ct t) (TId A a0 a1) ->
    has_ty phi Gamma (idpair cb b) (ty_dsubst1 r (TId A a0 a1)) ->
    red phi Gamma (com (TId A a0 a1) r r' a (idpair ct t) (idpair cb b))
      (com_id A a0 a1 r r' a ct t cb b) (ty_dsubst1 r' (TId A a0 a1))
| R_com_id A a0 a1 r r' a t b b' :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (TId A a0 a1) ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TId A a0 a1) ->
    has_ty phi Gamma b (ty_dsubst1 r (TId A a0 a1)) ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TId A a0 a1)) ->
    red phi Gamma b b' (ty_dsubst1 r (TId A a0 a1)) ->
    red phi Gamma (com (TId A a0 a1) r r' a t b) (com (TId A a0 a1) r r' a t b')
      (ty_dsubst1 r' (TId A a0 a1))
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
(* Natural numbers, the empty type and sums *)
| R_natrec_zero C z s :
    has_ty phi Gamma (natrec C z s tzero) (ty_subst1 tzero C) ->
    red phi Gamma (natrec C z s tzero) z (ty_subst1 tzero C)
| R_natrec_succ C z s n :
    has_ty phi Gamma (natrec C z s (tsucc n)) (ty_subst1 (tsucc n) C) ->
    red phi Gamma (natrec C z s (tsucc n))
      (tm_subst (scons (natrec C z s n) (scons n var)) s) (ty_subst1 (tsucc n) C)
| R_natrec C z s n n' :
    wf_ty phi (TNat :: Gamma) C ->
    has_ty phi Gamma z (ty_subst1 tzero C) ->
    has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C) ->
    red phi Gamma n n' TNat ->
    red phi Gamma (natrec C z s n) (natrec C z s n') (ty_subst1 n C)
| R_emptyrec C e e' :
    wf_ty phi (TEmpty :: Gamma) C ->
    red phi Gamma e e' TEmpty ->
    red phi Gamma (emptyrec C e) (emptyrec C e') (ty_subst1 e C)
| R_sumrec_inl A B C l r t :
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma t A ->
    red phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C)
| R_sumrec_inr A B C l r t :
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma t B ->
    red phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C)
| R_sumrec A B C l r s s' :
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    red phi Gamma s s' (TSum A B) ->
    red phi Gamma (sumrec C l r s) (sumrec C l r s') (ty_subst1 s C)
(* Identity types *)
| R_idJ_pair A a0 a1 C c a p :
    wf_ty phi Gamma (TId A a0 a1) ->
    has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
    tm_eq (a :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) ->
    wf_ty phi Gamma A -> wf_ty phi Gamma (singleton A a1) ->
    wf_ty phi (singleton A a1 :: Gamma) C ->
    has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C) ->
    red phi Gamma (idJ A C c (idpair a p)) (idJ_pair A C c a p)
      (ty_subst1 (pair a0 (idpair a p)) C)
| R_idJ A a0 a1 C c p p' :
    wf_ty phi Gamma A -> wf_ty phi Gamma (singleton A a1) ->
    wf_ty phi (singleton A a1 :: Gamma) C ->
    has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C) ->
    red phi Gamma p p' (TId A a0 a1) ->
    red phi Gamma (idJ A C c p) (idJ A C c p') (ty_subst1 (pair a0 p) C)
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
| R_lift_nat l :
    wf_ctx phi Gamma -> red phi Gamma (clift (cnat l)) (cnat (S l)) (TU (S l))
| R_lift_empty l :
    wf_ctx phi Gamma -> red phi Gamma (clift (cempty l)) (cempty (S l)) (TU (S l))
| R_lift_unit l :
    wf_ctx phi Gamma -> red phi Gamma (clift (cunit l)) (cunit (S l)) (TU (S l))
| R_lift_sum l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
    red phi Gamma (clift (csum a b)) (csum (clift a) (clift b)) (TU (S l))
| R_lift_id l a a0 a1 :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma a0 (TEl a) ->
    has_ty phi Gamma a1 (TEl a) ->
    red phi Gamma (clift (cid a a0 a1)) (cid (clift a) a0 a1) (TU (S l))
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

(** A lift of the code of [nat] reduces to the code one level up, and a
    step of [natrec]; C4's [Reduction.v] has examples of the rules C5
    shares with C4. *)
Example red_clift_cnat : red [] [] (clift (cnat 0)) (cnat 1) (TU 1).
Proof. exact (R_lift_nat _ _ _ (C_nil _)). Qed.

Example red_natrec_zero phi C z s :
  has_ty phi [] (natrec C z s tzero) (ty_subst1 tzero C) ->
  red phi [] (natrec C z s tzero) z (ty_subst1 tzero C).
Proof. exact (R_natrec_zero _ _ C z s). Qed.
