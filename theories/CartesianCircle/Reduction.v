(** The reduction of C3: a typed weak-head reduction of terms, with
    examples of its rules for the circle.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §2 (pp. 2–4), whose typed and
    deterministic weak-head reduction [Γ ⊢ u ≻ v : A] for De Morgan
    cubical type theory is adapted to C2's Cartesian [com] and
    booleans; C1c's [Reduction.v] with the paper's rules for Glue
    (p. 3).

    [red φ Γ t t' A] is the paper's [Γ ⊢ t ≻ t' : A], with the
    cofibrations [φ] of the context apart. It has the paper's
    conversion rule; β-reduction and congruence for [if] (the paper's
    [natrec]), for application, for the two projections and for path
    application; reduction of [com] by its type,
    as the paper's [comp]; and the paper's rule for systems, for a
    binary [tsplit]: the left branch when [φ] entails its cofibration,
    otherwise the right one when [φ] entails its own. Departures:
    - [com] in [bool] follows the paper's rules for [comp] in [N] at
      zero: [com] reduces to [true] when its base is [true] and its
      tube equals [true], to [false] likewise, and otherwise reduces in
      its base.
    - [com] in a path type reduces to [com_path], the right side of
      C1b's equation (Angiuli et al., MSCS 2021, §2.10, p. 447), the
      Cartesian form of the paper's rule for [comp] in [Path]; in a Π
      or Σ type, to [com_pi] or [com_sigma], the right sides of the
      equations of §2.9 (p. 446) and §2.8 (p. 445), the Cartesian forms
      of the paper's rules for [comp] in Π and Σ types (p. 4).
    - Congruence for [if] gives the type at the term before the step,
      [C[u/x]], where the paper's [natrec] rule gives [C[u'/x]], and
      congruence for the second projection [B[t.1/x]] where the paper
      gives [B[t'.1/x]]; the two are judgmentally equal, and these are
      what C1c's congruence rules give.
    - Head rules of [if], paths, [com] in Π, Σ and path types and
      systems take the typing of the redex as premise, where the paper
      lists the typing of its parts; for [com] in [bool], whose redex
      typing does not give the part [true] at [Γ], the rules take the
      premises of [T_com]. The β-rules of Π and Σ take the paper's
      premises and that [A] is a type, as C1c's equations do; that of
      the second projection also takes the typing of its redex at
      [B[u/x]], which C1c's rules give at [B[(u, v).1/x]], equal to it
      only by the functionality of substitution, not proved here.
    - [com] in a Glue type reduces to [com_glue], the right side of
      the equation of Angiuli et al. (MSCS 2021, §2.11, pp. 448–449),
      in place of the paper's rule for [comp] in Glue types (p. 4).
    - The paper has no circle. [s1ind] reduces on [base], on [loop r]
      and on a composition in the circle by Sterling and Angiuli's
      equations, which [Typing.v] states; its head rules take the
      typing of the redex as premise, and its congruence in its
      argument takes the premises of [T_s1ind]. [base], [loop r] and a
      composition in the circle, their [fhcom], do not reduce: a step
      from [loop 0] to [base] would give [s1ind] on [loop 0] two steps,
      so [loop] at an endpoint equals [base] only judgmentally.
    - Path types are dependent over their dimension, as C3's typing
      has them, so the rules for path β and for congruence of path
      application give the line's type at [r], [A[r/i]], where the
      paper's [Path A u v], whose [A] does not depend on the
      dimension, gives [A] (p. 3).
    - C3 has no reduction of types: where the paper reduces
      [Glue [φ ↦ (T, w)] A] to [T] when [φ = 1] (p. 3), the step of
      [glue] on its cofibration is taken at the Glue type, which
      equals [T] there.
    - [unglue] reduces off its cofibration only when [φ] does not
      entail it, as the paper's rules ask [φ ≠ 1]; its β-rule takes
      the premises of [T_glue] at the equivalence of [unglue], as
      [E_unglue_beta] does (Typing.v).

    System: CartesianCircle. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export Examples.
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

(** The eliminator into [bool] of [Examples.v] reduces on [base] and
    on [loop]; C2's [Reduction.v] has examples of the rules C3 shares
    with C2. *)
Example red_s1_true_base : red [] [] (s1_true tbase) ttrue TBool.
Proof. exact (R_s1ind_base _ _ TBool _ _ (s1_true_typed _ _ (T_base _ _ (C_nil _)))). Qed.

Example red_s1_true_loop :
  red [] [] (s1_true (tloop (dvar 0))) ttrue TBool.
Proof.
  exact (R_s1ind_loop _ _ TBool _ _ _ (s1_true_typed _ _ (T_loop _ _ _ (C_nil _)))).
Qed.
