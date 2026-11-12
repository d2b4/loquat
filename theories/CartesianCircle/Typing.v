(** The judgments of C3: well-formed contexts, types and terms, and the
    judgmental equality of types and of terms, each under a context of
    cofibrations and a context of types.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version: §2.4 (abort and systems, p. 440), §2.5
    (judgmental equality, pp. 440–441), §2.6 (variables, p. 441), §2.7
    (the Kan operation and filling, p. 442), §2.8 (Σ types and their Kan
    operation, p. 445), §2.9 (Π types and their Kan operation, p. 446),
    §2.10 (path types and their Kan operation, pp. 446–447), §2.11
    (Glue types and their Kan operation, pp. 447–449) and §2.13
    (booleans, p. 451); C2's [Typing.v] (CartesianGlue), itself C1c's
    with the rules of Glue types added, with the rules of the circle of
    Sterling and Angiuli, Normalization for Cubical Type Theory, LICS
    2021, arXiv 2101.11479v2, Fig. 2 (p. 4), and the equation of
    [ind_S1] on [hcom_S1] that their Fig. 11 (p. 21) implements on the
    model's [fhcom], to which Fig. 10 takes [hcom_S1], added; Fig. 2's
    caption leaves the syntactic equation to their reference [9].

    The paper's [Ψ; φ; Γ ⊢ J] is [J φ Γ ...]: [Ψ] is implicit, as in
    C1a, and a binder of a dimension shifts [φ] and [Γ] by one
    dimension. Entailment [φ ⊢Ψ α] is C1a's [entails]. Departures, the
    first five as in C1c:
    - Booleans take the second option of the paper's §2.13, after Cohen,
      Coquand, Huber and Mörtberg: [com] in [bool] computes only when
      the tube and the base are both [true] or both [false], so that
      judgmental equality can be decidable, and the paper's equality
      reflection for booleans is left out.
    - Types have no systems and no [abort]; in their place,
      [TE_absurd] equates any two types under [0 = 1], and [TE_split]
      equates two types that are equal under each side of a
      disjunction, which the paper derives through systems of types.
    - Congruence for the cofibration of [com], of a system and of the
      Glue forms asks the two cofibrations to entail each other, which
      the paper's equality of cofibrations implies.
    - The paper leaves congruence rules implicit and writes equations
      without their typing premises; here each is a rule, with the
      typing of its left side, or of the parts of its left side, as
      premise.
    - A rule with a premise in the context [Γ, x:A] also asks that [A]
      be a type in [Γ], and the pairing rule that the family [B] of
      [Σx:A.B] be a type, as LogRel-Coq's rules do; the paper
      presupposes both, of the contexts and types of its judgments.
    - The introduction rule of Glue also asks that the Glue type be a
      type, which the paper presupposes, so that the equivalence [f] is
      typed; and [unglue] is typed only with the cofibration and the
      equivalence of its argument's type (Syntax.v), and asks that
      equivalence to be typed, which the paper presupposes, so that
      the equivalence that [unglue] carries is typed where the
      stability of typing under equal dimensions needs it.
    - The β rule of [unglue] and the congruence of [glue] ask the
      premises of the introduction rule of Glue at the equivalence of
      the type they are taken at, where the paper presupposes the
      typing of [glue]. The typing of [glue a t u] alone does not
      suffice: where [a] holds, a conversion through [TE_glue_face]
      gives it the Glue type of any equivalence [f], and the β rule
      would then equate [u] with [f t] for every such [f].
    - Sterling and Angiuli's boundary of [l] in [ind_S1], [∂i ↪ b], is
      asked at [l]'s two endpoints, at the type [C(base)].
    - Coercion here is [com] with the empty tube (Syntax.v), so a
      composition in [S1], with any tube, is Sterling and Angiuli's
      [hcom_S1], which their normalization reads as the formal [fhcom]
      (Fig. 10, p. 21), and [ind_S1] computes on it by their equation;
      their [coe] along [S1], which their syntax has apart and which
      returns its argument (Fig. 10), has no counterpart, since with
      [com] primitive it would make an [hcom_S1] with an empty tube
      equal to its base.
    The paper's equation of [com] in Glue types (pp. 448–449) has its
    right side, [com_glue], in [ComGlue.v].

    System: CartesianCircle. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Entailment.
From Loquat.CartesianCircle Require Export Syntax Equivalences ComGlue.
Import ListNotations.

(** * The Kan operations of Π and Σ types *)

(** The right side of the paper's equation for [com] in a Σ type
    (p. 445): [(com^{z:r→r'}_A (α ↦ z.fst t)(fst b),
    com^{y:r→r'}_{B⟨y/z⟩[F/x]} (α ↦ z.snd t)(snd b))], where [F] is
    [fill^{z:r→y}_A (α ↦ z.fst t)(fst b)]. The second line's variable
    [y] takes the index 0 of [z]. *)
Definition com_sigma (A B : ty) (r r' : dim) (a : cof) (t b : tm) : tm :=
  pair (com A r r' a (fst t) (fst b))
    (com (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b)).

(** The right side of the paper's equation for [com] in a Π type
    (p. 446): [λa.com^{y:r→r'}_{B⟨y/z⟩[F/x]}
    (α ↦ y.t⟨y/z⟩ F)(b (coe^{z:r'→r}_A(a)))], where [F] is
    [fill^{z:r'→y}_A (a)], the filler of the coercion of [a] from [r']
    to [y]. Under [λa] the terms are weakened past [a], index 0. *)
Definition com_pi (A B : ty) (r r' : dim) (a : cof) (t b : tm) : tm :=
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  lam (com (ty_subst (scons F (fun n => var (S n))) B) r r' a
         (app (tm_ren S t) F)
         (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0)))).

(** * The Kan operation of path types *)

(** The right side of the paper's equation for [com] in a path type
    (p. 447):
    [Λx.com^{z:r→r'}_A [α ↦ z.t x, (x = 0) ↦ _.a0, (x = 1) ↦ _.a1] (b x)].
    The endpoints' faces bind [z] here, since [a0] and [a1] lie in the
    type line under [z] and may depend on it. Under [Λx] the dimensions
    are [x] then those of the left side; under the inner [z] they are
    [z], [x], then those of the left side. *)
Definition com_path (A : ty) (a0 a1 : tm) (r r' : dim) (a : cof)
  (t b : tm) : tm :=
  plam (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r')
          (cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)))
          (tsplit (cshift (cshift a)) (papp (tm_dsubst dins1 t) (dvar 1))
             (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1))
             (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0)
                (ceq (dvar 1) d1) (tm_dsubst dins1 a1)))
          (papp (tm_dshift b) (dvar 0))).

(** * The eliminator of the circle on a composition *)

(** The right side of the equation for [ind_S1] on [hcom_S1] that
    Sterling and Angiuli's Fig. 11 (p. 21) implements on [fhcom], with
    their one family on [i = r ∨ φ] given here as a tube on [α] and a
    base:
    [com^{z:r→r'}_{C(fill^{z}(α ↦ t)(u))} (α ↦ z.ind_S1(C, b, l, t)) (ind_S1(C, b, l, u))],
    where [fill^{z}], their [hcom^{r→z}_{S1}], is the filling of the
    composition in [S1]. Under
    the binder [z], index 0, the motive, [b] and [l] are weakened past
    it. *)
Definition s1ind_com (C : ty) (b l : tm) (r r' : dim) (a : cof) (t u : tm) : tm :=
  com (ty_subst1 (fill TS1 r a t u) (ty_dshift C)) r r' a
    (s1ind (ty_dshift C) (tm_dshift b) (tm_dsubst (dup dshift) l) t)
    (s1ind C b l u).

(** * The judgments *)

Inductive wf_ctx : list cof -> list ty -> Prop :=
| C_nil phi : wf_ctx phi []
| C_cons phi Gamma A :
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma)

with wf_ty : list cof -> list ty -> ty -> Prop :=
| W_bool phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma TBool
| W_pi phi Gamma A B :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    wf_ty phi Gamma (TPi A B)
| W_sigma phi Gamma A B :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    wf_ty phi Gamma (TSigma A B)
| W_path phi Gamma A a0 a1 :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) ->
    has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty phi Gamma (TPath A a0 a1)
| W_glue phi Gamma a T f B :
    wf_ty phi Gamma B -> wf_ty (a :: phi) Gamma T ->
    has_ty (a :: phi) Gamma f (equiv T B) ->
    wf_ty phi Gamma (TGlue a T f B)
| W_s1 phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma TS1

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
| T_lam phi Gamma A B t :
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma (lam t) (TPi A B)
| T_app phi Gamma A B t u :
    has_ty phi Gamma t (TPi A B) -> has_ty phi Gamma u A ->
    has_ty phi Gamma (app t u) (ty_subst1 u B)
| T_pair phi Gamma A B u v :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
    has_ty phi Gamma (pair u v) (TSigma A B)
| T_fst phi Gamma A B t :
    has_ty phi Gamma t (TSigma A B) -> has_ty phi Gamma (fst t) A
| T_snd phi Gamma A B t :
    has_ty phi Gamma t (TSigma A B) ->
    has_ty phi Gamma (snd t) (ty_subst1 (fst t) B)
| T_plam phi Gamma A t a0 a1 :
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
    tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
    tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
    has_ty phi Gamma (plam t) (TPath A a0 a1)
| T_papp phi Gamma A a0 a1 t r :
    has_ty phi Gamma t (TPath A a0 a1) ->
    has_ty phi Gamma (papp t r) (ty_dsubst1 r A)
| T_com phi Gamma A r r' a t b :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    has_ty phi Gamma b (ty_dsubst1 r A) ->
    tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A)
| T_glue phi Gamma a T f B t u :
    wf_ty phi Gamma (TGlue a T f B) ->
    has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
    has_ty phi Gamma (glue a t u) (TGlue a T f B)
| T_unglue phi Gamma a T f B g :
    has_ty (a :: phi) Gamma f (equiv T B) ->
    has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma (unglue a f g) B
| T_base phi Gamma : wf_ctx phi Gamma -> has_ty phi Gamma tbase TS1
| T_loop phi Gamma r : wf_ctx phi Gamma -> has_ty phi Gamma (tloop r) TS1
| T_s1ind phi Gamma C b l x :
    wf_ty phi (TS1 :: Gamma) C ->
    has_ty phi Gamma b (ty_subst1 tbase C) ->
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
    tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
    tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
    has_ty phi Gamma x TS1 ->
    has_ty phi Gamma (s1ind C b l x) (ty_subst1 x C)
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
| TE_pi phi Gamma A A' B B' :
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TPi A B) (TPi A' B')
| TE_sigma phi Gamma A A' B B' :
    wf_ty phi Gamma A -> ty_eq phi Gamma A A' -> ty_eq phi (A :: Gamma) B B' ->
    ty_eq phi Gamma (TSigma A B) (TSigma A' B')
| TE_path phi Gamma A A' a0 a0' a1 a1' :
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) ->
    tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
    ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1')
| TE_glue phi Gamma a a' T T' f f' B B' :
    wf_ty phi Gamma (TGlue a T f B) ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    ty_eq (a :: phi) Gamma T T' -> tm_eq (a :: phi) Gamma f f' (equiv T B) ->
    ty_eq phi Gamma B B' ->
    ty_eq phi Gamma (TGlue a T f B) (TGlue a' T' f' B')
| TE_glue_face phi Gamma a T f B :
    wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
    ty_eq phi Gamma (TGlue a T f B) T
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
| E_lam phi Gamma A B t t' :
    wf_ty phi Gamma A -> tm_eq phi (A :: Gamma) t t' B ->
    tm_eq phi Gamma (lam t) (lam t') (TPi A B)
| E_app phi Gamma A B t t' u u' :
    tm_eq phi Gamma t t' (TPi A B) -> tm_eq phi Gamma u u' A ->
    tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B)
| E_pair phi Gamma A B u u' v v' :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    tm_eq phi Gamma u u' A -> tm_eq phi Gamma v v' (ty_subst1 u B) ->
    tm_eq phi Gamma (pair u v) (pair u' v') (TSigma A B)
| E_fst phi Gamma A B t t' :
    tm_eq phi Gamma t t' (TSigma A B) ->
    tm_eq phi Gamma (fst t) (fst t') A
| E_snd phi Gamma A B t t' :
    tm_eq phi Gamma t t' (TSigma A B) ->
    tm_eq phi Gamma (snd t) (snd t') (ty_subst1 (fst t) B)
| E_plam phi Gamma A t t' a0 a1 :
    has_ty phi Gamma (plam t) (TPath A a0 a1) ->
    tm_eq (cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
    tm_eq phi Gamma (plam t) (plam t') (TPath A a0 a1)
| E_papp phi Gamma A a0 a1 t t' r r' :
    tm_eq phi Gamma t t' (TPath A a0 a1) -> entails phi (ceq r r') ->
    tm_eq phi Gamma (papp t r) (papp t' r') (ty_dsubst1 r A)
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
| E_glue phi Gamma a a' T f B t t' u u' :
    wf_ty phi Gamma (TGlue a T f B) ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (a :: phi) Gamma t t' T -> tm_eq phi Gamma u u' B ->
    tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
    tm_eq phi Gamma (glue a t u) (glue a' t' u') (TGlue a T f B)
| E_unglue phi Gamma a a' T f f' B g g' :
    has_ty phi Gamma g (TGlue a T f B) ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    tm_eq (a :: phi) Gamma f f' (equiv T B) -> tm_eq phi Gamma g g' (TGlue a T f B) ->
    tm_eq phi Gamma (unglue a f g) (unglue a' f' g') B
(* Booleans *)
| E_if_true phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C)
| E_if_false phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C)
(* Π and Σ *)
| E_app_beta phi Gamma A B t u :
    wf_ty phi Gamma A -> has_ty phi (A :: Gamma) t B -> has_ty phi Gamma u A ->
    tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B)
| E_lam_eta phi Gamma A B t :
    has_ty phi Gamma t (TPi A B) ->
    tm_eq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B)
| E_fst_beta phi Gamma A B u v :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
    tm_eq phi Gamma (fst (pair u v)) u A
| E_snd_beta phi Gamma A B u v :
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B ->
    has_ty phi Gamma u A -> has_ty phi Gamma v (ty_subst1 u B) ->
    tm_eq phi Gamma (snd (pair u v)) v (ty_subst1 u B)
| E_pair_eta phi Gamma A B t :
    has_ty phi Gamma t (TSigma A B) ->
    tm_eq phi Gamma t (pair (fst t) (snd t)) (TSigma A B)
(* Paths *)
| E_path_beta phi Gamma A a0 a1 t r :
    has_ty phi Gamma (plam t) (TPath A a0 a1) ->
    tm_eq phi Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A)
| E_path_eta phi Gamma A a0 a1 t :
    has_ty phi Gamma t (TPath A a0 a1) ->
    tm_eq phi Gamma t (plam (papp (tm_dshift t) (dvar 0))) (TPath A a0 a1)
| E_papp0 phi Gamma A a0 a1 t :
    has_ty phi Gamma t (TPath A a0 a1) ->
    tm_eq phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A)
| E_papp1 phi Gamma A a0 a1 t :
    has_ty phi Gamma t (TPath A a0 a1) ->
    tm_eq phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A)
(* Glue *)
| E_glue_face phi Gamma a T f B t u :
    has_ty phi Gamma (glue a t u) (TGlue a T f B) -> entails phi a ->
    tm_eq phi Gamma (glue a t u) t (TGlue a T f B)
| E_unglue_face phi Gamma a T f B g :
    has_ty phi Gamma g (TGlue a T f B) -> entails phi a ->
    tm_eq phi Gamma (unglue a f g) (app (equiv_fun f) g) B
| E_unglue_beta phi Gamma a T f B t u :
    wf_ty phi Gamma (TGlue a T f B) ->
    has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
    tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
    tm_eq phi Gamma (unglue a f (glue a t u)) u B
| E_glue_eta phi Gamma a T f B g :
    has_ty phi Gamma g (TGlue a T f B) ->
    tm_eq phi Gamma g (glue a g (unglue a f g)) (TGlue a T f B)
(* The Kan operation: its boundaries, then its equation in each type *)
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
| E_com_sigma phi Gamma A B r r' a t b :
    has_ty phi Gamma (com (TSigma A B) r r' a t b)
      (ty_dsubst1 r' (TSigma A B)) ->
    tm_eq phi Gamma (com (TSigma A B) r r' a t b)
      (com_sigma A B r r' a t b) (ty_dsubst1 r' (TSigma A B))
| E_com_path phi Gamma A a0 a1 r r' a t b :
    has_ty phi Gamma (com (TPath A a0 a1) r r' a t b)
      (ty_dsubst1 r' (TPath A a0 a1)) ->
    tm_eq phi Gamma (com (TPath A a0 a1) r r' a t b)
      (com_path A a0 a1 r r' a t b) (ty_dsubst1 r' (TPath A a0 a1))
| E_com_glue phi Gamma a T f B r r' c t b :
    has_ty phi Gamma (com (TGlue a T f B) r r' c t b)
      (ty_dsubst1 r' (TGlue a T f B)) ->
    tm_eq phi Gamma (com (TGlue a T f B) r r' c t b)
      (com_glue a T f B r r' c t b) (ty_dsubst1 r' (TGlue a T f B))
(* The circle *)
| E_loop phi Gamma r r' :
    wf_ctx phi Gamma -> entails phi (ceq r r') ->
    tm_eq phi Gamma (tloop r) (tloop r') TS1
| E_s1ind phi Gamma C C' b b' l l' x x' :
    has_ty phi Gamma (s1ind C b l x) (ty_subst1 x C) ->
    ty_eq phi (TS1 :: Gamma) C C' ->
    tm_eq phi Gamma b b' (ty_subst1 tbase C) ->
    tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
    tm_eq phi Gamma x x' TS1 ->
    tm_eq phi Gamma (s1ind C b l x) (s1ind C' b' l' x') (ty_subst1 x C)
| E_loop_end phi Gamma r :
    wf_ctx phi Gamma -> entails phi (cor (ceq r d0) (ceq r d1)) ->
    tm_eq phi Gamma (tloop r) tbase TS1
| E_s1ind_base phi Gamma C b l :
    has_ty phi Gamma (s1ind C b l tbase) (ty_subst1 tbase C) ->
    tm_eq phi Gamma (s1ind C b l tbase) b (ty_subst1 tbase C)
| E_s1ind_loop phi Gamma C b l r :
    has_ty phi Gamma (s1ind C b l (tloop r)) (ty_subst1 (tloop r) C) ->
    tm_eq phi Gamma (s1ind C b l (tloop r)) (tm_dsubst1 r l) (ty_subst1 (tloop r) C)
| E_s1ind_com phi Gamma C b l r r' a t u :
    has_ty phi Gamma (s1ind C b l (com TS1 r r' a t u)) (ty_subst1 (com TS1 r r' a t u) C) ->
    tm_eq phi Gamma (s1ind C b l (com TS1 r r' a t u)) (s1ind_com C b l r r' a t u)
      (ty_subst1 (com TS1 r r' a t u) C)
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
