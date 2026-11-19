(** The judgments of C5: C4's well-formed contexts, types and terms and
    judgmental equality of types and of terms, each under a context of
    C1a-Conj's cofibrations and a context of types, with the rules of
    natural numbers, the empty type, unit, binary sums and identity
    types, and of their codes.

    Source: Written here, following C4's [Typing.v]
    (CartesianUniverses), whose rules and departures from Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, these keep, over
    C1a-Conj's entailment, with:
    - the natural numbers of §2.14 (pp. 451–452), with [natrec] and its
      two equations, and the empty type, unit with η and binary sums of
      D5 (MLTTTarget's DeclarativeTyping.v), with [emptyrec] and
      [sumrec] and its two equations. The paper's composition at
      [nat] is by equality reflection, which C5 omits, as C4 omits it
      at [bool]; instead the composition at [nat] equals [zero] where
      the tube and the base do, and [succ] of the composition of their
      predecessors where they are successors, as Cohen, Coquand, Huber
      and Mörtberg's (arXiv 1611.02108v1, §4.5, p. 11), and likewise
      at a sum where the tube and the base are injections of one side.
      The composition is otherwise a formal constructor, as at [bool],
      and the eliminators do not compute on it. Unit's composition
      equals [tstar] by η;
    - the identity types of §2.16 (pp. 453–455): [TId A a0 a1], its
      elements [idpair α p], equal where their cofibrations are equal,
      that is interprovable, the paper's rule for that equality
      (p. 454), and J with its motive over the singleton type. J
      carries the type [A] ([Syntax.v]), and its equation, the paper's
      definition by transport and the contractibility of singletons
      (p. 454), applies to a pair, as the composition's equation
      (p. 455) applies where the tube and the base are pairs;
    - the codes of the new types in each universe, their decodings, and
      their lifts, as D3's and C4's.
    As in C4, an equation of a composition or an eliminator takes the
    typing of its left side, and of its right side where that is not a
    constructor applied to typed parts; an introduction takes the
    well-formedness of the type it names ([T_inl], [T_inr],
    [T_idpair]), J that of its scrutinee's identity type ([T_idJ]),
    which its other premises imply but whose induction hypothesis the
    gluing's fundamental lemma reads the endpoints from, and a rule that extends the context by a type its
    other premises do not show well-formed takes that type's
    well-formedness ([T_sumrec], [T_idJ], [E_natrec], [E_sumrec],
    [E_idJ]), as [T_lam] takes its domain's: renaming and substitution
    under the binder need it. The equations of [sumrec] on an injection
    and of J on a pair take the premises of their eliminator and
    constructor, as [E_fst_beta] does: inverting the left side through
    [T_conv] would need injectivity of the type formers.

    System: CartesianTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Export Entailment.
From Loquat.CartesianTarget Require Export ComU.
Import ListNotations.

(** * Types in the eliminators' premises *)

(** The type of the step of [natrec C z s n], [C[succ(n)/x]] in the
    context extended by [n : nat] and [r : C[n/x]]: [C] with [x] taken
    to [succ] of the predecessor, index 1, and the other variables
    weakened past the two. *)
Definition natrec_step_ty (C : ty) : ty :=
  ty_subst (scons (tsucc (var 1)) (fun n => var (S (S n)))) C.

(** The types of the branches of [sumrec C l r s], [C[inl(x)/u]] and
    [C[inr(x)/u]] in the context extended by [x], index 0. *)
Definition sumrec_inl_ty (C : ty) : ty :=
  ty_subst (scons (tinl (var 0)) (fun n => var (S n))) C.
Definition sumrec_inr_ty (C : ty) : ty :=
  ty_subst (scons (tinr (var 0)) (fun n => var (S n))) C.

(** The paper's singleton type [S(a1)], [Σx:A. Id_A(x, a1)] (§2.16,
    p. 454), the type of the variable of J's motive. *)
Definition singleton (A : ty) (a1 : tm) : ty :=
  TSigma A (TId (ty_ren S A) (var 0) (tm_ren S a1)).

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
| W_U phi Gamma l : wf_ctx phi Gamma -> wf_ty phi Gamma (TU l)
| W_El phi Gamma l a : has_ty phi Gamma a (TU l) -> wf_ty phi Gamma (TEl a)
| W_nat phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma TNat
| W_empty phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma TEmpty
| W_unit phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma TUnit
| W_sum phi Gamma A B :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> wf_ty phi Gamma (TSum A B)
| W_id phi Gamma A a0 a1 :
    wf_ty phi Gamma A -> has_ty phi Gamma a0 A -> has_ty phi Gamma a1 A ->
    wf_ty phi Gamma (TId A a0 a1)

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
    wf_ty phi Gamma A -> wf_ty phi (A :: Gamma) B -> has_ty phi (A :: Gamma) t B ->
    has_ty phi Gamma (lam t) (TPi A B)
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
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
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
    wf_ty phi Gamma (TGlue a T f B) ->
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
| T_cU phi Gamma l j :
    wf_ctx phi Gamma -> j < l -> has_ty phi Gamma (cU l j) (TU l)
| T_cbool phi Gamma l : wf_ctx phi Gamma -> has_ty phi Gamma (cbool l) (TU l)
| T_cs1 phi Gamma l : wf_ctx phi Gamma -> has_ty phi Gamma (cs1 l) (TU l)
| T_cpi phi Gamma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    has_ty phi Gamma (cpi a b) (TU l)
| T_csigma phi Gamma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    has_ty phi Gamma (csigma a b) (TU l)
| T_cpath phi Gamma l a a0 a1 :
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) ->
    has_ty phi Gamma a0 (TEl (tm_dsubst1 d0 a)) ->
    has_ty phi Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
    has_ty phi Gamma (cpath a a0 a1) (TU l)
| T_cglue phi Gamma l c t f b :
    has_ty phi Gamma b (TU l) -> has_ty (c :: phi) Gamma t (TU l) ->
    has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
    has_ty phi Gamma (cglue c t f b) (TU l)
| T_clift phi Gamma l a :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma (clift a) (TU (S l))
| T_zero phi Gamma : wf_ctx phi Gamma -> has_ty phi Gamma tzero TNat
| T_succ phi Gamma u : has_ty phi Gamma u TNat -> has_ty phi Gamma (tsucc u) TNat
| T_natrec phi Gamma C z s n :
    wf_ty phi (TNat :: Gamma) C ->
    has_ty phi Gamma z (ty_subst1 tzero C) ->
    has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C) ->
    has_ty phi Gamma n TNat ->
    has_ty phi Gamma (natrec C z s n) (ty_subst1 n C)
| T_emptyrec phi Gamma C e :
    wf_ty phi (TEmpty :: Gamma) C -> has_ty phi Gamma e TEmpty ->
    has_ty phi Gamma (emptyrec C e) (ty_subst1 e C)
| T_star phi Gamma : wf_ctx phi Gamma -> has_ty phi Gamma tstar TUnit
| T_inl phi Gamma A B t :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> has_ty phi Gamma t A ->
    has_ty phi Gamma (tinl t) (TSum A B)
| T_inr phi Gamma A B t :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> has_ty phi Gamma t B ->
    has_ty phi Gamma (tinr t) (TSum A B)
| T_sumrec phi Gamma A B C l r s :
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma s (TSum A B) ->
    has_ty phi Gamma (sumrec C l r s) (ty_subst1 s C)
| T_idpair phi Gamma A a0 a1 a p :
    wf_ty phi Gamma (TId A a0 a1) ->
    has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
    tm_eq (a :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) ->
    has_ty phi Gamma (idpair a p) (TId A a0 a1)
| T_idJ phi Gamma A a0 a1 C c p :
    has_ty phi Gamma p (TId A a0 a1) ->
    wf_ty phi Gamma A -> wf_ty phi Gamma (singleton A a1) ->
    wf_ty phi (singleton A a1 :: Gamma) C ->
    has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C) ->
    wf_ty phi Gamma (TId A a0 a1) ->
    has_ty phi Gamma (idJ A C c p) (ty_subst1 (pair a0 p) C)
| T_cnat phi Gamma l : wf_ctx phi Gamma -> has_ty phi Gamma (cnat l) (TU l)
| T_cempty phi Gamma l : wf_ctx phi Gamma -> has_ty phi Gamma (cempty l) (TU l)
| T_cunit phi Gamma l : wf_ctx phi Gamma -> has_ty phi Gamma (cunit l) (TU l)
| T_csum phi Gamma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
    has_ty phi Gamma (csum a b) (TU l)
| T_cid phi Gamma l a a0 a1 :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma a0 (TEl a) ->
    has_ty phi Gamma a1 (TEl a) -> has_ty phi Gamma (cid a a0 a1) (TU l)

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
| TE_El phi Gamma l a a' :
    tm_eq phi Gamma a a' (TU l) -> ty_eq phi Gamma (TEl a) (TEl a')
| TE_El_U phi Gamma l j :
    wf_ctx phi Gamma -> j < l -> ty_eq phi Gamma (TEl (cU l j)) (TU j)
| TE_El_bool phi Gamma l :
    wf_ctx phi Gamma -> ty_eq phi Gamma (TEl (cbool l)) TBool
| TE_El_s1 phi Gamma l :
    wf_ctx phi Gamma -> ty_eq phi Gamma (TEl (cs1 l)) TS1
| TE_El_pi phi Gamma l a b :
    has_ty phi Gamma (cpi a b) (TU l) ->
    ty_eq phi Gamma (TEl (cpi a b)) (TPi (TEl a) (TEl b))
| TE_El_sigma phi Gamma l a b :
    has_ty phi Gamma (csigma a b) (TU l) ->
    ty_eq phi Gamma (TEl (csigma a b)) (TSigma (TEl a) (TEl b))
| TE_El_path phi Gamma l a a0 a1 :
    has_ty phi Gamma (cpath a a0 a1) (TU l) ->
    ty_eq phi Gamma (TEl (cpath a a0 a1)) (TPath (TEl a) a0 a1)
| TE_El_glue phi Gamma l c t f b :
    has_ty phi Gamma (cglue c t f b) (TU l) ->
    ty_eq phi Gamma (TEl (cglue c t f b)) (TGlue c (TEl t) f (TEl b))
| TE_El_lift phi Gamma l a :
    has_ty phi Gamma a (TU l) -> ty_eq phi Gamma (TEl (clift a)) (TEl a)
| TE_sum phi Gamma A A' B B' :
    ty_eq phi Gamma A A' -> ty_eq phi Gamma B B' ->
    ty_eq phi Gamma (TSum A B) (TSum A' B')
| TE_id phi Gamma A A' a0 a0' a1 a1' :
    ty_eq phi Gamma A A' -> tm_eq phi Gamma a0 a0' A -> tm_eq phi Gamma a1 a1' A ->
    ty_eq phi Gamma (TId A a0 a1) (TId A' a0' a1')
| TE_El_nat phi Gamma l :
    wf_ctx phi Gamma -> ty_eq phi Gamma (TEl (cnat l)) TNat
| TE_El_empty phi Gamma l :
    wf_ctx phi Gamma -> ty_eq phi Gamma (TEl (cempty l)) TEmpty
| TE_El_unit phi Gamma l :
    wf_ctx phi Gamma -> ty_eq phi Gamma (TEl (cunit l)) TUnit
| TE_El_sum phi Gamma l a b :
    has_ty phi Gamma (csum a b) (TU l) ->
    ty_eq phi Gamma (TEl (csum a b)) (TSum (TEl a) (TEl b))
| TE_El_id phi Gamma l a a0 a1 :
    has_ty phi Gamma (cid a a0 a1) (TU l) ->
    ty_eq phi Gamma (TEl (cid a a0 a1)) (TId (TEl a) a0 a1)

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
| E_cpi phi Gamma l a a' b b' :
    has_ty phi Gamma a (TU l) -> tm_eq phi Gamma a a' (TU l) ->
    tm_eq phi (TEl a :: Gamma) b b' (TU l) ->
    tm_eq phi Gamma (cpi a b) (cpi a' b') (TU l)
| E_csigma phi Gamma l a a' b b' :
    has_ty phi Gamma a (TU l) -> tm_eq phi Gamma a a' (TU l) ->
    tm_eq phi (TEl a :: Gamma) b b' (TU l) ->
    tm_eq phi Gamma (csigma a b) (csigma a' b') (TU l)
| E_cpath phi Gamma l a a' a0 a0' a1 a1' :
    tm_eq (cshift_ctx phi) (dshift_ctx Gamma) a a' (TU l) ->
    tm_eq phi Gamma a0 a0' (TEl (tm_dsubst1 d0 a)) ->
    tm_eq phi Gamma a1 a1' (TEl (tm_dsubst1 d1 a)) ->
    tm_eq phi Gamma (cpath a a0 a1) (cpath a' a0' a1') (TU l)
| E_cglue phi Gamma l c c' t t' f f' b b' :
    has_ty phi Gamma (cglue c t f b) (TU l) ->
    entails (c :: phi) c' -> entails (c' :: phi) c ->
    tm_eq (c :: phi) Gamma t t' (TU l) ->
    tm_eq (c :: phi) Gamma f f' (equiv (TEl t) (TEl b)) ->
    tm_eq phi Gamma b b' (TU l) ->
    tm_eq phi Gamma (cglue c t f b) (cglue c' t' f' b') (TU l)
| E_cglue_face phi Gamma l c t f b :
    has_ty phi Gamma b (TU l) -> has_ty (c :: phi) Gamma t (TU l) ->
    has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) -> entails phi c ->
    tm_eq phi Gamma (cglue c t f b) t (TU l)
| E_clift phi Gamma l a a' :
    tm_eq phi Gamma a a' (TU l) -> tm_eq phi Gamma (clift a) (clift a') (TU (S l))
| E_succ phi Gamma u u' :
    tm_eq phi Gamma u u' TNat -> tm_eq phi Gamma (tsucc u) (tsucc u') TNat
| E_natrec phi Gamma C C' z z' s s' n n' :
    wf_ty phi (TNat :: Gamma) C ->
    ty_eq phi (TNat :: Gamma) C C' ->
    tm_eq phi Gamma z z' (ty_subst1 tzero C) ->
    tm_eq phi (C :: TNat :: Gamma) s s' (natrec_step_ty C) ->
    tm_eq phi Gamma n n' TNat ->
    tm_eq phi Gamma (natrec C z s n) (natrec C' z' s' n') (ty_subst1 n C)
| E_emptyrec phi Gamma C C' e e' :
    ty_eq phi (TEmpty :: Gamma) C C' -> tm_eq phi Gamma e e' TEmpty ->
    tm_eq phi Gamma (emptyrec C e) (emptyrec C' e') (ty_subst1 e C)
| E_inl phi Gamma A B t t' :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> tm_eq phi Gamma t t' A ->
    tm_eq phi Gamma (tinl t) (tinl t') (TSum A B)
| E_inr phi Gamma A B t t' :
    wf_ty phi Gamma A -> wf_ty phi Gamma B -> tm_eq phi Gamma t t' B ->
    tm_eq phi Gamma (tinr t) (tinr t') (TSum A B)
| E_sumrec phi Gamma A B C C' l l' r r' s s' :
    ty_eq phi (TSum A B :: Gamma) C C' ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    tm_eq phi (A :: Gamma) l l' (sumrec_inl_ty C) ->
    tm_eq phi (B :: Gamma) r r' (sumrec_inr_ty C) ->
    tm_eq phi Gamma s s' (TSum A B) ->
    tm_eq phi Gamma (sumrec C l r s) (sumrec C' l' r' s') (ty_subst1 s C)
| E_idpair phi Gamma A a0 a1 a a' p p' :
    has_ty phi Gamma (idpair a p) (TId A a0 a1) -> cof_eq phi a a' ->
    tm_eq phi Gamma p p' (TPath (ty_dshift A) a0 a1) ->
    tm_eq (a :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) ->
    tm_eq phi Gamma (idpair a p) (idpair a' p') (TId A a0 a1)
| E_idJ phi Gamma A A' a0 a1 C C' c c' p p' :
    ty_eq phi Gamma A A' ->
    tm_eq phi Gamma p p' (TId A a0 a1) ->
    wf_ty phi Gamma (singleton A a1) ->
    ty_eq phi (singleton A a1 :: Gamma) C C' ->
    tm_eq phi Gamma c c' (ty_subst1 (pair a1 (trefl a1)) C) ->
    tm_eq phi Gamma (idJ A C c p) (idJ A' C' c' p') (ty_subst1 (pair a0 p) C)
| E_csum phi Gamma l a a' b b' :
    tm_eq phi Gamma a a' (TU l) -> tm_eq phi Gamma b b' (TU l) ->
    tm_eq phi Gamma (csum a b) (csum a' b') (TU l)
| E_cid phi Gamma l a a' a0 a0' a1 a1' :
    tm_eq phi Gamma a a' (TU l) ->
    tm_eq phi Gamma a0 a0' (TEl a) -> tm_eq phi Gamma a1 a1' (TEl a) ->
    tm_eq phi Gamma (cid a a0 a1) (cid a' a0' a1') (TU l)
(* Booleans *)
| E_if_true phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C)
| E_if_false phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C)
(* Natural numbers, unit and sums *)
| E_natrec_zero phi Gamma C z s :
    has_ty phi Gamma (natrec C z s tzero) (ty_subst1 tzero C) ->
    tm_eq phi Gamma (natrec C z s tzero) z (ty_subst1 tzero C)
| E_natrec_succ phi Gamma C z s n :
    has_ty phi Gamma (natrec C z s (tsucc n)) (ty_subst1 (tsucc n) C) ->
    tm_eq phi Gamma (natrec C z s (tsucc n))
      (tm_subst (scons (natrec C z s n) (scons n var)) s) (ty_subst1 (tsucc n) C)
| E_unit_eta phi Gamma t :
    has_ty phi Gamma t TUnit -> tm_eq phi Gamma t tstar TUnit
| E_sumrec_inl phi Gamma A B C l r t :
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma t A ->
    tm_eq phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C)
| E_sumrec_inr phi Gamma A B C l r t :
    wf_ty phi (TSum A B :: Gamma) C ->
    wf_ty phi Gamma A -> wf_ty phi Gamma B ->
    has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    has_ty phi (B :: Gamma) r (sumrec_inr_ty C) ->
    has_ty phi Gamma t B ->
    tm_eq phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C)
(* Identity types *)
| E_idJ_pair phi Gamma A a0 a1 C c a p :
    wf_ty phi Gamma (TId A a0 a1) ->
    has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
    tm_eq (a :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1) ->
    wf_ty phi Gamma A -> wf_ty phi Gamma (singleton A a1) ->
    wf_ty phi (singleton A a1 :: Gamma) C ->
    has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C) ->
    tm_eq phi Gamma (idJ A C c (idpair a p)) (idJ_pair A C c a p)
      (ty_subst1 (pair a0 (idpair a p)) C)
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
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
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
| E_com_zero phi Gamma r r' a t b :
    has_ty phi Gamma (com TNat r r' a t b) TNat ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tzero TNat ->
    tm_eq phi Gamma b tzero TNat ->
    tm_eq phi Gamma (com TNat r r' a t b) tzero TNat
| E_com_succ phi Gamma r r' a t b t' b' :
    has_ty phi Gamma (com TNat r r' a t b) TNat ->
    has_ty phi Gamma (com TNat r r' a t' b') TNat ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tsucc t') TNat ->
    tm_eq phi Gamma b (tsucc b') TNat ->
    tm_eq phi Gamma (com TNat r r' a t b) (tsucc (com TNat r r' a t' b')) TNat
| E_com_inl phi Gamma A B r r' a t b t' b' :
    has_ty phi Gamma (com (TSum A B) r r' a t b) (ty_dsubst1 r' (TSum A B)) ->
    has_ty phi Gamma (com A r r' a t' b') (ty_dsubst1 r' A) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinl t') (TSum A B) ->
    tm_eq phi Gamma b (tinl b') (ty_dsubst1 r (TSum A B)) ->
    tm_eq phi Gamma (com (TSum A B) r r' a t b) (tinl (com A r r' a t' b'))
      (ty_dsubst1 r' (TSum A B))
| E_com_inr phi Gamma A B r r' a t b t' b' :
    has_ty phi Gamma (com (TSum A B) r r' a t b) (ty_dsubst1 r' (TSum A B)) ->
    has_ty phi Gamma (com B r r' a t' b') (ty_dsubst1 r' B) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinr t') (TSum A B) ->
    tm_eq phi Gamma b (tinr b') (ty_dsubst1 r (TSum A B)) ->
    tm_eq phi Gamma (com (TSum A B) r r' a t b) (tinr (com B r r' a t' b'))
      (ty_dsubst1 r' (TSum A B))
| E_com_id phi Gamma A a0 a1 r r' a t b ct t' cb b' :
    has_ty phi Gamma (com (TId A a0 a1) r r' a t b) (ty_dsubst1 r' (TId A a0 a1)) ->
    has_ty phi Gamma (com_id A a0 a1 r r' a ct t' cb b') (ty_dsubst1 r' (TId A a0 a1)) ->
    tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (idpair ct t') (TId A a0 a1) ->
    tm_eq phi Gamma b (idpair cb b') (ty_dsubst1 r (TId A a0 a1)) ->
    tm_eq phi Gamma (com (TId A a0 a1) r r' a t b) (com_id A a0 a1 r r' a ct t' cb b')
      (ty_dsubst1 r' (TId A a0 a1))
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
| E_com_U phi Gamma l r r' a t b :
    has_ty phi Gamma (com (TU l) r r' a t b) (ty_dsubst1 r' (TU l)) ->
    tm_eq phi Gamma (com (TU l) r r' a t b) (com_u r r' a t b)
      (ty_dsubst1 r' (TU l))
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
(* Lifts commute with codes *)
| E_lift_U phi Gamma l j :
    wf_ctx phi Gamma -> j < l ->
    tm_eq phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l))
| E_lift_bool phi Gamma l :
    wf_ctx phi Gamma -> tm_eq phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l))
| E_lift_s1 phi Gamma l :
    wf_ctx phi Gamma -> tm_eq phi Gamma (clift (cs1 l)) (cs1 (S l)) (TU (S l))
| E_lift_pi phi Gamma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    tm_eq phi Gamma (clift (cpi a b)) (cpi (clift a) (clift b)) (TU (S l))
| E_lift_sigma phi Gamma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi (TEl a :: Gamma) b (TU l) ->
    tm_eq phi Gamma (clift (csigma a b)) (csigma (clift a) (clift b)) (TU (S l))
| E_lift_path phi Gamma l a a0 a1 :
    has_ty (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) ->
    has_ty phi Gamma a0 (TEl (tm_dsubst1 d0 a)) ->
    has_ty phi Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
    tm_eq phi Gamma (clift (cpath a a0 a1)) (cpath (clift a) a0 a1) (TU (S l))
| E_lift_glue phi Gamma l c t f b :
    has_ty phi Gamma b (TU l) -> has_ty (c :: phi) Gamma t (TU l) ->
    has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
    tm_eq phi Gamma (clift (cglue c t f b)) (cglue c (clift t) f (clift b)) (TU (S l))
| E_lift_nat phi Gamma l :
    wf_ctx phi Gamma -> tm_eq phi Gamma (clift (cnat l)) (cnat (S l)) (TU (S l))
| E_lift_empty phi Gamma l :
    wf_ctx phi Gamma -> tm_eq phi Gamma (clift (cempty l)) (cempty (S l)) (TU (S l))
| E_lift_unit phi Gamma l :
    wf_ctx phi Gamma -> tm_eq phi Gamma (clift (cunit l)) (cunit (S l)) (TU (S l))
| E_lift_sum phi Gamma l a b :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma b (TU l) ->
    tm_eq phi Gamma (clift (csum a b)) (csum (clift a) (clift b)) (TU (S l))
| E_lift_id phi Gamma l a a0 a1 :
    has_ty phi Gamma a (TU l) -> has_ty phi Gamma a0 (TEl a) ->
    has_ty phi Gamma a1 (TEl a) ->
    tm_eq phi Gamma (clift (cid a a0 a1)) (cid (clift a) a0 a1) (TU (S l))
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
