(** The judgments of C1b: well-formed contexts, types and terms, and the
    judgmental equality of types and of terms, each under a context of
    cofibrations and a context of types.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version: §2.4 (abort and systems, p. 440), §2.5
    (judgmental equality, pp. 440–441), §2.6 (variables, p. 441), §2.7
    (the Kan operation, p. 442), §2.10 (path types and their Kan
    operation, pp. 446–447) and §2.13 (booleans, p. 451).

    The paper's [Ψ; φ; Γ ⊢ J] is [J φ Γ ...]: [Ψ] is implicit, as in
    C1a, and a binder of a dimension shifts [φ] and [Γ] by one
    dimension. Entailment [φ ⊢Ψ α] is C1a's [entails]. Departures:
    - Booleans take the second option of the paper's §2.13, after Cohen,
      Coquand, Huber and Mörtberg: [com] in [bool] computes only when
      the tube and the base are both [true] or both [false], so that
      judgmental equality can be decidable, and the paper's equality
      reflection for booleans is left out.
    - Types have no systems and no [abort]; in their place,
      [TE_absurd] equates any two types under [0 = 1], and [TE_split]
      equates two types that are equal under each side of a
      disjunction, which the paper derives through systems of types.
    - Congruence for the cofibration of [com] and of a system asks the
      two cofibrations to entail each other, which the paper's
      equality of cofibrations implies.
    - The paper leaves congruence rules implicit and writes equations
      without their typing premises; here each is a rule, with the
      typing of its left side as premise.

    System: CartesianPaths. Layer: specification.
    Dependencies: CartesianPaths.Syntax, CartesianInterval.Entailment,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Export Entailment.
From Loquat.CartesianPaths Require Export Syntax.
Import ListNotations.

(** * Contexts *)

(** [in_ctx Γ n A]: variable [n] has type [A] in [Γ], weakened past the
    entries after it. *)
Inductive in_ctx : list ty -> nat -> ty -> Prop :=
| in_here Gamma A : in_ctx (A :: Gamma) 0 (ty_ren S A)
| in_there Gamma A B n :
    in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A).

(** Weaken the cofibrations and the types of a context by one
    dimension variable, to go under a binder of a dimension. *)
Definition cshift_ctx (phi : list cof) : list cof := map cshift phi.
Definition dshift_ctx (Gamma : list ty) : list ty := map ty_dshift Gamma.

(** * The Kan operation of path types *)

(** Insert a dimension variable at index 1. *)
Definition dins1 (n : nat) : dim :=
  match n with
  | 0 => dvar 0
  | S k => dvar (S (S k))
  end.

(** Exchange indices 0 and 1. *)
Definition dswap (n : nat) : dim :=
  match n with
  | 0 => dvar 1
  | 1 => dvar 0
  | n => dvar n
  end.

(** The right side of the paper's equation for [com] in a path type
    (p. 447):
    [Λx.com^{z:r→r'}_A [α ↦ z.t x, (x = 0) ↦ z.a0, (x = 1) ↦ z.a1] (b x)].
    Under [Λx] the dimensions are [x] then those of the left side; under
    the inner [z] they are [z], [x], then those of the left side. *)
Definition com_path (A : ty) (a0 a1 : tm) (r r' : dim) (a : cof)
  (t b : tm) : tm :=
  plam (com (ty_dsubst dswap A) (dshift_dim r) (dshift_dim r')
          (cor (cshift a) (cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)))
          (tsplit (cshift (cshift a)) (papp (tm_dsubst dins1 t) (dvar 1))
             (cor (ceq (dvar 1) d0) (ceq (dvar 1) d1))
             (tsplit (ceq (dvar 1) d0) (tm_dsubst dins1 a0)
                (ceq (dvar 1) d1) (tm_dsubst dins1 a1)))
          (papp (tm_dshift b) (dvar 0))).

(** * The judgments *)

Inductive wf_ctx : list cof -> list ty -> Prop :=
| C_nil phi : wf_ctx phi []
| C_cons phi Gamma A :
    wf_ctx phi Gamma -> wf_ty phi Gamma A -> wf_ctx phi (A :: Gamma)

with wf_ty : list cof -> list ty -> ty -> Prop :=
| W_bool phi Gamma : wf_ctx phi Gamma -> wf_ty phi Gamma TBool
| W_path phi Gamma A a0 a1 :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    has_ty phi Gamma a0 (ty_dsubst1 d0 A) ->
    has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
    wf_ty phi Gamma (TPath A a0 a1)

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
| TE_path phi Gamma A A' a0 a0' a1 a1' :
    ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) ->
    tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
    ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1')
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
(* Booleans *)
| E_if_true phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C)
| E_if_false phi Gamma C v1 v2 :
    has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C)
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
| E_com_path phi Gamma A a0 a1 r r' a t b :
    has_ty phi Gamma (com (TPath A a0 a1) r r' a t b)
      (ty_dsubst1 r' (TPath A a0 a1)) ->
    tm_eq phi Gamma (com (TPath A a0 a1) r r' a t b)
      (com_path A a0 a1 r r' a t b) (ty_dsubst1 r' (TPath A a0 a1))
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
