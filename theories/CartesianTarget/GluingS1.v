(** The clause at the circle of C5's gluing relation, an inductive
    relation [gs1] between C5's terms, judged under no cofibration
    hypotheses, and the computations of the circle (Computations.v), after
    the completeness model's [s1per] (NbePerS1.v): a term is glued to a
    computation that reads, from some fuel on at the identity stage, a
    normal form other than a composition that it is related to (NfOf.v), or
    a stuck composition, whose cofibration does not hold, when it equals a
    composition whose tube is glued to the computation's tube at the stages
    where the cofibration holds, and whose base is glued to the
    computation's base at every stage. It holds along [s1per]:
    GluingS1Per.v. Part (n5d1) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingS1.v (CartesianUniverses),
    unchanged but for its system; C4's follows C3's, with the circle's
    readings after Sterling and Angiuli, Normalization for Cubical Type
    Theory, LICS 2021, arXiv 2101.11479v2, Figs. 10 and 11 (p. 21), whose
    [fhcom] is the stuck composition here.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Fuel NfOf NbePerS1 NbeExtReadings.
From Loquat.CartesianTarget Require Import Presupposition.
Import ListNotations.

(** * The clause *)

(** A normal form of the circle that a reading [RNf] holds: not a
    composition in the circle, which is read [RHcom]. *)
Definition gs1_head (t : tm) : Prop := match t with com TS1 _ _ _ _ _ => False | _ => True end.

(** [gs1 Δ u c]: [u] has type [TS1] in [Δ] and is glued to [c]. A tube is
    glued under the binder of the direction. The composition's cofibration
    [a0] is one the reading's [a] is equivalent to. *)
Inductive gs1 : list ty -> tm -> comp -> Prop :=
| gs1_nf Delta u c t : crnf c t -> gs1_head t -> nf_of Delta TS1 u t -> gs1 Delta u c
| gs1_hcom Delta u c r r' a a0 t' b :
    chcom c r r' a -> decide [] a = false -> entails [a] a0 -> entails [a0] a ->
    tm_eq [] Delta u (com TS1 r r' a0 t' b) TS1 ->
    (forall sigma, decide [] (csubst sigma (cshift a)) = true ->
       gs1 (dctx sigma (dshift_ctx Delta)) (tm_dsubst sigma t') (comp_shift sigma (chtube c))) ->
    (forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase c))) ->
    gs1 Delta u c.

Lemma gs1_typed Delta u c : gs1 Delta u c -> has_ty [] Delta u TS1.
Proof.
  destruct 1 as [Delta u c t _ _ Hu | Delta u c r r' a a0 t' b _ _ _ _ Hu _ _].
  - exact (nf_of_typed _ _ _ _ Hu).
  - exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hu)).
Qed.

(** * Equal computations *)

Lemma gs1_ext Delta u c : gs1 Delta u c -> forall c', comp_eq c c' -> gs1 Delta u c'.
Proof.
  induction 1 as [Delta u c t Hc Ht Hu | Delta u c r r' a a0 t' b Hc Ha E1 E2 Hu _ IHt _ IHw];
    intros c' Ec.
  - exact (gs1_nf _ _ _ _ (crnf_ext _ _ _ Ec Hc) Ht Hu).
  - apply (gs1_hcom _ _ _ _ _ _ _ _ _ (chcom_ext _ _ _ _ _ Ec Hc) Ha E1 E2 Hu).
    + intros sigma Hs; exact (IHt sigma Hs _ (comp_eq_shift _ _ _ (chtube_ext _ _ Ec))).
    + intros sigma; exact (IHw sigma _ (comp_eq_shift _ _ _ (chbase_ext _ _ Ec))).
Qed.

(** * Examples *)

(** [base] is glued to a computation that reads it, through itself. *)
Example gs1_base : gs1 [] tbase (fun _ _ => RNf tbase).
Proof.
  apply (gs1_nf _ _ _ tbase); [exists 0; reflexivity | exact I |].
  apply nf_base, E_refl; now repeat constructor.
Qed.
