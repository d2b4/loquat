(** The clause at the circle of C4's gluing relation (Gluing.v), an
    inductive relation [gs1] between C4's terms, judged under no
    cofibration hypotheses, and the readings of the circle (Domain.v):
    a term is glued to the reading out of fuel, to a normal form other
    than a composition that it is related to (NfOf.v), and to a stuck
    composition [RHcom], whose cofibration does not hold, when it
    equals a composition whose tube is glued to the reading's tube at
    the stages where the cofibration holds, and whose base is glued to
    the reading's base at every stage. It is closed under definedness.
    Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingS1.v (CartesianCircle),
    and through it beside C2's clause at [bool] in its Gluing.v
    (CartesianGlue), with the circle's readings after Sterling and
    Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Figs. 10 and 11 (p. 21), whose [fhcom] is the stuck
    composition here. Departures from the clause at [bool]:
    - The clause at the circle is an inductive relation, not a reading
      of the normal form alone, since [s1ind] on a stuck composition
      evaluates [s1ind_com] with the reading's tube and base
      (Evaluation.v), so its case asks them glued to the parts of a
      composition the term equals.
    - The tube is glued only at the stages where the composition's
      cofibration holds, as it is typed only under it ([T_com]), as the
      clause of a Glue type reads its parts.
    - A normal form glued at the circle is not a composition, since
      [s1ind] reads a reading [RNf] other than [base] and [loop] as a
      neutral ([vs1ind]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NfOf, CartesianUniverses.Fuel,
    CartesianUniverses.Presupposition, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export Fuel NfOf.
From Loquat.CartesianUniverses Require Import Presupposition.
Import ListNotations.

(** * The clause *)

(** A normal form of the circle that a reading [RNf] holds: not a
    composition in the circle, which is read [RHcom]. *)
Definition gs1_head (t : tm) : Prop := match t with com TS1 _ _ _ _ _ => False | _ => True end.

(** [gs1 Δ u a]: [u] has type [TS1] in [Δ] and is glued to the
    reading [a]. A tube is glued under the binder of the direction. *)
Inductive gs1 : list ty -> tm -> rd -> Prop :=
| gs1_bot Delta u : has_ty [] Delta u TS1 -> gs1 Delta u RBot
| gs1_nf Delta u t : gs1_head t -> nf_of Delta TS1 u t -> gs1 Delta u (RNf t)
| gs1_hcom Delta u r r' c t w t' b :
    decide [] c = false -> tm_eq [] Delta u (com TS1 r r' c t' b) TS1 ->
    (forall sigma, decide [] (csubst sigma (cshift c)) = true ->
       gs1 (dctx sigma (dshift_ctx Delta)) (tm_dsubst sigma t') (t sigma)) ->
    (forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (w sigma)) ->
    gs1 Delta u (RHcom r r' c t w).

Lemma gs1_typed Delta u a : gs1 Delta u a -> has_ty [] Delta u TS1.
Proof.
  destruct 1 as [Delta u Hu | Delta u t _ Hu | Delta u r r' c t w t' b _ Hu _ _].
  - exact Hu.
  - exact (nf_of_typed _ _ _ _ Hu).
  - exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hu)).
Qed.

(** * Definedness *)

(** A reading less defined than one glued at the circle is glued. *)
Lemma gs1_le Delta u b : gs1 Delta u b -> forall a, rle a b -> gs1 Delta u a.
Proof.
  induction 1 as [Delta u Hu | Delta u t Ht Hu | Delta u r r' c t w t' b' Hc Hu _ IHt _ IHw];
    intros [t0 | | | | | | r0 r0' c0 t1 w0 | |] Hab; cbn in Hab; try easy;
    try (apply gs1_bot; first [exact Hu | exact (nf_of_typed _ _ _ _ Hu)
                              | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hu))]).
  - injection Hab as <-; exact (gs1_nf _ _ _ Ht Hu).
  - destruct Hab as (-> & -> & -> & Ht1 & Hw0).
    apply (gs1_hcom _ _ _ _ _ _ _ t' b' Hc Hu).
    + intros sigma Hs; exact (IHt sigma Hs _ (Ht1 sigma)).
    + intros sigma; exact (IHw sigma _ (Hw0 sigma)).
Qed.

(** * Examples *)

(** [base] is glued to its reading, through itself. *)
Example gs1_base : gs1 [] tbase (RNf tbase).
Proof. apply gs1_nf; [exact I |]; apply nf_base, E_refl; now repeat constructor. Qed.
