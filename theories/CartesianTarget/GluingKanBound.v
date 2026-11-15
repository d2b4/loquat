(** C5's gluing family (GluingKan.v) along the model: a term related at one
    closure is related at another ([gl_one_along], [gl_one_model],
    [gty_one_model]), split from C4's GluingKanEl.v. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingKanBound.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingKan.
From Loquat.CartesianTarget Require Import GluingTeq.
Import ListNotations.

(** * Along the model *)

(** A term related at one derivation is related at another, along the model. *)
Lemma gl_one_along l m A rho delta P E Gamma T u c c' : cereg rho -> cper A rho delta c c' ->
  glu l A rho delta P E -> gl_one m A rho delta Gamma T u c -> E Gamma T u c'.
Proof.
  intros Gr Pc D (P' & E' & D' & He); pose proof Pc as (k & R & Dt & _).
  exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr (ex_intro _ R Dt) Pc D' D He).
Qed.

(** A term at one closure, related in the model to a computation of another. *)
Lemma gl_one_model l A rho delta A2 rho2 delta2 Gamma T u c c2 : cereg rho -> cereg rho2 ->
  cteq l A rho delta A2 rho2 delta2 -> cper A2 rho2 delta2 c c2 ->
  gl_one l A rho delta Gamma T u c -> gl_one l A2 rho2 delta2 Gamma T u c2.
Proof.
  intros Gr Gr2 Ct Pc (P & E & D & He).
  pose proof Ct as (R & Dt).
  destruct (glu_of_teq_r _ _ _ _ _ _ _ _ Dt Gr Gr2) as (P2 & E2 & F).
  exists P2, E2; split; [exact F |].
  exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr2 Ct Pc D F He).
Qed.

Lemma gty_one_model l A rho delta A2 rho2 delta2 Gamma T : cereg rho -> cereg rho2 ->
  cteq l A rho delta A2 rho2 delta2 ->
  gty_one l A rho delta Gamma T -> gty_one l A2 rho2 delta2 Gamma T.
Proof.
  intros Gr Gr2 Ct (P & E & D & Hp).
  pose proof Ct as (R & Dt).
  destruct (glu_of_teq_r _ _ _ _ _ _ _ _ Dt Gr Gr2) as (P2 & E2 & F).
  exists P2, E2; split; [exact F |].
  exact (proj1 (proj1 (glu_agree _ _ _ _ _ _ _ _ _ _ _ _ Dt Gr Gr2 D F) _ _) Hp).
Qed.

(** * Examples *)

(** A term is related at any derivation of its closure to itself in the model. *)
Example gl_one_self l A rho delta P E Gamma T u c : cereg rho -> cper A rho delta c c ->
  glu l A rho delta P E -> E Gamma T u c -> E Gamma T u c.
Proof.
  intros G Pc D He; refine (gl_one_along l l _ _ _ _ _ _ _ _ _ _ G Pc D _); exists P, E; exact (Logic.conj D He).
Qed.

