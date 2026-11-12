(** Laws toward the lift of a decoding in C5's completeness model
    (NbePerLift.v): a derivation moves to cofinal environments at
    pointwise equal stages; the lift of a type of C5's new formers is
    the type of the lifted parts, and commutes with the shift of
    dimensions; and reflection at the lift of a family's left side is
    related to whatever reflection at the family is related to. A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbePerLift.v
    (CartesianUniverses), whose header gives the sources, and its case
    of [Σ] for the reflection law.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Equivalences LiftFuel.
From Loquat.CartesianTarget Require Export NbeLiftReadings NbeCofLevels NbePerLeft.

(** * Moving a derivation *)

(** A derivation moves to cofinal environments at pointwise equal
    stages. *)
Lemma teq_cmv l A rho d A' rho' d' R rho1 d1 rho1' d1' : teq l A rho d A' rho' d' R ->
  cereg rho -> cereg rho' -> cereg rho1 -> cereg rho1' ->
  cenv_cof rho rho1 -> seq d d1 -> cenv_cof rho' rho1' -> seq d' d1' -> teq l A rho1 d1 A' rho1' d1' R.
Proof.
  intros D G G' G1 G1' E S E' S'.
  pose proof (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D G G') _ _ G1 G1' E E') as D1.
  exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D1 G1 G1') _ _ _ _ G1 G1' (ceenv_refl _) S (ceenv_refl _) S').
Qed.

(** The type of equivalences lifted is that of the lifted parts. *)
Lemma liftb_equiv b T B : liftb b (equiv T B) = equiv (liftb b T) (liftb b B).
Proof.
  destruct b; [apply ty_lift_equiv | reflexivity].
Qed.

(** The lift keeps C5's new types' heads. *)
Lemma liftb_nat b : liftb b TNat = TNat.
Proof. destruct b; reflexivity. Qed.

Lemma liftb_empty b : liftb b TEmpty = TEmpty.
Proof. destruct b; reflexivity. Qed.

Lemma liftb_unit b : liftb b TUnit = TUnit.
Proof. destruct b; reflexivity. Qed.

Lemma liftb_sum b A B : liftb b (TSum A B) = TSum (liftb b A) (liftb b B).
Proof. destruct b; reflexivity. Qed.

Lemma liftb_id b A a0 a1 : liftb b (TId A a0 a1) = TId (liftb b A) a0 a1.
Proof. destruct b; reflexivity. Qed.

Lemma liftb_dshift b A : liftb b (ty_dshift A) = ty_dshift (liftb b A).
Proof. destruct b; [symmetry; apply ty_dsubst_lift | reflexivity]. Qed.

(** Reflection at the lift of a family's left side is related to
    whatever reflection at the family is related to. *)
Lemma creflect_liftb_iff l A rho delta A' rho' delta' R b e' X : cereg rho -> cereg rho' -> nterm e' ->
  teq l A rho delta A' rho' delta' R -> teq l (liftb b A) rho delta A' rho' delta' R ->
  R (creflect (liftb b A) rho delta e') X <-> R (creflect A rho delta e') X.
Proof.
  intros G G' He D Db.
  destruct (teq_per _ _ _ _ _ _ _ _ G G' D) as [Ps Pt].
  pose proof (creflect_rel_lvl l _ _ _ _ _ _ _ e' G G' He Db) as E1.
  pose proof (creflect_rel_lvl l _ _ _ _ _ _ _ e' G G' He D) as E0.
  pose proof (Pt _ _ _ E1 (Ps _ _ E0)) as E2.
  split; intros HX; [exact (Pt _ _ _ (Ps _ _ E2) HX) | exact (Pt _ _ _ E2 HX)].
Qed.

(** * Examples *)

(** The lift of a sum of natural numbers is itself. *)
Example liftb_sum_nat b : liftb b (TSum TNat TNat) = TSum TNat TNat.
Proof. rewrite liftb_sum, !liftb_nat; reflexivity. Qed.
