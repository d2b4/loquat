(** Laws of entailed unifiers over C1a-Conj's entailment, the part of
    C1a's that a judgment's conversion along an entailed substitution
    uses: a substitution each of whose variables a list of cofibrations
    entails equal to its image fixes every valuation that satisfies the
    list, makes each cofibration equivalent to its image, and survives
    extension and a binder of a dimension.

    Source: Written here, following C1a's [Unifiers.v]
    (CartesianInterval), whose statements follow Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.3 (dimension substitution,
    p. 436) and §2.5 (equality reflection, pp. 440–441). The proofs go
    through C1a-Conj's completeness for the cube model
    ([Decision.v]).

    System: CartesianInterval_Conj. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Export Decision Semantics.
Import ListNotations.

(** * Entailed unifiers *)

(** A substitution satisfying [entails_unifier φ σ] fixes, up to [φ],
    every valuation that satisfies [φ]. *)
Lemma unifier_sat phi sigma tau :
  entails_unifier phi sigma -> (forall c, In c phi -> sat tau c) ->
  forall n, dsubst tau (sigma n) = tau n.
Proof.
  intros H Htau n; symmetry; exact (entails_sound _ _ (H n) tau Htau).
Qed.

Lemma entails_csubst_conv phi sigma a :
  entails_unifier phi sigma ->
  entails (a :: phi) (csubst sigma a) /\ entails (csubst sigma a :: phi) a.
Proof.
  intros H; split; apply entails_complete; intros tau Htau.
  - rewrite sat_csubst; apply (sat_ext tau).
    + intros n; symmetry; apply (unifier_sat phi); auto using in_cons.
    + apply Htau; now left.
  - specialize (Htau (csubst sigma a) (or_introl eq_refl)) as Ha.
    rewrite sat_csubst in Ha; apply (sat_ext _ tau) in Ha; [exact Ha |].
    intros n; apply (unifier_sat phi); auto using in_cons.
Qed.

Lemma unifier_cons phi sigma a :
  entails_unifier phi sigma -> entails_unifier (a :: phi) sigma.
Proof.
  intros H n; apply (entails_weaken _ _ (H n)); auto using incl_tl, incl_refl.
Qed.

Lemma unifier_shift phi sigma :
  entails_unifier phi sigma -> entails_unifier (cshift_ctx phi) (dup sigma).
Proof.
  intros H [| n]; [apply E_refl |].
  exact (entails_subst _ _ (H n) dshift).
Qed.

Lemma cof_le_nil psi : cof_le psi [].
Proof. intros c []. Qed.

(** * Unifiers that pin one variable *)

(** Give index 1 the value [c], and fix the others. *)
Definition dpin1 (c : dim) (n : nat) : dim :=
  match n with 1 => c | n => dvar n end.

Lemma unifier_pin1 psi c :
  entails psi (ceq (dvar 1) c) -> entails_unifier psi (dpin1 c).
Proof.
  intros H [|[|k]]; simpl; [apply E_refl | exact H | apply E_refl].
Qed.

(** Under [z] and [x], inserting [x] under the binder of [z] and then
    giving it the value [c] is swapping [z] and [x] and then pinning
    [x] to [c]. The Kan equation of path types uses these at its
    endpoints (LibCubical.KanTyping). *)
Lemma dins1_dswap n : dsubst (dscons (dvar 1) dvar) (dup dins1 n) = dswap n.
Proof. now destruct n as [|[|k]]. Qed.

Lemma dins1_dpin1 c n :
  dsubst (dscons c dvar) (dup dins1 n) = dsubst (dpin1 c) (dswap n).
Proof. now destruct n as [|[|k]]. Qed.

Lemma unifier_pin0 psi c :
  entails psi (ceq (dvar 0) c) -> entails_unifier psi (dscons c dshift).
Proof. intros H [|k]; simpl; [exact H | apply E_refl]. Qed.
