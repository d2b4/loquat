(** Laws of entailed unifiers over C1a-Conj's entailment, the part of
    C1a's that a judgment's conversion along an entailed substitution
    uses: a substitution each of whose variables a list of cofibrations
    entails equal to its image fixes every valuation that satisfies the
    list, makes each cofibration equivalent to its image, and survives
    extension and a binder of a dimension; and, on each face of a list
    of hypotheses, the unifier that solves it, or the face's
    inconsistency, as C5's FaceNormalization.v reads them.

    Source: Written here, following C1a's [Unifiers.v]
    (CartesianInterval), whose statements follow Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.3 (dimension substitution,
    p. 436) and §2.4 (equality reflection, p. 439). The proofs go
    through C1a-Conj's completeness for the cube model
    ([Decision.v]).

    System: CartesianInterval_Conj. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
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

Lemma unifier_pin1 psi c :
  entails psi (ceq (dvar 1) c) -> entails_unifier psi (dpin1 c).
Proof.
  intros H [|[|k]]; simpl; [apply E_refl | exact H | apply E_refl].
Qed.

Lemma unifier_pin0 psi c :
  entails psi (ceq (dvar 0) c) -> entails_unifier psi (dscons c dshift).
Proof. intros H [|k]; simpl; [exact H | apply E_refl]. Qed.

(** * Faces *)

(** On a face of the hypotheses, a choice of one conjunction from the
    normal form of each, the unifier that [solve] (C1a's Unify.v)
    computes is most general and satisfies the hypotheses, and where it
    computes none the face is inconsistent. *)
Lemma face_unifier phi C :
  In C (choices (map nf phi)) ->
  entails (map eqc C ++ phi) cbot \/
  exists theta, (forall c, In c phi -> sat theta c) /\ entails_unifier (map eqc C ++ phi) theta.
Proof.
  intros HC; set (psi := map eqc C ++ phi).
  assert (HtC : forall e, In e C -> entails psi (eqc e))
    by (intros e He; apply E_hyp, in_app_iff; left; now apply in_map).
  pose proof (solve_entails psi C dvar HtC ltac:(intros k; apply E_refl)) as Hs.
  destruct (solve dvar C) as [theta |] eqn:Hsolve; [right | now left].
  exists theta; split; [| exact Hs].
  destruct (solve_unifies C dvar theta ltac:(intros k; reflexivity) Hsolve) as (_ & Hun & _).
  intros c Hc; destruct (choices_pick _ _ _ HC (in_map _ _ _ Hc)) as (C0 & HC0 & Hi).
  apply sat_nf; exists C0; split; [exact HC0 |].
  intros e He; exact (Hun e (Hi e He)).
Qed.
