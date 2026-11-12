(** Instances of dimensions that satisfy a list of cofibrations: a
    substitution of dimension terms for dimension variables under
    which each cofibration of the list holds without hypotheses, as at
    every substitution for the empty list, with its stability under
    composition, under a binder of a dimension and under extension by
    a cofibration that holds. The fundamental lemmas
    of C1b and C1c quantify over these instances.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, the forced substitutions [I ⊩ σ : Γ]
    at a context of dimension names [I] (p. 16), of which an instance here
    keeps the assignment of dimensions and the condition [φσ = 1] at each
    cofibration, there being no term variables to substitute, read for the
    cofibrations of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.4 (pp. 437–439). Moved from C1b's Fundamental.v (CartesianPaths), and
    its value at the empty list from C1b's and C1c's Normalization.v, so
    that C1c states it once with C1b. The name [sat] is also that of
    satisfaction in the cube model (Semantics.v); a file that imports both
    qualifies one (scripts/duplicate-exceptions.txt).

    System: CartesianInterval. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
Import ListNotations.

(** [sat ρ φ]: each cofibration of [φ] holds at [ρ] without
    hypotheses. *)
Definition sat (rho : nat -> dim) (phi : list cof) : Prop :=
  forall c, In c phi -> entails [] (csubst rho c).

Lemma sat_nil rho : sat rho [].
Proof. intros c []. Qed.

Lemma sat_le rho phi : sat rho phi -> cof_le [] (map (csubst rho) phi).
Proof.
  intros H c Hc; apply in_map_iff in Hc; destruct Hc as (c' & <- & Hc'); now apply H.
Qed.

Lemma sat_entails rho phi a :
  sat rho phi -> entails phi a -> entails [] (csubst rho a).
Proof. intros H Ha; exact (entails_le _ _ _ (entails_subst _ _ Ha rho) (sat_le _ _ H)). Qed.

Lemma sat_cons rho phi a :
  sat rho phi -> entails [] (csubst rho a) -> sat rho (a :: phi).
Proof. intros H Ha c [<- | Hc]; auto. Qed.

Lemma sat_comp rho sigma phi :
  sat rho phi -> sat (fun n => dsubst sigma (rho n)) phi.
Proof.
  intros H c Hc; rewrite <- csubst_comp; exact (entails_subst _ _ (H c Hc) sigma).
Qed.

Lemma sat_up rho phi : sat rho phi -> sat (dup rho) (cshift_ctx phi).
Proof.
  intros H c Hc; unfold cshift_ctx in Hc; apply in_map_iff in Hc.
  destruct Hc as (c' & <- & Hc'); rewrite csubst_up_shift.
  exact (entails_shift _ _ (H c' Hc')).
Qed.

Lemma sat_shift rho r phi : sat rho phi -> sat (dscons r rho) (cshift_ctx phi).
Proof.
  intros H c Hc; unfold cshift_ctx in Hc; apply in_map_iff in Hc.
  destruct Hc as (c' & <- & Hc'); unfold cshift; rewrite csubst_comp.
  rewrite (csubst_ext _ rho); [apply H, Hc' | reflexivity].
Qed.
