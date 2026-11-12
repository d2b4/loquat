(** Laws of the instances of C3's types and terms, a substitution of
    dimensions followed by one of terms: pointwise equal substitutions
    extended by one term, and an instance renamed, substituted or
    instantiated again is an instance at the composite substitutions.
    The glued validity of a line (GluingValid.v) is stated at such
    instances.

    Source: Written here, as C2's SubstInstances.v (CartesianGlue) and
    C1c's (CartesianPiSigma) over C3's terms, following the composition
    laws of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.6 (term substitution, and its composition with dimension
    substitution, p. 441), in the σ-calculus form of Abadi, Cardelli,
    Curien and Lévy (Explicit Substitutions, JFP 1991, the authors'
    version of 31 May 1991). In that form the laws are of the
    substitutions defined by recursion on the syntax, which that
    calculus states as rules of its explicit substitutions: composition
    is its rule Clos, [a[s][t] = a[s ∘ t]] (§3.1, p. 11), with a
    renaming read as a substitution; the laws at a lifted or a single
    substitution are equations derived with the rules its §3.2 adds
    (pp. 17–18). That calculus has one sort of variables, and its
    substitutions are terms, not functions, so the laws relating the
    substitution of dimensions to that of terms, and those by which a
    substitution acts only through its values, have no counterpart
    there.

    System: CartesianCircle. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianCircle Require Export SubstLaws.
From Loquat.CartesianInterval Require Import Stages.

(** * Instances *)

(** Pointwise equal substitutions extended by one term. *)
Lemma scons_ext (u : tm) sigma sigma' :
  (forall n, sigma n = sigma' n) -> forall n, scons u sigma n = scons u sigma' n.
Proof. intros H [| n]; [reflexivity | apply H]. Qed.

(** An instance renamed and substituted is an instance. *)
Lemma ty_inst_comp xi zeta' sigma zeta A :
  ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A)))
  = ty_subst (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))) (ty_dsubst (dcomp zeta' zeta) A).
Proof. rewrite ty_dsubst_subst, ty_ren_subst, ty_dsubst_comp; reflexivity. Qed.

Lemma tm_inst_comp xi zeta' sigma zeta t :
  tm_ren xi (tm_dsubst zeta' (tm_subst sigma (tm_dsubst zeta t)))
  = tm_subst (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))) (tm_dsubst (dcomp zeta' zeta) t).
Proof.
  rewrite (proj2 dsubst_subst_all), (proj2 ren_subst_all), tm_dsubst_comp; reflexivity.
Qed.

(** An instance of an instance is an instance. *)
Lemma ty_inst_inst sigma' zeta' sigma zeta A :
  ty_subst sigma' (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A)))
  = ty_subst (fun n => tm_subst sigma' (tm_dsubst zeta' (sigma n))) (ty_dsubst (dcomp zeta' zeta) A).
Proof. rewrite ty_dsubst_subst, ty_subst_comp, ty_dsubst_comp; reflexivity. Qed.

Lemma tm_inst_inst sigma' zeta' sigma zeta t :
  tm_subst sigma' (tm_dsubst zeta' (tm_subst sigma (tm_dsubst zeta t)))
  = tm_subst (fun n => tm_subst sigma' (tm_dsubst zeta' (sigma n))) (tm_dsubst (dcomp zeta' zeta) t).
Proof. rewrite tm_dsubst_subst, tm_subst_comp, tm_dsubst_comp; reflexivity. Qed.
