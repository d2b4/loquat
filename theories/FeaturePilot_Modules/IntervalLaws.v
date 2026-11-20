(** The rows of the feature pilot's laws of the interval, which the
    stability of its judgments under cofibrations and under dimension
    substitutions reads, at C1a's and at C1a-Conj's interval: the
    equations hold by computation, and the laws of entailment are the
    libraries' own.

    Source: Written here, following C1a's [Entailment.v] and
    [Stability.v] (CartesianInterval) and C1a-Conj's [Entailment.v] and
    [Stability.v] (CartesianInterval_Conj), whose [E_hyp],
    [entails_cut_all] and [entails_subst] these rows take; Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.3 (dimension
    substitution, p. 436) and §2.4 (cofibrations and their entailment,
    p. 439). Part (p4) of the reuse plan, version (ii): one module type
    per former.

    System: FeaturePilot_Modules. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianInterval_Conj Require Stability.
From Loquat.LibCubical.Features Require Import IntervalLaws.
From Loquat.FeaturePilot_Modules Require Import Intervals.

Module C1aLaws <: IntervalLaws C1a.
  Import C1a.
  Definition dsubst_dvar sigma n : dsubst sigma (dvar n) = sigma n := eq_refl.
  Definition dup_0 sigma : dup sigma 0 = dvar 0 := eq_refl.
  Definition dshift_dvar n : dshift n = dvar (S n) := eq_refl.
  Definition csubst_ceq sigma r r' :
    csubst sigma (ceq r r') = ceq (dsubst sigma r) (dsubst sigma r') := eq_refl.
  Definition csubst_cbot sigma : csubst sigma cbot = cbot := eq_refl.
  Definition csubst_cor sigma a b :
    csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b) := eq_refl.
  Definition entails_hyp := CartesianInterval.Entailment.E_hyp.
  Definition entails_cut_all := CartesianInterval.Stability.entails_cut_all.
  Definition entails_subst := CartesianInterval.Stability.entails_subst.
End C1aLaws.

Module C1aConjLaws <: IntervalLaws C1aConj.
  Import C1aConj.
  Definition dsubst_dvar sigma n : dsubst sigma (dvar n) = sigma n := eq_refl.
  Definition dup_0 sigma : dup sigma 0 = dvar 0 := eq_refl.
  Definition dshift_dvar n : dshift n = dvar (S n) := eq_refl.
  Definition csubst_ceq sigma r r' :
    csubst sigma (ceq r r') = ceq (dsubst sigma r) (dsubst sigma r') := eq_refl.
  Definition csubst_cbot sigma : csubst sigma cbot = cbot := eq_refl.
  Definition csubst_cor sigma a b :
    csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b) := eq_refl.
  Definition entails_hyp := CartesianInterval_Conj.Entailment.E_hyp.
  Definition entails_cut_all := CartesianInterval_Conj.Stability.entails_cut_all.
  Definition entails_subst := CartesianInterval_Conj.Stability.entails_subst.
End C1aConjLaws.
