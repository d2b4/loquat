(** The laws of the interval of the feature pilot's indexed syntax,
    which the stability of its judgments under cofibrations and under
    dimension substitutions reads, at C1a's and at C1a-Conj's interval:
    the equations hold by computation, and the laws of entailment are
    the libraries' own. Each is a value of the record of the laws, over
    the value of the class of the interval that a product's feature set
    names.

    Source: Written here, following C1a's [Entailment.v] and
    [Stability.v] (CartesianInterval) and C1a-Conj's [Entailment.v] and
    [Stability.v] (CartesianInterval_Conj), whose [E_hyp],
    [entails_cut_all] and [entails_subst] these values take; Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.3 (dimension
    substitution, p. 436) and §2.4 (cofibrations and their entailment,
    p. 439). Part (p4) of the reuse plan, version (iii): one syntax
    indexed by a feature record.

    System: FeaturePilot_Indexed. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianInterval_Conj Require Stability.
From Loquat.LibCubical.FeatureIndexed Require Import IntervalLaws.
From Loquat.FeaturePilot_Indexed Require Import Intervals.
Import IndexLaws.

Module C1aLaws.
  Definition laws : IntervalLaws C1a.interval :=
    @Build_IntervalLaws _ _ C1a.interval (fun _ _ => eq_refl) (fun _ => eq_refl)
      (fun _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ => eq_refl)
      CartesianInterval.Entailment.E_hyp CartesianInterval.Stability.entails_cut_all
      CartesianInterval.Stability.entails_subst.
End C1aLaws.

Module C1aConjLaws.
  Definition laws : IntervalLaws C1aConj.interval :=
    @Build_IntervalLaws _ _ C1aConj.interval (fun _ _ => eq_refl) (fun _ => eq_refl)
      (fun _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ => eq_refl)
      CartesianInterval_Conj.Entailment.E_hyp CartesianInterval_Conj.Stability.entails_cut_all
      CartesianInterval_Conj.Stability.entails_subst.
End C1aConjLaws.
