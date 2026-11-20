(** The instances of the feature pilot's class of the laws of the
    interval, which the stability of its judgments under cofibrations
    and under dimension substitutions reads, at C1a's and at
    C1a-Conj's interval: the equations hold by computation, and the
    laws of entailment are the libraries' own. Each is exported by a
    module of its own, as the interval's instances are, which a product
    imports alone.

    Source: Written here, following C1a's [Entailment.v] and
    [Stability.v] (CartesianInterval) and C1a-Conj's [Entailment.v] and
    [Stability.v] (CartesianInterval_Conj), whose [E_hyp],
    [entails_cut_all] and [entails_subst] these instances take; Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.3 (dimension
    substitution, p. 436) and §2.4 (cofibrations and their entailment,
    p. 439). Part (p4) of the reuse plan, version (i): one class per
    former.

    System: FeaturePilot_Classes. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianInterval_Conj Require Stability.
From Loquat.LibCubical.FeatureClasses Require Import IntervalLaws.
From Loquat.FeaturePilot_Classes Require Import Intervals.
Import ClassIntervalLaws.

Module C1aLaws.
  Import C1a.
  #[export] Instance intervalLaws : IntervalLaws dim cof := {|
    dsubst_dvar _ _ := eq_refl; dup_0 _ := eq_refl; dshift_dvar _ := eq_refl;
    csubst_ceq _ _ _ := eq_refl; csubst_cbot _ := eq_refl; csubst_cor _ _ _ := eq_refl;
    entails_hyp := CartesianInterval.Entailment.E_hyp;
    entails_cut_all := CartesianInterval.Stability.entails_cut_all;
    entails_subst := CartesianInterval.Stability.entails_subst |}.
End C1aLaws.

Module C1aConjLaws.
  Import C1aConj.
  #[export] Instance intervalLaws : IntervalLaws dim cof := {|
    dsubst_dvar _ _ := eq_refl; dup_0 _ := eq_refl; dshift_dvar _ := eq_refl;
    csubst_ceq _ _ _ := eq_refl; csubst_cbot _ := eq_refl; csubst_cor _ _ _ := eq_refl;
    entails_hyp := CartesianInterval_Conj.Entailment.E_hyp;
    entails_cut_all := CartesianInterval_Conj.Stability.entails_cut_all;
    entails_subst := CartesianInterval_Conj.Stability.entails_subst |}.
End C1aConjLaws.
