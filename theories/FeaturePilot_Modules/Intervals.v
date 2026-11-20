(** The rows of the feature pilot's interval at C1a's and at C1a-Conj's:
    the same dimension terms, with C1a's cofibrations or with those of
    C1a-Conj, which add conjunction.

    Source: Written here, following C1a's [Syntax.v], [SyntaxLaws.v] and
    [Entailment.v] (CartesianInterval) and C1a-Conj's [Syntax.v] and
    [Entailment.v] (CartesianInterval_Conj), whose operations and laws these
    rows give, and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution, p. 436). Part (p4) of the reuse plan, version
    (ii): one module type per former.

    System: FeaturePilot_Modules. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require SyntaxLaws Entailment.
From Loquat.CartesianInterval_Conj Require Syntax Entailment.
From Loquat.LibCubical.Features Require Import Interval.

(** The dimension terms, common to both rows. *)
Module Dims.
  Import CartesianInterval.SyntaxLaws.
  Definition dim := dim.
  Definition dvar := dvar.
  Definition dsubst := dsubst.
  Definition dup := dup.
  Definition dsubst_ext := dsubst_ext.
  Definition dup_ext := dup_ext.
  Definition dsubst_id := dsubst_id.
  Definition dup_id := dup_id.
  Definition dsubst_comp := dsubst_comp.
  Definition dup_comp := dup_comp.
  Definition dshift := dshift.
  Definition dup_shift sigma n : dsubst (dup sigma) (dshift n) = dsubst dshift (sigma n)
    := eq_refl.
End Dims.

Module C1a <: Interval.
  Include Dims.
  Import CartesianInterval.SyntaxLaws CartesianInterval.Entailment.
  Definition cof := cof.
  Definition csubst := csubst.
  Definition csubst_ext := csubst_ext.
  Definition csubst_id := csubst_id.
  Definition csubst_comp := csubst_comp.
  Definition ceq := ceq.
  Definition cbot := cbot.
  Definition cor := cor.
  Definition entails := entails.
End C1a.

Module C1aConj <: Interval.
  Include Dims.
  Import CartesianInterval_Conj.Syntax CartesianInterval_Conj.Entailment.
  Definition cof := cof.
  Definition csubst := csubst.
  Definition csubst_ext := csubst_ext.
  Definition csubst_id := csubst_id.
  Definition csubst_comp := csubst_comp.
  Definition ceq := ceq.
  Definition cbot := cbot.
  Definition cor := cor.
  Definition entails := entails.
End C1aConj.
