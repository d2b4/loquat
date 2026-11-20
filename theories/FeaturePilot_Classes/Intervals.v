(** The instances of the feature pilot's interval class at C1a's and at
    C1a-Conj's: the same dimension terms, with C1a's cofibrations or
    with those of C1a-Conj, which add conjunction. Both instances have
    the same carrier of dimension terms, and an instance is found by its
    carriers, so each is exported by a module of its own, which a
    product imports alone.

    Source: Written here, following C1a's [Syntax.v], [SyntaxLaws.v] and
    [Entailment.v] (CartesianInterval) and C1a-Conj's [Syntax.v] and
    [Entailment.v] (CartesianInterval_Conj), whose operations and laws these
    instances give, and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published version,
    §2.3 (dimension substitution, p. 436). Part (p4) of the reuse plan,
    version (i): one class per former.

    System: FeaturePilot_Classes. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require SyntaxLaws Entailment.
From Loquat.CartesianInterval_Conj Require Syntax Entailment.
From Loquat.LibCubical.FeatureClasses Require Import Interval.

Module C1a.
  Import CartesianInterval.SyntaxLaws CartesianInterval.Entailment.
  Notation dim := dim.
  Notation cof := cof.
  Notation dshift := dshift.
  #[export] Instance interval : Interval dim cof := {|
    Interval.dvar := dvar; Interval.dsubst := dsubst; Interval.dup := dup;
    Interval.csubst := csubst; Interval.dsubst_ext := dsubst_ext;
    Interval.dup_ext := dup_ext; Interval.csubst_ext := csubst_ext;
    Interval.dsubst_id := dsubst_id; Interval.dup_id := dup_id;
    Interval.csubst_id := csubst_id; Interval.dsubst_comp := dsubst_comp;
    Interval.dup_comp := dup_comp; Interval.csubst_comp := csubst_comp;
    Interval.dshift := dshift; Interval.dup_shift _ _ := eq_refl;
    Interval.ceq := ceq; Interval.cbot := cbot; Interval.cor := cor;
    Interval.entails := entails |}.
End C1a.

Module C1aConj.
  Import CartesianInterval.SyntaxLaws CartesianInterval_Conj.Syntax
    CartesianInterval_Conj.Entailment.
  Notation dim := dim.
  Notation cof := cof.
  Notation dshift := dshift.
  #[export] Instance interval : Interval dim cof := {|
    Interval.dvar := dvar; Interval.dsubst := dsubst; Interval.dup := dup;
    Interval.csubst := csubst; Interval.dsubst_ext := dsubst_ext;
    Interval.dup_ext := dup_ext; Interval.csubst_ext := csubst_ext;
    Interval.dsubst_id := dsubst_id; Interval.dup_id := dup_id;
    Interval.csubst_id := csubst_id; Interval.dsubst_comp := dsubst_comp;
    Interval.dup_comp := dup_comp; Interval.csubst_comp := csubst_comp;
    Interval.dshift := dshift; Interval.dup_shift _ _ := eq_refl;
    Interval.ceq := ceq; Interval.cbot := cbot; Interval.cor := cor;
    Interval.entails := entails |}.
End C1aConj.
