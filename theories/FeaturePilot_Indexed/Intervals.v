(** The interval of the feature pilot's indexed syntax at C1a's and at
    C1a-Conj's: the same dimension terms, with C1a's cofibrations or
    with those of C1a-Conj, which add conjunction. Each is a value of
    version (i)'s class of the interval, which a product's feature set
    names.

    Source: Written here, following C1a's [Syntax.v], [SyntaxLaws.v] and
    [Entailment.v] (CartesianInterval) and C1a-Conj's [Syntax.v] and
    [Entailment.v] (CartesianInterval_Conj), whose operations and laws these
    records give, and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution, p. 436). Part (p4) of the reuse plan, version
    (iii): one syntax indexed by a feature record.

    System: FeaturePilot_Indexed. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require SyntaxLaws Entailment.
From Loquat.CartesianInterval_Conj Require Syntax Entailment.
From Loquat.LibCubical.FeatureClasses Require Import Interval.

Module C1a.
  Import CartesianInterval.SyntaxLaws CartesianInterval.Entailment.
  Definition interval : Interval dim cof :=
    Build_Interval _ _ dvar dsubst dup dshift csubst dsubst_ext dup_ext
      csubst_ext dsubst_id dup_id csubst_id dsubst_comp dup_comp csubst_comp
      (fun _ _ => eq_refl) ceq cbot cor entails.
End C1a.

Module C1aConj.
  Import CartesianInterval.SyntaxLaws CartesianInterval_Conj.Syntax
    CartesianInterval_Conj.Entailment.
  Definition interval : Interval dim cof :=
    Build_Interval _ _ dvar dsubst dup dshift csubst dsubst_ext dup_ext
      csubst_ext dsubst_id dup_id csubst_id dsubst_comp dup_comp csubst_comp
      (fun _ _ => eq_refl) ceq cbot cor entails.
End C1aConj.
