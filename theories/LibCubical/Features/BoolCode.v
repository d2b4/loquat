(** The code of the booleans in a universe, [cbool l], a module of the
    feature pilot for the booleans and the universes together: its
    clauses of the base's operations, and its cases of its laws.

    Source: Written here, following C5's [Syntax.v] and [SyntaxLaws.v]
    (CartesianTarget), whose constructors, clauses and laws these are,
    and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §2.12 (universes, p. 449).
    Part (p4) of the reuse plan, version (ii): one module type per
    former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export Base.

Module Type BoolCodeSyntax (Import I : Interval) (Import B : Base I).
  Parameter Inline cbool : nat -> tm.
  Parameter Inline tm_dsubst_cbool : forall sigma l,
    tm_dsubst sigma (cbool l) = cbool l.
  Parameter Inline tm_ren_cbool : forall xi l,
    tm_ren xi (cbool l) = cbool l.
End BoolCodeSyntax.

Module BoolCodeLaws (Import I : Interval) (Import B : Base I)
    (Import F : BoolCodeSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite tm_dsubst_cbool tm_ren_cbool : feature_eqs.

  Lemma cbool_dsubst_ext l : dsubst_ext_tm (cbool l).
  Proof. law. Qed.
  Lemma cbool_dsubst_id l : dsubst_id_tm (cbool l).
  Proof. law. Qed.
  Lemma cbool_dsubst_comp l : dsubst_comp_tm (cbool l).
  Proof. law. Qed.
  Lemma cbool_ren_ext l : ren_ext_tm (cbool l).
  Proof. law. Qed.
  Lemma cbool_ren_comp l : ren_comp_tm (cbool l).
  Proof. law. Qed.
  Lemma cbool_dsubst_ren l : dsubst_ren_tm (cbool l).
  Proof. law. Qed.

  Global Hint Resolve cbool_dsubst_ext cbool_dsubst_id cbool_dsubst_comp
    cbool_ren_ext cbool_ren_comp cbool_dsubst_ren : feature_cases.
End BoolCodeLaws.
