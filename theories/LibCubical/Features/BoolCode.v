(** The code of the booleans in a universe, [cbool l], a module of the
    feature pilot for the booleans and the universes together: its
    clauses of the base's operations, and its cases of its laws.

    Source: Written here, following C5's [Syntax.v], [SyntaxLaws.v] and
    [SubstLaws.v] (CartesianTarget), whose constructors, clauses and laws
    these are, and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.12
    (universes, p. 449). Part (p4) of the reuse plan, version (ii): one
    module type per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export BaseLaws.

Module Type BoolCodeSyntax (Import I : Interval) (Import B : Base I).
  Parameter Inline cbool : nat -> tm.
  Parameter Inline tm_dsubst_cbool : forall sigma l,
    tm_dsubst sigma (cbool l) = cbool l.
  Parameter Inline tm_ren_cbool : forall xi l,
    tm_ren xi (cbool l) = cbool l.
  Parameter Inline tm_subst_cbool : forall tau l,
    tm_subst tau (cbool l) = cbool l.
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

(** Its cases of the laws of the substitution of terms. The laws after
    extensionality take as section hypotheses those that a product has
    proved of every term before them. *)
Module BoolCodeSubstLaws (Import I : Interval) (Import B : Base I)
    (Import F : BoolCodeSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite tm_dsubst_cbool tm_ren_cbool tm_subst_cbool : feature_eqs.

  Lemma cbool_subst_ext l : subst_ext_tm (cbool l).
  Proof. slaw. Qed.

  Section Laws.
  Hypotheses (ty_subst_ext : forall A, subst_ext_ty A)
    (tm_subst_ext : forall t, subst_ext_tm t) (tm_ren_ext : forall t, ren_ext_tm t)
    (tm_ren_comp : forall t, ren_comp_tm t) (tm_dsubst_ext : forall t, dsubst_ext_tm t)
    (tm_dsubst_comp : forall t, dsubst_comp_tm t)
    (tm_dsubst_ren : forall t, dsubst_ren_tm t).

    Lemma cbool_subst_ren l : subst_ren_tm (cbool l).
    Proof. slaw. Qed.
    Lemma cbool_ren_subst l : ren_subst_tm (cbool l).
    Proof. slaw. Qed.
    Lemma cbool_dsubst_subst l : dsubst_subst_tm (cbool l).
    Proof. slaw. Qed.
    Lemma cbool_subst_id l : subst_id_tm (cbool l).
    Proof. slaw. Qed.

  Section Comp.
  Hypotheses (tm_subst_ren : forall t, subst_ren_tm t)
    (tm_ren_subst : forall t, ren_subst_tm t)
    (tm_dsubst_subst : forall t, dsubst_subst_tm t).

    Lemma cbool_subst_comp l : subst_comp_tm (cbool l).
    Proof. slaw. Qed.
  End Comp.
  End Laws.

  Global Hint Resolve cbool_subst_ext cbool_subst_ren cbool_ren_subst
    cbool_dsubst_subst cbool_subst_id cbool_subst_comp : feature_cases.
End BoolCodeSubstLaws.
