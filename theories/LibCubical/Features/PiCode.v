(** The code of Π in a universe, [cpi a b], whose codomain binds a term
    variable, a module of the feature pilot for Π and the universes
    together: its clauses of the base's operations, and its cases of its
    laws.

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

Module Type PiCodeSyntax (Import I : Interval) (Import B : Base I).
  Parameter Inline cpi : tm -> tm -> tm.
  Parameter Inline tm_dsubst_cpi : forall sigma a b,
    tm_dsubst sigma (cpi a b) = cpi (tm_dsubst sigma a) (tm_dsubst sigma b).
  Parameter Inline tm_ren_cpi : forall xi a b,
    tm_ren xi (cpi a b) = cpi (tm_ren xi a) (tm_ren (up_ren xi) b).
  Parameter Inline tm_subst_cpi : forall tau a b,
    tm_subst tau (cpi a b) = cpi (tm_subst tau a) (tm_subst (up tau) b).
End PiCodeSyntax.

Module PiCodeLaws (Import I : Interval) (Import B : Base I)
    (Import F : PiCodeSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite tm_dsubst_cpi tm_ren_cpi : feature_eqs.

  Lemma cpi_dsubst_ext a b :
    dsubst_ext_tm a -> dsubst_ext_tm b -> dsubst_ext_tm (cpi a b).
  Proof. law. Qed.
  Lemma cpi_dsubst_id a b :
    dsubst_id_tm a -> dsubst_id_tm b -> dsubst_id_tm (cpi a b).
  Proof. law. Qed.
  Lemma cpi_dsubst_comp a b :
    dsubst_comp_tm a -> dsubst_comp_tm b -> dsubst_comp_tm (cpi a b).
  Proof. law. Qed.
  Lemma cpi_ren_ext a b : ren_ext_tm a -> ren_ext_tm b -> ren_ext_tm (cpi a b).
  Proof. law. Qed.
  Lemma cpi_ren_comp a b :
    ren_ext_tm b -> ren_comp_tm a -> ren_comp_tm b -> ren_comp_tm (cpi a b).
  Proof. law. Qed.
  Lemma cpi_dsubst_ren a b :
    dsubst_ren_tm a -> dsubst_ren_tm b -> dsubst_ren_tm (cpi a b).
  Proof. law. Qed.

  Global Hint Resolve cpi_dsubst_ext cpi_dsubst_id cpi_dsubst_comp cpi_ren_ext
    cpi_ren_comp cpi_dsubst_ren : feature_cases.
End PiCodeLaws.

(** Its cases of the laws of the substitution of terms. The laws after
    extensionality take as section hypotheses those that a product has
    proved of every term before them. *)
Module PiCodeSubstLaws (Import I : Interval) (Import B : Base I)
    (Import F : PiCodeSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite tm_dsubst_cpi tm_ren_cpi tm_subst_cpi : feature_eqs.

  Lemma cpi_subst_ext a b : subst_ext_tm a -> subst_ext_tm b ->
    subst_ext_tm (cpi a b).
  Proof. slaw. Qed.

  Section Laws.
  Hypotheses (ty_subst_ext : forall A, subst_ext_ty A)
    (tm_subst_ext : forall t, subst_ext_tm t) (tm_ren_ext : forall t, ren_ext_tm t)
    (tm_ren_comp : forall t, ren_comp_tm t) (tm_dsubst_ext : forall t, dsubst_ext_tm t)
    (tm_dsubst_comp : forall t, dsubst_comp_tm t)
    (tm_dsubst_ren : forall t, dsubst_ren_tm t).

    Lemma cpi_subst_ren a b : subst_ren_tm a -> subst_ren_tm b ->
      subst_ren_tm (cpi a b).
    Proof. slaw. Qed.
    Lemma cpi_ren_subst a b : ren_subst_tm a -> ren_subst_tm b ->
      ren_subst_tm (cpi a b).
    Proof. slaw. Qed.
    Lemma cpi_dsubst_subst a b : dsubst_subst_tm a -> dsubst_subst_tm b ->
      dsubst_subst_tm (cpi a b).
    Proof. slaw. Qed.
    Lemma cpi_subst_id a b : subst_id_tm a -> subst_id_tm b -> subst_id_tm (cpi a b).
    Proof. slaw. Qed.

  Section Comp.
  Hypotheses (tm_subst_ren : forall t, subst_ren_tm t)
    (tm_ren_subst : forall t, ren_subst_tm t)
    (tm_dsubst_subst : forall t, dsubst_subst_tm t).

    Lemma cpi_subst_comp a b : subst_comp_tm a -> subst_comp_tm b ->
      subst_comp_tm (cpi a b).
    Proof. slaw. Qed.
  End Comp.
  End Laws.

  Global Hint Resolve cpi_subst_ext cpi_subst_ren cpi_ren_subst cpi_dsubst_subst
    cpi_subst_id cpi_subst_comp : feature_cases.
End PiCodeSubstLaws.
