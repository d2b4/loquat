(** The code of binary sums in a universe, [csum a b], which binds
    nothing, a module of the feature pilot for sums and the universes
    together: its clauses of the base's operations, and its cases of its
    laws.

    Source: Written here, following C5's [Syntax.v], [SyntaxLaws.v] and
    [SubstLaws.v] (CartesianTarget), whose constructor, clauses and laws
    these are. Part (p4) of the reuse plan, version (ii): one module type
    per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export BaseLaws.

Module Type SumCodeSyntax (Import I : Interval) (Import B : Base I).
  Parameter Inline csum : tm -> tm -> tm.
  Parameter Inline tm_dsubst_csum : forall sigma a b,
    tm_dsubst sigma (csum a b) = csum (tm_dsubst sigma a) (tm_dsubst sigma b).
  Parameter Inline tm_ren_csum : forall xi a b,
    tm_ren xi (csum a b) = csum (tm_ren xi a) (tm_ren xi b).
  Parameter Inline tm_subst_csum : forall tau a b,
    tm_subst tau (csum a b) = csum (tm_subst tau a) (tm_subst tau b).
End SumCodeSyntax.

Module SumCodeLaws (Import I : Interval) (Import B : Base I)
    (Import F : SumCodeSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite tm_dsubst_csum tm_ren_csum : feature_eqs.

  Lemma csum_dsubst_ext a b :
    dsubst_ext_tm a -> dsubst_ext_tm b -> dsubst_ext_tm (csum a b).
  Proof. law. Qed.
  Lemma csum_dsubst_id a b :
    dsubst_id_tm a -> dsubst_id_tm b -> dsubst_id_tm (csum a b).
  Proof. law. Qed.
  Lemma csum_dsubst_comp a b :
    dsubst_comp_tm a -> dsubst_comp_tm b -> dsubst_comp_tm (csum a b).
  Proof. law. Qed.
  Lemma csum_ren_ext a b : ren_ext_tm a -> ren_ext_tm b -> ren_ext_tm (csum a b).
  Proof. law. Qed.
  Lemma csum_ren_comp a b :
    ren_comp_tm a -> ren_comp_tm b -> ren_comp_tm (csum a b).
  Proof. law. Qed.
  Lemma csum_dsubst_ren a b :
    dsubst_ren_tm a -> dsubst_ren_tm b -> dsubst_ren_tm (csum a b).
  Proof. law. Qed.

  Global Hint Resolve csum_dsubst_ext csum_dsubst_id csum_dsubst_comp csum_ren_ext
    csum_ren_comp csum_dsubst_ren : feature_cases.
End SumCodeLaws.

(** Its cases of the laws of the substitution of terms. The laws after
    extensionality take as section hypotheses those that a product has
    proved of every term before them. *)
Module SumCodeSubstLaws (Import I : Interval) (Import B : Base I)
    (Import F : SumCodeSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite tm_dsubst_csum tm_ren_csum tm_subst_csum : feature_eqs.

  Lemma csum_subst_ext a b : subst_ext_tm a -> subst_ext_tm b ->
    subst_ext_tm (csum a b).
  Proof. slaw. Qed.

  Section Laws.
  Hypotheses (ty_subst_ext : forall A, subst_ext_ty A)
    (tm_subst_ext : forall t, subst_ext_tm t) (tm_ren_ext : forall t, ren_ext_tm t)
    (tm_ren_comp : forall t, ren_comp_tm t) (tm_dsubst_ext : forall t, dsubst_ext_tm t)
    (tm_dsubst_comp : forall t, dsubst_comp_tm t)
    (tm_dsubst_ren : forall t, dsubst_ren_tm t).

    Lemma csum_subst_ren a b : subst_ren_tm a -> subst_ren_tm b ->
      subst_ren_tm (csum a b).
    Proof. slaw. Qed.
    Lemma csum_ren_subst a b : ren_subst_tm a -> ren_subst_tm b ->
      ren_subst_tm (csum a b).
    Proof. slaw. Qed.
    Lemma csum_dsubst_subst a b : dsubst_subst_tm a -> dsubst_subst_tm b ->
      dsubst_subst_tm (csum a b).
    Proof. slaw. Qed.
    Lemma csum_subst_id a b : subst_id_tm a -> subst_id_tm b -> subst_id_tm (csum a b).
    Proof. slaw. Qed.

  Section Comp.
  Hypotheses (tm_subst_ren : forall t, subst_ren_tm t)
    (tm_ren_subst : forall t, ren_subst_tm t)
    (tm_dsubst_subst : forall t, dsubst_subst_tm t).

    Lemma csum_subst_comp a b : subst_comp_tm a -> subst_comp_tm b ->
      subst_comp_tm (csum a b).
    Proof. slaw. Qed.
  End Comp.
  End Laws.

  Global Hint Resolve csum_subst_ext csum_subst_ren csum_ren_subst csum_dsubst_subst
    csum_subst_id csum_subst_comp : feature_cases.
End SumCodeSubstLaws.
