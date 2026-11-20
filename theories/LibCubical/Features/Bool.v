(** The booleans as a former of the feature pilot: the type [TBool],
    [ttrue], [tfalse] and [tif C u v1 v2], whose motive [C] binds a term
    variable; their clauses of the base's operations, and their cases of
    its laws.

    Source: Written here, following C5's [Syntax.v], [SyntaxLaws.v] and
    [SubstLaws.v] (CartesianTarget), whose constructors, clauses and laws
    these are, and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.13
    (strict booleans, p. 451). Part (p4) of the reuse plan, version (ii):
    one module type per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export BaseLaws.

Module Type BoolSyntax (Import I : Interval) (Import B : Base I).
  Parameter Inline TBool : ty.
  Parameter Inline ttrue : tm.
  Parameter Inline tfalse : tm.
  Parameter Inline tif : ty -> tm -> tm -> tm -> tm.
  Parameter Inline ty_dsubst_TBool : forall sigma,
    ty_dsubst sigma TBool = TBool.
  Parameter Inline tm_dsubst_ttrue : forall sigma,
    tm_dsubst sigma ttrue = ttrue.
  Parameter Inline tm_dsubst_tfalse : forall sigma,
    tm_dsubst sigma tfalse = tfalse.
  Parameter Inline tm_dsubst_tif : forall sigma C u v1 v2,
    tm_dsubst sigma (tif C u v1 v2)
    = tif (ty_dsubst sigma C) (tm_dsubst sigma u) (tm_dsubst sigma v1)
        (tm_dsubst sigma v2).
  Parameter Inline ty_ren_TBool : forall xi,
    ty_ren xi TBool = TBool.
  Parameter Inline tm_ren_ttrue : forall xi,
    tm_ren xi ttrue = ttrue.
  Parameter Inline tm_ren_tfalse : forall xi,
    tm_ren xi tfalse = tfalse.
  Parameter Inline tm_ren_tif : forall xi C u v1 v2,
    tm_ren xi (tif C u v1 v2)
    = tif (ty_ren (up_ren xi) C) (tm_ren xi u) (tm_ren xi v1) (tm_ren xi v2).
  Parameter Inline ty_subst_TBool : forall tau,
    ty_subst tau TBool = TBool.
  Parameter Inline tm_subst_ttrue : forall tau,
    tm_subst tau ttrue = ttrue.
  Parameter Inline tm_subst_tfalse : forall tau,
    tm_subst tau tfalse = tfalse.
  Parameter Inline tm_subst_tif : forall tau C u v1 v2,
    tm_subst tau (tif C u v1 v2) = tif (ty_subst (up tau) C) (tm_subst tau u) (tm_subst tau v1) (tm_subst tau v2).
End BoolSyntax.

Module BoolLaws (Import I : Interval) (Import B : Base I)
    (Import F : BoolSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite ty_dsubst_TBool tm_dsubst_ttrue tm_dsubst_tfalse
    tm_dsubst_tif ty_ren_TBool tm_ren_ttrue tm_ren_tfalse tm_ren_tif : feature_eqs.

  Lemma TBool_dsubst_ext : dsubst_ext_ty TBool.
  Proof. law. Qed.
  Lemma TBool_dsubst_id : dsubst_id_ty TBool.
  Proof. law. Qed.
  Lemma TBool_dsubst_comp : dsubst_comp_ty TBool.
  Proof. law. Qed.
  Lemma TBool_ren_ext : ren_ext_ty TBool.
  Proof. law. Qed.
  Lemma TBool_ren_comp : ren_comp_ty TBool.
  Proof. law. Qed.
  Lemma TBool_dsubst_ren : dsubst_ren_ty TBool.
  Proof. law. Qed.

  Lemma ttrue_dsubst_ext : dsubst_ext_tm ttrue.
  Proof. law. Qed.
  Lemma ttrue_dsubst_id : dsubst_id_tm ttrue.
  Proof. law. Qed.
  Lemma ttrue_dsubst_comp : dsubst_comp_tm ttrue.
  Proof. law. Qed.
  Lemma ttrue_ren_ext : ren_ext_tm ttrue.
  Proof. law. Qed.
  Lemma ttrue_ren_comp : ren_comp_tm ttrue.
  Proof. law. Qed.
  Lemma ttrue_dsubst_ren : dsubst_ren_tm ttrue.
  Proof. law. Qed.

  Lemma tfalse_dsubst_ext : dsubst_ext_tm tfalse.
  Proof. law. Qed.
  Lemma tfalse_dsubst_id : dsubst_id_tm tfalse.
  Proof. law. Qed.
  Lemma tfalse_dsubst_comp : dsubst_comp_tm tfalse.
  Proof. law. Qed.
  Lemma tfalse_ren_ext : ren_ext_tm tfalse.
  Proof. law. Qed.
  Lemma tfalse_ren_comp : ren_comp_tm tfalse.
  Proof. law. Qed.
  Lemma tfalse_dsubst_ren : dsubst_ren_tm tfalse.
  Proof. law. Qed.

  Lemma tif_dsubst_ext C u v1 v2 :
    dsubst_ext_ty C -> dsubst_ext_tm u -> dsubst_ext_tm v1 ->
    dsubst_ext_tm v2 -> dsubst_ext_tm (tif C u v1 v2).
  Proof. law. Qed.
  Lemma tif_dsubst_id C u v1 v2 :
    dsubst_id_ty C -> dsubst_id_tm u -> dsubst_id_tm v1 -> dsubst_id_tm v2 ->
    dsubst_id_tm (tif C u v1 v2).
  Proof. law. Qed.
  Lemma tif_dsubst_comp C u v1 v2 :
    dsubst_comp_ty C -> dsubst_comp_tm u -> dsubst_comp_tm v1 ->
    dsubst_comp_tm v2 -> dsubst_comp_tm (tif C u v1 v2).
  Proof. law. Qed.
  Lemma tif_ren_ext C u v1 v2 :
    ren_ext_ty C -> ren_ext_tm u -> ren_ext_tm v1 -> ren_ext_tm v2 ->
    ren_ext_tm (tif C u v1 v2).
  Proof. law. Qed.
  Lemma tif_ren_comp C u v1 v2 :
    ren_ext_ty C -> ren_comp_ty C -> ren_comp_tm u -> ren_comp_tm v1 ->
    ren_comp_tm v2 -> ren_comp_tm (tif C u v1 v2).
  Proof. law. Qed.
  Lemma tif_dsubst_ren C u v1 v2 :
    dsubst_ren_ty C -> dsubst_ren_tm u -> dsubst_ren_tm v1 ->
    dsubst_ren_tm v2 -> dsubst_ren_tm (tif C u v1 v2).
  Proof. law. Qed.

  Global Hint Resolve TBool_dsubst_ext TBool_dsubst_id TBool_dsubst_comp
    TBool_ren_ext TBool_ren_comp TBool_dsubst_ren ttrue_dsubst_ext
    ttrue_dsubst_id ttrue_dsubst_comp ttrue_ren_ext ttrue_ren_comp
    ttrue_dsubst_ren tfalse_dsubst_ext tfalse_dsubst_id tfalse_dsubst_comp
    tfalse_ren_ext tfalse_ren_comp tfalse_dsubst_ren tif_dsubst_ext
    tif_dsubst_id tif_dsubst_comp tif_ren_ext tif_ren_comp tif_dsubst_ren
    : feature_cases.
End BoolLaws.

(** Its cases of the laws of the substitution of terms. The laws after
    extensionality take as section hypotheses those that a product has
    proved of every term before them. *)
Module BoolSubstLaws (Import I : Interval) (Import B : Base I)
    (Import F : BoolSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite ty_dsubst_TBool tm_dsubst_ttrue tm_dsubst_tfalse
    tm_dsubst_tif ty_ren_TBool tm_ren_ttrue tm_ren_tfalse
    tm_ren_tif ty_subst_TBool tm_subst_ttrue tm_subst_tfalse
    tm_subst_tif : feature_eqs.

  Lemma TBool_subst_ext : subst_ext_ty TBool.
  Proof. slaw. Qed.
  Lemma ttrue_subst_ext : subst_ext_tm ttrue.
  Proof. slaw. Qed.
  Lemma tfalse_subst_ext : subst_ext_tm tfalse.
  Proof. slaw. Qed.
  Lemma tif_subst_ext C u v1 v2 : subst_ext_ty C -> subst_ext_tm u ->
    subst_ext_tm v1 -> subst_ext_tm v2 -> subst_ext_tm (tif C u v1 v2).
  Proof. slaw. Qed.

  Section Laws.
  Hypotheses (ty_subst_ext : forall A, subst_ext_ty A)
    (tm_subst_ext : forall t, subst_ext_tm t) (tm_ren_ext : forall t, ren_ext_tm t)
    (tm_ren_comp : forall t, ren_comp_tm t) (tm_dsubst_ext : forall t, dsubst_ext_tm t)
    (tm_dsubst_comp : forall t, dsubst_comp_tm t)
    (tm_dsubst_ren : forall t, dsubst_ren_tm t).

    Lemma TBool_subst_ren : subst_ren_ty TBool.
    Proof. slaw. Qed.
    Lemma ttrue_subst_ren : subst_ren_tm ttrue.
    Proof. slaw. Qed.
    Lemma tfalse_subst_ren : subst_ren_tm tfalse.
    Proof. slaw. Qed.
    Lemma tif_subst_ren C u v1 v2 : subst_ren_ty C -> subst_ren_tm u ->
      subst_ren_tm v1 -> subst_ren_tm v2 -> subst_ren_tm (tif C u v1 v2).
    Proof. slaw. Qed.
    Lemma TBool_ren_subst : ren_subst_ty TBool.
    Proof. slaw. Qed.
    Lemma ttrue_ren_subst : ren_subst_tm ttrue.
    Proof. slaw. Qed.
    Lemma tfalse_ren_subst : ren_subst_tm tfalse.
    Proof. slaw. Qed.
    Lemma tif_ren_subst C u v1 v2 : ren_subst_ty C -> ren_subst_tm u ->
      ren_subst_tm v1 -> ren_subst_tm v2 -> ren_subst_tm (tif C u v1 v2).
    Proof. slaw. Qed.
    Lemma TBool_dsubst_subst : dsubst_subst_ty TBool.
    Proof. slaw. Qed.
    Lemma ttrue_dsubst_subst : dsubst_subst_tm ttrue.
    Proof. slaw. Qed.
    Lemma tfalse_dsubst_subst : dsubst_subst_tm tfalse.
    Proof. slaw. Qed.
    Lemma tif_dsubst_subst C u v1 v2 : dsubst_subst_ty C -> dsubst_subst_tm u ->
      dsubst_subst_tm v1 -> dsubst_subst_tm v2 -> dsubst_subst_tm (tif C u v1 v2).
    Proof. slaw. Qed.
    Lemma TBool_subst_id : subst_id_ty TBool.
    Proof. slaw. Qed.
    Lemma ttrue_subst_id : subst_id_tm ttrue.
    Proof. slaw. Qed.
    Lemma tfalse_subst_id : subst_id_tm tfalse.
    Proof. slaw. Qed.
    Lemma tif_subst_id C u v1 v2 : subst_id_ty C -> subst_id_tm u -> subst_id_tm v1 ->
      subst_id_tm v2 -> subst_id_tm (tif C u v1 v2).
    Proof. slaw. Qed.

  Section Comp.
  Hypotheses (tm_subst_ren : forall t, subst_ren_tm t)
    (tm_ren_subst : forall t, ren_subst_tm t)
    (tm_dsubst_subst : forall t, dsubst_subst_tm t).

    Lemma TBool_subst_comp : subst_comp_ty TBool.
    Proof. slaw. Qed.
    Lemma ttrue_subst_comp : subst_comp_tm ttrue.
    Proof. slaw. Qed.
    Lemma tfalse_subst_comp : subst_comp_tm tfalse.
    Proof. slaw. Qed.
    Lemma tif_subst_comp C u v1 v2 : subst_comp_ty C -> subst_comp_tm u ->
      subst_comp_tm v1 -> subst_comp_tm v2 -> subst_comp_tm (tif C u v1 v2).
    Proof. slaw. Qed.
  End Comp.
  End Laws.

  Global Hint Resolve TBool_subst_ext ttrue_subst_ext tfalse_subst_ext
    tif_subst_ext TBool_subst_ren ttrue_subst_ren tfalse_subst_ren tif_subst_ren
    TBool_ren_subst ttrue_ren_subst tfalse_ren_subst tif_ren_subst
    TBool_dsubst_subst ttrue_dsubst_subst tfalse_dsubst_subst tif_dsubst_subst
    TBool_subst_id ttrue_subst_id tfalse_subst_id tif_subst_id TBool_subst_comp
    ttrue_subst_comp tfalse_subst_comp tif_subst_comp : feature_cases.
End BoolSubstLaws.
