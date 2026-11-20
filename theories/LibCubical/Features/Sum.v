(** Binary sums as a former of the feature pilot: the type [TSum A B],
    the injections [tinl t] and [tinr t], which carry no summands, and
    [sumrec C l r s], whose motive [C] and branches [l] and [r] bind a
    term variable; their clauses of the base's operations, and their
    cases of its laws.

    Source: Written here, following C5's [Syntax.v], [SyntaxLaws.v] and
    [SubstLaws.v] (CartesianTarget), whose constructors, clauses and laws
    these are; C5's sums are D5's, with injections that carry no
    summands ([Syntax.v]'s header). Part (p4) of the reuse plan,
    version (ii): one module type per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export BaseLaws.

Module Type SumSyntax (Import I : Interval) (Import B : Base I).
  Parameter Inline TSum : ty -> ty -> ty.
  Parameter Inline tinl : tm -> tm.
  Parameter Inline tinr : tm -> tm.
  Parameter Inline sumrec : ty -> tm -> tm -> tm -> tm.
  Parameter Inline ty_dsubst_TSum : forall sigma A B0,
    ty_dsubst sigma (TSum A B0) = TSum (ty_dsubst sigma A) (ty_dsubst sigma B0).
  Parameter Inline tm_dsubst_tinl : forall sigma t,
    tm_dsubst sigma (tinl t) = tinl (tm_dsubst sigma t).
  Parameter Inline tm_dsubst_tinr : forall sigma t,
    tm_dsubst sigma (tinr t) = tinr (tm_dsubst sigma t).
  Parameter Inline tm_dsubst_sumrec : forall sigma C l r s,
    tm_dsubst sigma (sumrec C l r s)
    = sumrec (ty_dsubst sigma C) (tm_dsubst sigma l) (tm_dsubst sigma r)
        (tm_dsubst sigma s).
  Parameter Inline ty_ren_TSum : forall xi A B0,
    ty_ren xi (TSum A B0) = TSum (ty_ren xi A) (ty_ren xi B0).
  Parameter Inline tm_ren_tinl : forall xi t,
    tm_ren xi (tinl t) = tinl (tm_ren xi t).
  Parameter Inline tm_ren_tinr : forall xi t,
    tm_ren xi (tinr t) = tinr (tm_ren xi t).
  Parameter Inline tm_ren_sumrec : forall xi C l r s,
    tm_ren xi (sumrec C l r s)
    = sumrec (ty_ren (up_ren xi) C) (tm_ren (up_ren xi) l) (tm_ren (up_ren xi) r)
        (tm_ren xi s).
  Parameter Inline ty_subst_TSum : forall tau A B0,
    ty_subst tau (TSum A B0) = TSum (ty_subst tau A) (ty_subst tau B0).
  Parameter Inline tm_subst_tinl : forall tau t,
    tm_subst tau (tinl t) = tinl (tm_subst tau t).
  Parameter Inline tm_subst_tinr : forall tau t,
    tm_subst tau (tinr t) = tinr (tm_subst tau t).
  Parameter Inline tm_subst_sumrec : forall tau C l r s,
    tm_subst tau (sumrec C l r s)
    = sumrec (ty_subst (up tau) C) (tm_subst (up tau) l) (tm_subst (up tau) r)
        (tm_subst tau s).
End SumSyntax.

Module SumLaws (Import I : Interval) (Import B : Base I)
    (Import F : SumSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite ty_dsubst_TSum tm_dsubst_tinl tm_dsubst_tinr
    tm_dsubst_sumrec ty_ren_TSum tm_ren_tinl tm_ren_tinr tm_ren_sumrec
    : feature_eqs.

  Lemma TSum_dsubst_ext A B0 :
    dsubst_ext_ty A -> dsubst_ext_ty B0 -> dsubst_ext_ty (TSum A B0).
  Proof. law. Qed.
  Lemma TSum_dsubst_id A B0 :
    dsubst_id_ty A -> dsubst_id_ty B0 -> dsubst_id_ty (TSum A B0).
  Proof. law. Qed.
  Lemma TSum_dsubst_comp A B0 :
    dsubst_comp_ty A -> dsubst_comp_ty B0 -> dsubst_comp_ty (TSum A B0).
  Proof. law. Qed.
  Lemma TSum_ren_ext A B0 :
    ren_ext_ty A -> ren_ext_ty B0 -> ren_ext_ty (TSum A B0).
  Proof. law. Qed.
  Lemma TSum_ren_comp A B0 :
    ren_comp_ty A -> ren_comp_ty B0 -> ren_comp_ty (TSum A B0).
  Proof. law. Qed.
  Lemma TSum_dsubst_ren A B0 :
    dsubst_ren_ty A -> dsubst_ren_ty B0 -> dsubst_ren_ty (TSum A B0).
  Proof. law. Qed.

  Lemma tinl_dsubst_ext t : dsubst_ext_tm t -> dsubst_ext_tm (tinl t).
  Proof. law. Qed.
  Lemma tinl_dsubst_id t : dsubst_id_tm t -> dsubst_id_tm (tinl t).
  Proof. law. Qed.
  Lemma tinl_dsubst_comp t : dsubst_comp_tm t -> dsubst_comp_tm (tinl t).
  Proof. law. Qed.
  Lemma tinl_ren_ext t : ren_ext_tm t -> ren_ext_tm (tinl t).
  Proof. law. Qed.
  Lemma tinl_ren_comp t : ren_comp_tm t -> ren_comp_tm (tinl t).
  Proof. law. Qed.
  Lemma tinl_dsubst_ren t : dsubst_ren_tm t -> dsubst_ren_tm (tinl t).
  Proof. law. Qed.

  Lemma tinr_dsubst_ext t : dsubst_ext_tm t -> dsubst_ext_tm (tinr t).
  Proof. law. Qed.
  Lemma tinr_dsubst_id t : dsubst_id_tm t -> dsubst_id_tm (tinr t).
  Proof. law. Qed.
  Lemma tinr_dsubst_comp t : dsubst_comp_tm t -> dsubst_comp_tm (tinr t).
  Proof. law. Qed.
  Lemma tinr_ren_ext t : ren_ext_tm t -> ren_ext_tm (tinr t).
  Proof. law. Qed.
  Lemma tinr_ren_comp t : ren_comp_tm t -> ren_comp_tm (tinr t).
  Proof. law. Qed.
  Lemma tinr_dsubst_ren t : dsubst_ren_tm t -> dsubst_ren_tm (tinr t).
  Proof. law. Qed.

  Lemma sumrec_dsubst_ext C l r s :
    dsubst_ext_ty C -> dsubst_ext_tm l -> dsubst_ext_tm r ->
    dsubst_ext_tm s -> dsubst_ext_tm (sumrec C l r s).
  Proof. law. Qed.
  Lemma sumrec_dsubst_id C l r s :
    dsubst_id_ty C -> dsubst_id_tm l -> dsubst_id_tm r -> dsubst_id_tm s ->
    dsubst_id_tm (sumrec C l r s).
  Proof. law. Qed.
  Lemma sumrec_dsubst_comp C l r s :
    dsubst_comp_ty C -> dsubst_comp_tm l -> dsubst_comp_tm r ->
    dsubst_comp_tm s -> dsubst_comp_tm (sumrec C l r s).
  Proof. law. Qed.
  Lemma sumrec_ren_ext C l r s :
    ren_ext_ty C -> ren_ext_tm l -> ren_ext_tm r -> ren_ext_tm s ->
    ren_ext_tm (sumrec C l r s).
  Proof. law. Qed.
  Lemma sumrec_ren_comp C l r s :
    ren_ext_ty C -> ren_comp_ty C -> ren_ext_tm l -> ren_comp_tm l ->
    ren_ext_tm r -> ren_comp_tm r -> ren_comp_tm s ->
    ren_comp_tm (sumrec C l r s).
  Proof. law. Qed.
  Lemma sumrec_dsubst_ren C l r s :
    dsubst_ren_ty C -> dsubst_ren_tm l -> dsubst_ren_tm r ->
    dsubst_ren_tm s -> dsubst_ren_tm (sumrec C l r s).
  Proof. law. Qed.

  Global Hint Resolve TSum_dsubst_ext TSum_dsubst_id TSum_dsubst_comp
    TSum_ren_ext TSum_ren_comp TSum_dsubst_ren tinl_dsubst_ext
    tinl_dsubst_id tinl_dsubst_comp tinl_ren_ext tinl_ren_comp
    tinl_dsubst_ren tinr_dsubst_ext tinr_dsubst_id tinr_dsubst_comp
    tinr_ren_ext tinr_ren_comp tinr_dsubst_ren sumrec_dsubst_ext
    sumrec_dsubst_id sumrec_dsubst_comp sumrec_ren_ext sumrec_ren_comp
    sumrec_dsubst_ren : feature_cases.
End SumLaws.

(** Its cases of the laws of the substitution of terms. The laws after
    extensionality take as section hypotheses those that a product has
    proved of every term before them. *)
Module SumSubstLaws (Import I : Interval) (Import B : Base I)
    (Import F : SumSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite ty_dsubst_TSum tm_dsubst_tinl tm_dsubst_tinr
    tm_dsubst_sumrec ty_ren_TSum tm_ren_tinl tm_ren_tinr tm_ren_sumrec
    ty_subst_TSum tm_subst_tinl tm_subst_tinr tm_subst_sumrec : feature_eqs.

  Lemma TSum_subst_ext A B0 : subst_ext_ty A -> subst_ext_ty B0 ->
    subst_ext_ty (TSum A B0).
  Proof. slaw. Qed.
  Lemma tinl_subst_ext t : subst_ext_tm t -> subst_ext_tm (tinl t).
  Proof. slaw. Qed.
  Lemma tinr_subst_ext t : subst_ext_tm t -> subst_ext_tm (tinr t).
  Proof. slaw. Qed.
  Lemma sumrec_subst_ext C l r s : subst_ext_ty C -> subst_ext_tm l ->
    subst_ext_tm r -> subst_ext_tm s -> subst_ext_tm (sumrec C l r s).
  Proof. slaw. Qed.

  Section Laws.
  Hypotheses (ty_subst_ext : forall A, subst_ext_ty A)
    (tm_subst_ext : forall t, subst_ext_tm t) (tm_ren_ext : forall t, ren_ext_tm t)
    (tm_ren_comp : forall t, ren_comp_tm t) (tm_dsubst_ext : forall t, dsubst_ext_tm t)
    (tm_dsubst_comp : forall t, dsubst_comp_tm t)
    (tm_dsubst_ren : forall t, dsubst_ren_tm t).

    Lemma TSum_subst_ren A B0 : subst_ren_ty A -> subst_ren_ty B0 ->
      subst_ren_ty (TSum A B0).
    Proof. slaw. Qed.
    Lemma tinl_subst_ren t : subst_ren_tm t -> subst_ren_tm (tinl t).
    Proof. slaw. Qed.
    Lemma tinr_subst_ren t : subst_ren_tm t -> subst_ren_tm (tinr t).
    Proof. slaw. Qed.
    Lemma sumrec_subst_ren C l r s : subst_ren_ty C -> subst_ren_tm l ->
      subst_ren_tm r -> subst_ren_tm s -> subst_ren_tm (sumrec C l r s).
    Proof. slaw. Qed.
    Lemma TSum_ren_subst A B0 : ren_subst_ty A -> ren_subst_ty B0 ->
      ren_subst_ty (TSum A B0).
    Proof. slaw. Qed.
    Lemma tinl_ren_subst t : ren_subst_tm t -> ren_subst_tm (tinl t).
    Proof. slaw. Qed.
    Lemma tinr_ren_subst t : ren_subst_tm t -> ren_subst_tm (tinr t).
    Proof. slaw. Qed.
    Lemma sumrec_ren_subst C l r s : ren_subst_ty C -> ren_subst_tm l ->
      ren_subst_tm r -> ren_subst_tm s -> ren_subst_tm (sumrec C l r s).
    Proof. slaw. Qed.
    Lemma TSum_dsubst_subst A B0 : dsubst_subst_ty A -> dsubst_subst_ty B0 ->
      dsubst_subst_ty (TSum A B0).
    Proof. slaw. Qed.
    Lemma tinl_dsubst_subst t : dsubst_subst_tm t -> dsubst_subst_tm (tinl t).
    Proof. slaw. Qed.
    Lemma tinr_dsubst_subst t : dsubst_subst_tm t -> dsubst_subst_tm (tinr t).
    Proof. slaw. Qed.
    Lemma sumrec_dsubst_subst C l r s : dsubst_subst_ty C -> dsubst_subst_tm l ->
      dsubst_subst_tm r -> dsubst_subst_tm s -> dsubst_subst_tm (sumrec C l r s).
    Proof. slaw. Qed.
    Lemma TSum_subst_id A B0 : subst_id_ty A -> subst_id_ty B0 ->
      subst_id_ty (TSum A B0).
    Proof. slaw. Qed.
    Lemma tinl_subst_id t : subst_id_tm t -> subst_id_tm (tinl t).
    Proof. slaw. Qed.
    Lemma tinr_subst_id t : subst_id_tm t -> subst_id_tm (tinr t).
    Proof. slaw. Qed.
    Lemma sumrec_subst_id C l r s : subst_id_ty C -> subst_id_tm l ->
      subst_id_tm r -> subst_id_tm s -> subst_id_tm (sumrec C l r s).
    Proof. slaw. Qed.

  Section Comp.
  Hypotheses (tm_subst_ren : forall t, subst_ren_tm t)
    (tm_ren_subst : forall t, ren_subst_tm t)
    (tm_dsubst_subst : forall t, dsubst_subst_tm t).

    Lemma TSum_subst_comp A B0 : subst_comp_ty A -> subst_comp_ty B0 ->
      subst_comp_ty (TSum A B0).
    Proof. slaw. Qed.
    Lemma tinl_subst_comp t : subst_comp_tm t -> subst_comp_tm (tinl t).
    Proof. slaw. Qed.
    Lemma tinr_subst_comp t : subst_comp_tm t -> subst_comp_tm (tinr t).
    Proof. slaw. Qed.
    Lemma sumrec_subst_comp C l r s : subst_comp_ty C -> subst_comp_tm l ->
      subst_comp_tm r -> subst_comp_tm s -> subst_comp_tm (sumrec C l r s).
    Proof. slaw. Qed.
  End Comp.
  End Laws.

  Global Hint Resolve TSum_subst_ext tinl_subst_ext tinr_subst_ext
    sumrec_subst_ext TSum_subst_ren tinl_subst_ren tinr_subst_ren
    sumrec_subst_ren TSum_ren_subst tinl_ren_subst tinr_ren_subst
    sumrec_ren_subst TSum_dsubst_subst tinl_dsubst_subst tinr_dsubst_subst
    sumrec_dsubst_subst TSum_subst_id tinl_subst_id tinr_subst_id
    sumrec_subst_id TSum_subst_comp tinl_subst_comp tinr_subst_comp
    sumrec_subst_comp : feature_cases.
End SumSubstLaws.
