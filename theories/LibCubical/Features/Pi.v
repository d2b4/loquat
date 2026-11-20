(** Π as a former of the feature pilot: [TPi A B], whose codomain binds
    a term variable, [lam t], whose body binds one, and [app t u]; their
    clauses of the base's operations, and their cases of its laws.

    Source: Written here, following C5's [Syntax.v], [SyntaxLaws.v] and
    [SubstLaws.v] (CartesianTarget), whose constructors, clauses and laws
    these are, and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.9 (Π
    types, p. 445). Part (p4) of the reuse plan, version (ii): one module
    type per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export BaseLaws.

Module Type PiSyntax (Import I : Interval) (Import B : Base I).
  Parameter Inline TPi : ty -> ty -> ty.
  Parameter Inline lam : tm -> tm.
  Parameter Inline app : tm -> tm -> tm.
  Parameter Inline ty_dsubst_TPi : forall sigma A B0,
    ty_dsubst sigma (TPi A B0) = TPi (ty_dsubst sigma A) (ty_dsubst sigma B0).
  Parameter Inline tm_dsubst_lam : forall sigma t,
    tm_dsubst sigma (lam t) = lam (tm_dsubst sigma t).
  Parameter Inline tm_dsubst_app : forall sigma t u,
    tm_dsubst sigma (app t u) = app (tm_dsubst sigma t) (tm_dsubst sigma u).
  Parameter Inline ty_ren_TPi : forall xi A B0,
    ty_ren xi (TPi A B0) = TPi (ty_ren xi A) (ty_ren (up_ren xi) B0).
  Parameter Inline tm_ren_lam : forall xi t,
    tm_ren xi (lam t) = lam (tm_ren (up_ren xi) t).
  Parameter Inline tm_ren_app : forall xi t u,
    tm_ren xi (app t u) = app (tm_ren xi t) (tm_ren xi u).
  Parameter Inline ty_subst_TPi : forall tau A B0,
    ty_subst tau (TPi A B0) = TPi (ty_subst tau A) (ty_subst (up tau) B0).
  Parameter Inline tm_subst_lam : forall tau t,
    tm_subst tau (lam t) = lam (tm_subst (up tau) t).
  Parameter Inline tm_subst_app : forall tau t u,
    tm_subst tau (app t u) = app (tm_subst tau t) (tm_subst tau u).
End PiSyntax.

Module PiLaws (Import I : Interval) (Import B : Base I)
    (Import F : PiSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite ty_dsubst_TPi tm_dsubst_lam tm_dsubst_app ty_ren_TPi
    tm_ren_lam tm_ren_app : feature_eqs.

  Lemma TPi_dsubst_ext A B0 :
    dsubst_ext_ty A -> dsubst_ext_ty B0 -> dsubst_ext_ty (TPi A B0).
  Proof. law. Qed.
  Lemma TPi_dsubst_id A B0 :
    dsubst_id_ty A -> dsubst_id_ty B0 -> dsubst_id_ty (TPi A B0).
  Proof. law. Qed.
  Lemma TPi_dsubst_comp A B0 :
    dsubst_comp_ty A -> dsubst_comp_ty B0 -> dsubst_comp_ty (TPi A B0).
  Proof. law. Qed.
  Lemma TPi_ren_ext A B0 :
    ren_ext_ty A -> ren_ext_ty B0 -> ren_ext_ty (TPi A B0).
  Proof. law. Qed.
  Lemma TPi_ren_comp A B0 :
    ren_ext_ty B0 -> ren_comp_ty A -> ren_comp_ty B0 -> ren_comp_ty (TPi A B0).
  Proof. law. Qed.
  Lemma TPi_dsubst_ren A B0 :
    dsubst_ren_ty A -> dsubst_ren_ty B0 -> dsubst_ren_ty (TPi A B0).
  Proof. law. Qed.

  Lemma lam_dsubst_ext t : dsubst_ext_tm t -> dsubst_ext_tm (lam t).
  Proof. law. Qed.
  Lemma lam_dsubst_id t : dsubst_id_tm t -> dsubst_id_tm (lam t).
  Proof. law. Qed.
  Lemma lam_dsubst_comp t : dsubst_comp_tm t -> dsubst_comp_tm (lam t).
  Proof. law. Qed.
  Lemma lam_ren_ext t : ren_ext_tm t -> ren_ext_tm (lam t).
  Proof. law. Qed.
  Lemma lam_ren_comp t : ren_ext_tm t -> ren_comp_tm t -> ren_comp_tm (lam t).
  Proof. law. Qed.
  Lemma lam_dsubst_ren t : dsubst_ren_tm t -> dsubst_ren_tm (lam t).
  Proof. law. Qed.

  Lemma app_dsubst_ext t u :
    dsubst_ext_tm t -> dsubst_ext_tm u -> dsubst_ext_tm (app t u).
  Proof. law. Qed.
  Lemma app_dsubst_id t u :
    dsubst_id_tm t -> dsubst_id_tm u -> dsubst_id_tm (app t u).
  Proof. law. Qed.
  Lemma app_dsubst_comp t u :
    dsubst_comp_tm t -> dsubst_comp_tm u -> dsubst_comp_tm (app t u).
  Proof. law. Qed.
  Lemma app_ren_ext t u : ren_ext_tm t -> ren_ext_tm u -> ren_ext_tm (app t u).
  Proof. law. Qed.
  Lemma app_ren_comp t u :
    ren_comp_tm t -> ren_comp_tm u -> ren_comp_tm (app t u).
  Proof. law. Qed.
  Lemma app_dsubst_ren t u :
    dsubst_ren_tm t -> dsubst_ren_tm u -> dsubst_ren_tm (app t u).
  Proof. law. Qed.

  Global Hint Resolve TPi_dsubst_ext TPi_dsubst_id TPi_dsubst_comp TPi_ren_ext
    TPi_ren_comp TPi_dsubst_ren lam_dsubst_ext lam_dsubst_id lam_dsubst_comp
    lam_ren_ext lam_ren_comp lam_dsubst_ren app_dsubst_ext app_dsubst_id
    app_dsubst_comp app_ren_ext app_ren_comp app_dsubst_ren : feature_cases.
End PiLaws.

(** Its cases of the laws of the substitution of terms. The laws after
    extensionality take as section hypotheses those that a product has
    proved of every term before them. *)
Module PiSubstLaws (Import I : Interval) (Import B : Base I)
    (Import F : PiSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite ty_dsubst_TPi tm_dsubst_lam tm_dsubst_app ty_ren_TPi
    tm_ren_lam tm_ren_app ty_subst_TPi tm_subst_lam
    tm_subst_app : feature_eqs.

  Lemma TPi_subst_ext A B0 : subst_ext_ty A -> subst_ext_ty B0 ->
    subst_ext_ty (TPi A B0).
  Proof. slaw. Qed.
  Lemma lam_subst_ext t : subst_ext_tm t -> subst_ext_tm (lam t).
  Proof. slaw. Qed.
  Lemma app_subst_ext t u : subst_ext_tm t -> subst_ext_tm u ->
    subst_ext_tm (app t u).
  Proof. slaw. Qed.

  Section Laws.
  Hypotheses (ty_subst_ext : forall A, subst_ext_ty A)
    (tm_subst_ext : forall t, subst_ext_tm t) (tm_ren_ext : forall t, ren_ext_tm t)
    (tm_ren_comp : forall t, ren_comp_tm t) (tm_dsubst_ext : forall t, dsubst_ext_tm t)
    (tm_dsubst_comp : forall t, dsubst_comp_tm t)
    (tm_dsubst_ren : forall t, dsubst_ren_tm t).

    Lemma TPi_subst_ren A B0 : subst_ren_ty A -> subst_ren_ty B0 ->
      subst_ren_ty (TPi A B0).
    Proof. slaw. Qed.
    Lemma lam_subst_ren t : subst_ren_tm t -> subst_ren_tm (lam t).
    Proof. slaw. Qed.
    Lemma app_subst_ren t u : subst_ren_tm t -> subst_ren_tm u ->
      subst_ren_tm (app t u).
    Proof. slaw. Qed.
    Lemma TPi_ren_subst A B0 : ren_subst_ty A -> ren_subst_ty B0 ->
      ren_subst_ty (TPi A B0).
    Proof. slaw. Qed.
    Lemma lam_ren_subst t : ren_subst_tm t -> ren_subst_tm (lam t).
    Proof. slaw. Qed.
    Lemma app_ren_subst t u : ren_subst_tm t -> ren_subst_tm u ->
      ren_subst_tm (app t u).
    Proof. slaw. Qed.
    Lemma TPi_dsubst_subst A B0 : dsubst_subst_ty A -> dsubst_subst_ty B0 ->
      dsubst_subst_ty (TPi A B0).
    Proof. slaw. Qed.
    Lemma lam_dsubst_subst t : dsubst_subst_tm t -> dsubst_subst_tm (lam t).
    Proof. slaw. Qed.
    Lemma app_dsubst_subst t u : dsubst_subst_tm t -> dsubst_subst_tm u ->
      dsubst_subst_tm (app t u).
    Proof. slaw. Qed.
    Lemma TPi_subst_id A B0 : subst_id_ty A -> subst_id_ty B0 -> subst_id_ty (TPi A B0).
    Proof. slaw. Qed.
    Lemma lam_subst_id t : subst_id_tm t -> subst_id_tm (lam t).
    Proof. slaw. Qed.
    Lemma app_subst_id t u : subst_id_tm t -> subst_id_tm u -> subst_id_tm (app t u).
    Proof. slaw. Qed.

  Section Comp.
  Hypotheses (tm_subst_ren : forall t, subst_ren_tm t)
    (tm_ren_subst : forall t, ren_subst_tm t)
    (tm_dsubst_subst : forall t, dsubst_subst_tm t).

    Lemma TPi_subst_comp A B0 : subst_comp_ty A -> subst_comp_ty B0 ->
      subst_comp_ty (TPi A B0).
    Proof. slaw. Qed.
    Lemma lam_subst_comp t : subst_comp_tm t -> subst_comp_tm (lam t).
    Proof. slaw. Qed.
    Lemma app_subst_comp t u : subst_comp_tm t -> subst_comp_tm u ->
      subst_comp_tm (app t u).
    Proof. slaw. Qed.
  End Comp.
  End Laws.

  Global Hint Resolve TPi_subst_ext lam_subst_ext app_subst_ext TPi_subst_ren
    lam_subst_ren app_subst_ren TPi_ren_subst lam_ren_subst app_ren_subst
    TPi_dsubst_subst lam_dsubst_subst app_dsubst_subst TPi_subst_id lam_subst_id
    app_subst_id TPi_subst_comp lam_subst_comp app_subst_comp : feature_cases.
End PiSubstLaws.
