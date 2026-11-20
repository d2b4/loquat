(** Π as a former of the feature pilot: [TPi A B], whose codomain binds
    a term variable, [lam t], whose body binds one, and [app t u]; their
    clauses of the base's operations, and their cases of its laws.

    Source: Written here, following C5's [Syntax.v] and [SyntaxLaws.v]
    (CartesianTarget), whose constructors, clauses and laws these are,
    and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §2.9 (Π types, p. 445).
    Part (p4) of the reuse plan, version (ii): one module type per
    former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export Base.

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
