(** The universes as a former of the feature pilot: [TU l], the
    elements [TEl a] of a code, the code [cU l j] of a lower universe
    and the lift [clift a] of a code to the next level; their clauses of
    the base's operations, and their cases of its laws.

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

Module Type UnivSyntax (Import I : Interval) (Import B : Base I).
  Parameter Inline TU : nat -> ty.
  Parameter Inline TEl : tm -> ty.
  Parameter Inline cU : nat -> nat -> tm.
  Parameter Inline clift : tm -> tm.
  Parameter Inline ty_dsubst_TU : forall sigma l,
    ty_dsubst sigma (TU l) = TU l.
  Parameter Inline ty_dsubst_TEl : forall sigma a,
    ty_dsubst sigma (TEl a) = TEl (tm_dsubst sigma a).
  Parameter Inline tm_dsubst_cU : forall sigma l j,
    tm_dsubst sigma (cU l j) = cU l j.
  Parameter Inline tm_dsubst_clift : forall sigma a,
    tm_dsubst sigma (clift a) = clift (tm_dsubst sigma a).
  Parameter Inline ty_ren_TU : forall xi l,
    ty_ren xi (TU l) = TU l.
  Parameter Inline ty_ren_TEl : forall xi a,
    ty_ren xi (TEl a) = TEl (tm_ren xi a).
  Parameter Inline tm_ren_cU : forall xi l j,
    tm_ren xi (cU l j) = cU l j.
  Parameter Inline tm_ren_clift : forall xi a,
    tm_ren xi (clift a) = clift (tm_ren xi a).
End UnivSyntax.

Module UnivLaws (Import I : Interval) (Import B : Base I)
    (Import F : UnivSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite ty_dsubst_TU ty_dsubst_TEl tm_dsubst_cU tm_dsubst_clift
    ty_ren_TU ty_ren_TEl tm_ren_cU tm_ren_clift : feature_eqs.

  Lemma TU_dsubst_ext l : dsubst_ext_ty (TU l).
  Proof. law. Qed.
  Lemma TU_dsubst_id l : dsubst_id_ty (TU l).
  Proof. law. Qed.
  Lemma TU_dsubst_comp l : dsubst_comp_ty (TU l).
  Proof. law. Qed.
  Lemma TU_ren_ext l : ren_ext_ty (TU l).
  Proof. law. Qed.
  Lemma TU_ren_comp l : ren_comp_ty (TU l).
  Proof. law. Qed.
  Lemma TU_dsubst_ren l : dsubst_ren_ty (TU l).
  Proof. law. Qed.

  Lemma TEl_dsubst_ext a : dsubst_ext_tm a -> dsubst_ext_ty (TEl a).
  Proof. law. Qed.
  Lemma TEl_dsubst_id a : dsubst_id_tm a -> dsubst_id_ty (TEl a).
  Proof. law. Qed.
  Lemma TEl_dsubst_comp a : dsubst_comp_tm a -> dsubst_comp_ty (TEl a).
  Proof. law. Qed.
  Lemma TEl_ren_ext a : ren_ext_tm a -> ren_ext_ty (TEl a).
  Proof. law. Qed.
  Lemma TEl_ren_comp a : ren_comp_tm a -> ren_comp_ty (TEl a).
  Proof. law. Qed.
  Lemma TEl_dsubst_ren a : dsubst_ren_tm a -> dsubst_ren_ty (TEl a).
  Proof. law. Qed.

  Lemma cU_dsubst_ext l j : dsubst_ext_tm (cU l j).
  Proof. law. Qed.
  Lemma cU_dsubst_id l j : dsubst_id_tm (cU l j).
  Proof. law. Qed.
  Lemma cU_dsubst_comp l j : dsubst_comp_tm (cU l j).
  Proof. law. Qed.
  Lemma cU_ren_ext l j : ren_ext_tm (cU l j).
  Proof. law. Qed.
  Lemma cU_ren_comp l j : ren_comp_tm (cU l j).
  Proof. law. Qed.
  Lemma cU_dsubst_ren l j : dsubst_ren_tm (cU l j).
  Proof. law. Qed.

  Lemma clift_dsubst_ext a : dsubst_ext_tm a -> dsubst_ext_tm (clift a).
  Proof. law. Qed.
  Lemma clift_dsubst_id a : dsubst_id_tm a -> dsubst_id_tm (clift a).
  Proof. law. Qed.
  Lemma clift_dsubst_comp a : dsubst_comp_tm a -> dsubst_comp_tm (clift a).
  Proof. law. Qed.
  Lemma clift_ren_ext a : ren_ext_tm a -> ren_ext_tm (clift a).
  Proof. law. Qed.
  Lemma clift_ren_comp a : ren_comp_tm a -> ren_comp_tm (clift a).
  Proof. law. Qed.
  Lemma clift_dsubst_ren a : dsubst_ren_tm a -> dsubst_ren_tm (clift a).
  Proof. law. Qed.

  Global Hint Resolve TU_dsubst_ext TU_dsubst_id TU_dsubst_comp TU_ren_ext
    TU_ren_comp TU_dsubst_ren TEl_dsubst_ext TEl_dsubst_id TEl_dsubst_comp
    TEl_ren_ext TEl_ren_comp TEl_dsubst_ren cU_dsubst_ext cU_dsubst_id
    cU_dsubst_comp cU_ren_ext cU_ren_comp cU_dsubst_ren clift_dsubst_ext
    clift_dsubst_id clift_dsubst_comp clift_ren_ext clift_ren_comp
    clift_dsubst_ren : feature_cases.
End UnivLaws.
