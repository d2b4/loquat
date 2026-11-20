(** Kan composition as a former of the feature pilot: composition
    [com A r r' a t b], whose type [A] and tube [t] bind a dimension
    variable, the empty system [abort] and the split [tsplit a t b u]
    of a system over two cofibrations; their clauses of the base's
    operations, and their cases of its laws.

    Source: Written here, following C5's [Syntax.v] and [SyntaxLaws.v]
    (CartesianTarget), whose constructors, clauses and laws these are,
    and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.7
    (Kan operation, p. 441). Part (p4) of the reuse plan, version (ii):
    one module type per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export Base.

Module Type KanSyntax (Import I : Interval) (Import B : Base I).
  Parameter Inline com : ty -> dim -> dim -> cof -> tm -> tm -> tm.
  Parameter Inline abort : tm.
  Parameter Inline tsplit : cof -> tm -> cof -> tm -> tm.
  Parameter Inline tm_dsubst_com : forall sigma A r r' a t b,
    tm_dsubst sigma (com A r r' a t b)
    = com (ty_dsubst (dup sigma) A) (dsubst sigma r) (dsubst sigma r')
        (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
  Parameter Inline tm_dsubst_abort : forall sigma, tm_dsubst sigma abort = abort.
  Parameter Inline tm_dsubst_tsplit : forall sigma a t b u,
    tm_dsubst sigma (tsplit a t b u)
    = tsplit (csubst sigma a) (tm_dsubst sigma t) (csubst sigma b)
        (tm_dsubst sigma u).
  Parameter Inline tm_ren_com : forall xi A r r' a t b,
    tm_ren xi (com A r r' a t b)
    = com (ty_ren xi A) r r' a (tm_ren xi t) (tm_ren xi b).
  Parameter Inline tm_ren_abort : forall xi, tm_ren xi abort = abort.
  Parameter Inline tm_ren_tsplit : forall xi a t b u,
    tm_ren xi (tsplit a t b u) = tsplit a (tm_ren xi t) b (tm_ren xi u).
End KanSyntax.

Module KanLaws (Import I : Interval) (Import B : Base I) (Import K : KanSyntax I B)
    (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite tm_dsubst_com tm_dsubst_abort tm_dsubst_tsplit tm_ren_com
    tm_ren_abort tm_ren_tsplit : feature_eqs.

  Lemma com_dsubst_ext A r r' a t b : dsubst_ext_ty A -> dsubst_ext_tm t ->
    dsubst_ext_tm b -> dsubst_ext_tm (com A r r' a t b).
  Proof. law. Qed.
  Lemma com_dsubst_id A r r' a t b : dsubst_ext_ty A -> dsubst_ext_tm t ->
    dsubst_id_ty A -> dsubst_id_tm t -> dsubst_id_tm b ->
    dsubst_id_tm (com A r r' a t b).
  Proof. law. Qed.
  Lemma com_dsubst_comp A r r' a t b : dsubst_ext_ty A -> dsubst_ext_tm t ->
    dsubst_comp_ty A -> dsubst_comp_tm t -> dsubst_comp_tm b ->
    dsubst_comp_tm (com A r r' a t b).
  Proof. law. Qed.
  Lemma com_ren_ext A r r' a t b : ren_ext_ty A -> ren_ext_tm t -> ren_ext_tm b ->
    ren_ext_tm (com A r r' a t b).
  Proof. law. Qed.
  Lemma com_ren_comp A r r' a t b : ren_comp_ty A -> ren_comp_tm t ->
    ren_comp_tm b -> ren_comp_tm (com A r r' a t b).
  Proof. law. Qed.
  Lemma com_dsubst_ren A r r' a t b : dsubst_ren_ty A -> dsubst_ren_tm t ->
    dsubst_ren_tm b -> dsubst_ren_tm (com A r r' a t b).
  Proof. law. Qed.

  Lemma abort_dsubst_ext : dsubst_ext_tm abort.
  Proof. law. Qed.
  Lemma abort_dsubst_id : dsubst_id_tm abort.
  Proof. law. Qed.
  Lemma abort_dsubst_comp : dsubst_comp_tm abort.
  Proof. law. Qed.
  Lemma abort_ren_ext : ren_ext_tm abort.
  Proof. law. Qed.
  Lemma abort_ren_comp : ren_comp_tm abort.
  Proof. law. Qed.
  Lemma abort_dsubst_ren : dsubst_ren_tm abort.
  Proof. law. Qed.

  Lemma tsplit_dsubst_ext a t b u : dsubst_ext_tm t -> dsubst_ext_tm u ->
    dsubst_ext_tm (tsplit a t b u).
  Proof. law. Qed.
  Lemma tsplit_dsubst_id a t b u : dsubst_id_tm t -> dsubst_id_tm u ->
    dsubst_id_tm (tsplit a t b u).
  Proof. law. Qed.
  Lemma tsplit_dsubst_comp a t b u : dsubst_comp_tm t -> dsubst_comp_tm u ->
    dsubst_comp_tm (tsplit a t b u).
  Proof. law. Qed.
  Lemma tsplit_ren_ext a t b u : ren_ext_tm t -> ren_ext_tm u ->
    ren_ext_tm (tsplit a t b u).
  Proof. law. Qed.
  Lemma tsplit_ren_comp a t b u : ren_comp_tm t -> ren_comp_tm u ->
    ren_comp_tm (tsplit a t b u).
  Proof. law. Qed.
  Lemma tsplit_dsubst_ren a t b u : dsubst_ren_tm t -> dsubst_ren_tm u ->
    dsubst_ren_tm (tsplit a t b u).
  Proof. law. Qed.

  Global Hint Resolve com_dsubst_ext com_dsubst_id com_dsubst_comp com_ren_ext
    com_ren_comp com_dsubst_ren abort_dsubst_ext abort_dsubst_id
    abort_dsubst_comp abort_ren_ext abort_ren_comp abort_dsubst_ren
    tsplit_dsubst_ext tsplit_dsubst_id tsplit_dsubst_comp tsplit_ren_ext
    tsplit_ren_comp tsplit_dsubst_ren : feature_cases.
End KanLaws.
