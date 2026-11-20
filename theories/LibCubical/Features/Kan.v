(** Kan composition as a former of the feature pilot: composition
    [com A r r' a t b], whose type [A] and tube [t] bind a dimension
    variable, the empty system [abort] and the split [tsplit a t b u]
    of a system over two cofibrations; their clauses of the base's
    operations, and their cases of its laws; and coercion and filling,
    derived from composition.

    Source: Written here, following C5's [Syntax.v], [SyntaxLaws.v] and
    [SubstLaws.v] (CartesianTarget), whose constructors, clauses and laws
    these are, and Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.7 (Kan
    operation, p. 441). Part (p4) of the reuse plan, version (ii): one
    module type per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export BaseLaws.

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
  Parameter Inline tm_subst_com : forall tau A r r' a t b,
    tm_subst tau (com A r r' a t b) = com (ty_subst (dlift tau) A) r r' a (tm_subst (dlift tau) t) (tm_subst tau b).
  Parameter Inline tm_subst_abort : forall tau,
    tm_subst tau abort = abort.
  Parameter Inline tm_subst_tsplit : forall tau a t b u,
    tm_subst tau (tsplit a t b u) = tsplit a (tm_subst tau t) b (tm_subst tau u).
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

(** Its cases of the laws of the substitution of terms. The laws after
    extensionality take as section hypotheses those that a product has
    proved of every term before them. *)
Module KanSubstLaws (Import I : Interval) (Import B : Base I)
    (Import F : KanSyntax I B) (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite tm_dsubst_com tm_dsubst_abort tm_dsubst_tsplit
    tm_ren_com tm_ren_abort tm_ren_tsplit tm_subst_com
    tm_subst_abort tm_subst_tsplit : feature_eqs.

  Lemma com_subst_ext A r r' a t b : subst_ext_ty A -> subst_ext_tm t ->
    subst_ext_tm b -> subst_ext_tm (com A r r' a t b).
  Proof. slaw. Qed.
  Lemma abort_subst_ext : subst_ext_tm abort.
  Proof. slaw. Qed.
  Lemma tsplit_subst_ext a t b u : subst_ext_tm t -> subst_ext_tm u ->
    subst_ext_tm (tsplit a t b u).
  Proof. slaw. Qed.

  Section Laws.
  Hypotheses (ty_subst_ext : forall A, subst_ext_ty A)
    (tm_subst_ext : forall t, subst_ext_tm t) (tm_ren_ext : forall t, ren_ext_tm t)
    (tm_ren_comp : forall t, ren_comp_tm t) (tm_dsubst_ext : forall t, dsubst_ext_tm t)
    (tm_dsubst_comp : forall t, dsubst_comp_tm t)
    (tm_dsubst_ren : forall t, dsubst_ren_tm t).

    Lemma com_subst_ren A r r' a t b : subst_ren_ty A -> subst_ren_tm t ->
      subst_ren_tm b -> subst_ren_tm (com A r r' a t b).
    Proof. slaw. Qed.
    Lemma abort_subst_ren : subst_ren_tm abort.
    Proof. slaw. Qed.
    Lemma tsplit_subst_ren a t b u : subst_ren_tm t -> subst_ren_tm u ->
      subst_ren_tm (tsplit a t b u).
    Proof. slaw. Qed.
    Lemma com_ren_subst A r r' a t b : ren_subst_ty A -> ren_subst_tm t ->
      ren_subst_tm b -> ren_subst_tm (com A r r' a t b).
    Proof. slaw. Qed.
    Lemma abort_ren_subst : ren_subst_tm abort.
    Proof. slaw. Qed.
    Lemma tsplit_ren_subst a t b u : ren_subst_tm t -> ren_subst_tm u ->
      ren_subst_tm (tsplit a t b u).
    Proof. slaw. Qed.
    Lemma com_dsubst_subst A r r' a t b : dsubst_subst_ty A -> dsubst_subst_tm t ->
      dsubst_subst_tm b -> dsubst_subst_tm (com A r r' a t b).
    Proof. slaw. Qed.
    Lemma abort_dsubst_subst : dsubst_subst_tm abort.
    Proof. slaw. Qed.
    Lemma tsplit_dsubst_subst a t b u : dsubst_subst_tm t -> dsubst_subst_tm u ->
      dsubst_subst_tm (tsplit a t b u).
    Proof. slaw. Qed.
    Lemma com_subst_id A r r' a t b : subst_id_ty A -> subst_id_tm t -> subst_id_tm b ->
      subst_id_tm (com A r r' a t b).
    Proof. slaw. Qed.
    Lemma abort_subst_id : subst_id_tm abort.
    Proof. slaw. Qed.
    Lemma tsplit_subst_id a t b u : subst_id_tm t -> subst_id_tm u ->
      subst_id_tm (tsplit a t b u).
    Proof. slaw. Qed.

  Section Comp.
  Hypotheses (tm_subst_ren : forall t, subst_ren_tm t)
    (tm_ren_subst : forall t, ren_subst_tm t)
    (tm_dsubst_subst : forall t, dsubst_subst_tm t).

    Lemma com_subst_comp A r r' a t b : subst_comp_ty A -> subst_comp_tm t ->
      subst_comp_tm b -> subst_comp_tm (com A r r' a t b).
    Proof. slaw. Qed.
    Lemma abort_subst_comp : subst_comp_tm abort.
    Proof. slaw. Qed.
    Lemma tsplit_subst_comp a t b u : subst_comp_tm t -> subst_comp_tm u ->
      subst_comp_tm (tsplit a t b u).
    Proof. slaw. Qed.
  End Comp.
  End Laws.

  Global Hint Resolve com_subst_ext abort_subst_ext tsplit_subst_ext
    com_subst_ren abort_subst_ren tsplit_subst_ren com_ren_subst abort_ren_subst
    tsplit_ren_subst com_dsubst_subst abort_dsubst_subst tsplit_dsubst_subst
    com_subst_id abort_subst_id tsplit_subst_id com_subst_comp abort_subst_comp
    tsplit_subst_comp : feature_cases.
End KanSubstLaws.

(** * Coercion and filling

    Coercion along a line of types, the composition with an empty tube
    (the paper's §2.7, p. 444), and filling, the composition from [r]
    to a fresh dimension variable, index 0, past which the line, the
    tube and the base are weakened (p. 442). *)
Module KanDefs (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import K : KanSyntax I B).
  Definition coe (A : ty) (r r' : dim) (b : tm) : tm := com A r r' cbot abort b.
  Definition fill (A : ty) (r : dim) (a : cof) (t b : tm) : tm :=
    com (ty_dsubst (dup dshift) A) (dshift_dim r) (dvar 0) (cshift a)
      (tm_dsubst (dup dshift) t) (tm_dsubst dshift b).
End KanDefs.

Module Type KanDefsT (I : Interval) (D : IntervalDefsT I) (B : Base I)
    (K : KanSyntax I B).
  Include KanDefs I D B K.
End KanDefsT.
