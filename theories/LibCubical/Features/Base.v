(** The base of the feature pilot's syntax: the sorts of types and
    terms, the term variables, and the four operations every former
    gives a clause of, the substitution of dimension terms and the
    renaming of term variables on each sort; the laws of those
    operations as predicates on one type or term, which each former's
    cases prove and a product's induction assembles; and the cases of
    the variables. A product's syntax is a closed inductive type, and
    its rows of these module types give its constructors and their
    clauses.

    Source: Written here, following C5's [Syntax.v] and [SyntaxLaws.v]
    (CartesianTarget), whose operations and laws these are, and
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution and its composition law, p. 436). Part (p4)
    of the reuse plan, version (ii): one module type per former.

    System: LibCubical. Layer: syntax.

    License: MIT. *)

From Loquat.LibRen Require Export Renamings.
From Loquat.LibCubical.Features Require Export Interval.

Module Type Base (Import I : Interval).
  Parameter Inline ty tm : Type.
  Parameter Inline var : nat -> tm.
  Parameter Inline ty_dsubst : (nat -> dim) -> ty -> ty.
  Parameter Inline tm_dsubst : (nat -> dim) -> tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline tm_dsubst_var : forall sigma n, tm_dsubst sigma (var n) = var n.
  Parameter Inline tm_ren_var : forall xi n, tm_ren xi (var n) = var (xi n).
End Base.

(** * The laws, one predicate per law and sort *)

Module BasePreds (Import I : Interval) (Import B : Base I).
  Definition dsubst_ext_ty A := forall sigma tau,
    (forall n, sigma n = tau n) -> ty_dsubst sigma A = ty_dsubst tau A.
  Definition dsubst_ext_tm t := forall sigma tau,
    (forall n, sigma n = tau n) -> tm_dsubst sigma t = tm_dsubst tau t.
  Definition dsubst_id_ty A := ty_dsubst dvar A = A.
  Definition dsubst_id_tm t := tm_dsubst dvar t = t.
  Definition dsubst_comp_ty A := forall sigma tau,
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst (fun n => dsubst sigma (tau n)) A.
  Definition dsubst_comp_tm t := forall sigma tau,
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst (fun n => dsubst sigma (tau n)) t.
  Definition ren_ext_ty A := forall xi zeta,
    (forall n, xi n = zeta n) -> ty_ren xi A = ty_ren zeta A.
  Definition ren_ext_tm t := forall xi zeta,
    (forall n, xi n = zeta n) -> tm_ren xi t = tm_ren zeta t.
  Definition ren_comp_ty A := forall xi zeta,
    ty_ren xi (ty_ren zeta A) = ty_ren (fun n => xi (zeta n)) A.
  Definition ren_comp_tm t := forall xi zeta,
    tm_ren xi (tm_ren zeta t) = tm_ren (fun n => xi (zeta n)) t.
  Definition dsubst_ren_ty A := forall sigma xi,
    ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A).
  Definition dsubst_ren_tm t := forall sigma xi,
    tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t).

  (** The identity and composition laws at a substitution equal to the
      identity or to a composite pointwise, as binders need them. *)
  Lemma ty_dsubst_id_at A : dsubst_ext_ty A -> dsubst_id_ty A ->
    forall sigma, (forall n, sigma n = dvar n) -> ty_dsubst sigma A = A.
  Proof. intros He Hi sigma H; rewrite (He _ _ H); exact Hi. Qed.
  Lemma tm_dsubst_id_at t : dsubst_ext_tm t -> dsubst_id_tm t ->
    forall sigma, (forall n, sigma n = dvar n) -> tm_dsubst sigma t = t.
  Proof. intros He Hi sigma H; rewrite (He _ _ H); exact Hi. Qed.
  Lemma ty_dsubst_comp_at A : dsubst_ext_ty A -> dsubst_comp_ty A ->
    forall sigma tau rho, (forall n, dsubst sigma (tau n) = rho n) ->
    ty_dsubst sigma (ty_dsubst tau A) = ty_dsubst rho A.
  Proof. intros He Hc sigma tau rho H; rewrite Hc; exact (He _ _ H). Qed.
  Lemma tm_dsubst_comp_at t : dsubst_ext_tm t -> dsubst_comp_tm t ->
    forall sigma tau rho, (forall n, dsubst sigma (tau n) = rho n) ->
    tm_dsubst sigma (tm_dsubst tau t) = tm_dsubst rho t.
  Proof. intros He Hc sigma tau rho H; rewrite Hc; exact (He _ _ H). Qed.
  Lemma ty_ren_comp_at A : ren_ext_ty A -> ren_comp_ty A ->
    forall xi zeta rho, (forall n, xi (zeta n) = rho n) ->
    ty_ren xi (ty_ren zeta A) = ty_ren rho A.
  Proof. intros He Hc xi zeta rho H; rewrite Hc; exact (He _ _ H). Qed.
  Lemma tm_ren_comp_at t : ren_ext_tm t -> ren_comp_tm t ->
    forall xi zeta rho, (forall n, xi (zeta n) = rho n) ->
    tm_ren xi (tm_ren zeta t) = tm_ren rho t.
  Proof. intros He Hc xi zeta rho H; rewrite Hc; exact (He _ _ H). Qed.
End BasePreds.

Module Type BasePredsT (I : Interval) (B : Base I).
  Include BasePreds I B.
End BasePredsT.

(** Unfold the predicates of the hypotheses and the goal, rewrite with
    the clauses of the hint database [feature_eqs], and close what
    congruence leaves with the hypotheses and the hints of
    [feature_laws]. A former's laws register both locally; its cases go
    into [feature_cases], from which a product's induction takes them. *)
Create HintDb feature_eqs.
Create HintDb feature_laws.
Create HintDb feature_cases.

Ltac law :=
  intros;
  repeat match goal with H : _ |- _ => progress hnf in H end;
  hnf; intros; autorewrite with feature_eqs; f_equal;
  eauto with feature_laws.

(** The hints [law] closes a case with: the interval's laws, the
    laws of lifting a renaming, and the laws above at a pointwise
    identity or composite. A former's laws apply this functor in their
    own body, so that the hints hold there. *)
Module LawHints (Import I : Interval) (Import B : Base I)
    (Import P : BasePredsT I B).
  Global Hint Resolve dsubst_ext dup_ext csubst_ext dsubst_id dup_id csubst_id
    dsubst_comp dup_comp csubst_comp up_ren_ext up_ren_ren
    ty_dsubst_id_at tm_dsubst_id_at ty_dsubst_comp_at tm_dsubst_comp_at
    ty_ren_comp_at tm_ren_comp_at : feature_laws.
End LawHints.

(** * The cases of the variables *)

Module BaseLaws (Import I : Interval) (Import B : Base I)
    (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite tm_dsubst_var tm_ren_var : feature_eqs.

  Lemma var_dsubst_ext n : dsubst_ext_tm (var n).
  Proof. law. Qed.
  Lemma var_dsubst_id n : dsubst_id_tm (var n).
  Proof. law. Qed.
  Lemma var_dsubst_comp n : dsubst_comp_tm (var n).
  Proof. law. Qed.
  Lemma var_ren_ext n : ren_ext_tm (var n).
  Proof. law. Qed.
  Lemma var_ren_comp n : ren_comp_tm (var n).
  Proof. law. Qed.
  Lemma var_dsubst_ren n : dsubst_ren_tm (var n).
  Proof. law. Qed.

  Global Hint Resolve var_dsubst_ext var_dsubst_id var_dsubst_comp var_ren_ext
    var_ren_comp var_dsubst_ren : feature_cases.
End BaseLaws.
