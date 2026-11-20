(** The base of the feature pilot's syntax: the sorts of types and
    terms, the term variables, and the six operations every former
    gives a clause of, the substitution of dimension terms, the renaming
    of term variables and the substitution of terms on each sort, with
    the lifting of a substitution of terms under a term binder and
    under a dimension binder; the laws of those operations as
    predicates on one type or term, which each former's cases prove and
    a product's induction assembles; the cases of the variables; and
    the operations the typing rules read, derived from the base: the
    single substitutions, the shift by a dimension, and a variable's
    type in a context. A
    product's syntax is a closed inductive type, and its rows of these
    module types give its constructors and their clauses.

    Source: Written here, following C5's [Syntax.v], [SyntaxLaws.v]
    and [SubstLaws.v] (CartesianTarget), whose operations and laws these
    are, and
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
  Parameter Inline ty_subst : (nat -> tm) -> ty -> ty.
  Parameter Inline tm_subst : (nat -> tm) -> tm -> tm.
  Parameter Inline tm_subst_var : forall tau n, tm_subst tau (var n) = tau n.
  (** A substitution of terms lifted under a term binder and under a
      dimension binder. *)
  Definition up (tau : nat -> tm) (n : nat) : tm :=
    match n with 0 => var 0 | S m => tm_ren S (tau m) end.
  Definition dlift (tau : nat -> tm) (n : nat) : tm := tm_dsubst dshift (tau n).
End Base.

(** * Operations derived from the base

    The typing rules' single substitutions of a term and of a dimension
    term for index 0, the shift of types, terms and contexts past a
    dimension binder, and [in_ctx Γ n A], variable [n] of type [A] in
    [Γ], weakened past the entries after it. *)
Module BaseDefs (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I).
  Definition scons (u : tm) (tau : nat -> tm) (n : nat) : tm :=
    match n with 0 => u | S m => tau m end.
  Definition ty_subst1 (u : tm) (C : ty) : ty := ty_subst (scons u var) C.
  Definition tm_subst1 (u : tm) (t : tm) : tm := tm_subst (scons u var) t.
  Definition ty_dsubst1 (r : dim) (A : ty) : ty := ty_dsubst (dscons r dvar) A.
  Definition tm_dsubst1 (r : dim) (t : tm) : tm := tm_dsubst (dscons r dvar) t.
  Definition ty_dshift (A : ty) : ty := ty_dsubst dshift A.
  Definition tm_dshift (t : tm) : tm := tm_dsubst dshift t.
  Definition dshift_ctx (Gamma : list ty) : list ty := List.map ty_dshift Gamma.
  Inductive in_ctx : list ty -> nat -> ty -> Prop :=
  | in_here Gamma A : in_ctx (A :: Gamma) 0 (ty_ren S A)
  | in_there Gamma A B n :
      in_ctx Gamma n A -> in_ctx (B :: Gamma) (S n) (ty_ren S A).
End BaseDefs.

Module Type BaseDefsT (I : Interval) (D : IntervalDefsT I) (B : Base I).
  Include BaseDefs I D B.
End BaseDefsT.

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

  Definition subst_ext_ty A := forall tau rho,
    (forall n, tau n = rho n) -> ty_subst tau A = ty_subst rho A.
  Definition subst_ext_tm t := forall tau rho,
    (forall n, tau n = rho n) -> tm_subst tau t = tm_subst rho t.
  Definition subst_ren_ty A := forall tau xi,
    ty_subst tau (ty_ren xi A) = ty_subst (fun n => tau (xi n)) A.
  Definition subst_ren_tm t := forall tau xi,
    tm_subst tau (tm_ren xi t) = tm_subst (fun n => tau (xi n)) t.
  Definition ren_subst_ty A := forall xi tau,
    ty_ren xi (ty_subst tau A) = ty_subst (fun n => tm_ren xi (tau n)) A.
  Definition ren_subst_tm t := forall xi tau,
    tm_ren xi (tm_subst tau t) = tm_subst (fun n => tm_ren xi (tau n)) t.
  Definition dsubst_subst_ty A := forall sigma tau,
    ty_dsubst sigma (ty_subst tau A)
    = ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst sigma A).
  Definition dsubst_subst_tm t := forall sigma tau,
    tm_dsubst sigma (tm_subst tau t)
    = tm_subst (fun n => tm_dsubst sigma (tau n)) (tm_dsubst sigma t).
  Definition subst_id_ty A := ty_subst var A = A.
  Definition subst_id_tm t := tm_subst var t = t.
  Definition subst_comp_ty A := forall tau rho,
    ty_subst tau (ty_subst rho A) = ty_subst (fun n => tm_subst tau (rho n)) A.
  Definition subst_comp_tm t := forall tau rho,
    tm_subst tau (tm_subst rho t) = tm_subst (fun n => tm_subst tau (rho n)) t.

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

  (** The lifted substitutions, pointwise: how each law meets a binder.
      The laws they take hold of every term; a product has proved them
      before it takes these. *)
  Lemma up_ext tau rho : (forall n, tau n = rho n) -> forall n, up tau n = up rho n.
  Proof. intros E [|n]; simpl; now rewrite ?E. Qed.
  Lemma dlift_ext tau rho :
    (forall n, tau n = rho n) -> forall n, dlift tau n = dlift rho n.
  Proof. intros E n; unfold dlift; now rewrite E. Qed.
  Lemma up_up_ren tau xi n : up tau (up_ren xi n) = up (fun n => tau (xi n)) n.
  Proof. now destruct n. Qed.
  Lemma dlift_ren tau xi n : dlift tau (xi n) = dlift (fun n => tau (xi n)) n.
  Proof. reflexivity. Qed.
  Lemma ren_up : (forall t, ren_ext_tm t) -> (forall t, ren_comp_tm t) ->
    forall xi tau n, tm_ren (up_ren xi) (up tau n) = up (fun n => tm_ren xi (tau n)) n.
  Proof.
    intros He Hc xi tau [|n]; simpl; [now rewrite tm_ren_var |].
    rewrite !Hc; now apply He.
  Qed.
  Lemma ren_dlift : (forall t, dsubst_ren_tm t) ->
    forall xi tau n, tm_ren xi (dlift tau n) = dlift (fun n => tm_ren xi (tau n)) n.
  Proof. intros Hd xi tau n; unfold dlift; now rewrite Hd. Qed.
  Lemma dsubst_up : (forall t, dsubst_ren_tm t) ->
    forall sigma tau n, tm_dsubst sigma (up tau n) = up (fun n => tm_dsubst sigma (tau n)) n.
  Proof. intros Hd sigma tau [|n]; simpl; [apply tm_dsubst_var | apply Hd]. Qed.
  Lemma dsubst_dlift : (forall t, dsubst_ext_tm t) -> (forall t, dsubst_comp_tm t) ->
    forall sigma tau n,
    tm_dsubst (dup sigma) (dlift tau n) = dlift (fun n => tm_dsubst sigma (tau n)) n.
  Proof.
    intros He Hc sigma tau n; unfold dlift; rewrite !Hc; apply He; intros m.
    apply dup_shift.
  Qed.
  Lemma up_id n : up var n = var n.
  Proof. destruct n; simpl; [reflexivity | apply tm_ren_var]. Qed.
  Lemma dlift_id n : dlift var n = var n.
  Proof. apply tm_dsubst_var. Qed.
  Lemma subst_up : (forall t, subst_ren_tm t) -> (forall t, ren_subst_tm t) ->
    forall tau rho n,
    tm_subst (up tau) (up rho n) = up (fun n => tm_subst tau (rho n)) n.
  Proof.
    intros Hsr Hrs tau rho [|n]; simpl; [now rewrite tm_subst_var |].
    rewrite Hsr, Hrs; reflexivity.
  Qed.
  Lemma subst_dlift : (forall t, dsubst_subst_tm t) ->
    forall tau rho n,
    tm_subst (dlift tau) (dlift rho n) = dlift (fun n => tm_subst tau (rho n)) n.
  Proof. intros Hds tau rho n; unfold dlift; now rewrite Hds. Qed.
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

(** A case of a law of the substitution of terms: rewrite with the
    clauses, then each argument by its hypothesis, directly or, under a
    binder, after the extensionality law at a pointwise equation that
    the hints of [feature_slaws] prove. *)
Create HintDb feature_slaws.

Ltac slaw_ext :=
  match goal with
  | H : forall _ _, (forall _, _ = _) -> ?F _ ?x = ?F _ ?x |- ?F _ ?x = ?F _ ?x => apply H
  | H : forall _, _ |- _ => apply H
  end.

Ltac slaw :=
  intros;
  repeat match goal with H : _ |- _ => progress hnf in H end;
  hnf; intros; autorewrite with feature_eqs; cbv beta; f_equal; auto;
  try match goal with IH : _ = ?x |- _ = ?x => rewrite <- IH at 2 end;
  try match goal with IH : forall _ _, _ = _ |- _ => rewrite IH end;
  slaw_ext; intros; cbv beta; eauto with feature_slaws.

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
  Global Hint Resolve up_ext dlift_ext up_up_ren dlift_ren ren_up ren_dlift
    dsubst_up dsubst_dlift up_id dlift_id subst_up subst_dlift : feature_slaws.
End LawHints.

(** * The cases of the variables *)

Module BaseLaws (Import I : Interval) (Import B : Base I)
    (Import P : BasePredsT I B).
  Module Import H := LawHints I B P.
  Local Hint Rewrite tm_dsubst_var tm_ren_var tm_subst_var : feature_eqs.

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

  (** A variable's cases of the laws of the substitution of terms hold
      once the clauses have been rewritten. *)
  Ltac vlaw := intros; hnf; intros; autorewrite with feature_eqs; cbv beta; auto.

  Lemma var_subst_ext n : subst_ext_tm (var n).
  Proof. vlaw. Qed.
  Lemma var_subst_ren n : subst_ren_tm (var n).
  Proof. vlaw. Qed.
  Lemma var_ren_subst n : ren_subst_tm (var n).
  Proof. vlaw. Qed.
  Lemma var_dsubst_subst n : dsubst_subst_tm (var n).
  Proof. vlaw. Qed.
  Lemma var_subst_id n : subst_id_tm (var n).
  Proof. vlaw. Qed.
  Lemma var_subst_comp n : subst_comp_tm (var n).
  Proof. vlaw. Qed.

  Global Hint Resolve var_dsubst_ext var_dsubst_id var_dsubst_comp var_ren_ext
    var_ren_comp var_dsubst_ren var_subst_ext var_subst_ren var_ren_subst
    var_dsubst_subst var_subst_id var_subst_comp : feature_cases.
End BaseLaws.
