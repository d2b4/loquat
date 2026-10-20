(** Unification of a conjunction of equations between dimension terms:
    either the equations entail [0 = 1], or they have a most general
    unifier, a substitution that each of them entails pointwise and
    that satisfies them all.

    Source: Written here: since dimension terms are constants and
    variables only, unification eliminates one variable per equation.
    The cofibrations and their rules follow Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.4.

    System: CartesianInterval. Layer: algorithms.
    Dependencies: CartesianInterval.Normal, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Export Normal.
Import ListNotations.

(** * The algorithm *)

Definition dim_eqb (r s : dim) : bool :=
  match r, s with
  | d0, d0 | d1, d1 => true
  | dvar n, dvar m => Nat.eqb n m
  | _, _ => false
  end.

Lemma dim_eqb_spec r s : dim_eqb r s = true <-> r = s.
Proof.
  destruct r, s; simpl; split; try congruence.
  - intros H; apply Nat.eqb_eq in H; now subst.
  - intros [=->]; apply Nat.eqb_refl.
Qed.

(** The substitution of [t] for index [n]. *)
Definition dassign (n : nat) (t : dim) (m : nat) : dim :=
  if Nat.eqb m n then t else dvar m.

(** Compose [theta] with the substitution of [t] for [n]. *)
Definition assign (theta : nat -> dim) (n : nat) (t : dim) : nat -> dim :=
  fun k => dsubst (dassign n t) (theta k).

Fixpoint solve (theta : nat -> dim) (C : list eqn) : option (nat -> dim) :=
  match C with
  | [] => Some theta
  | (r, s) :: C =>
      let r' := dsubst theta r in
      let s' := dsubst theta s in
      if dim_eqb r' s' then solve theta C else
      match r', s' with
      | dvar n, _ => solve (assign theta n s') C
      | _, dvar n => solve (assign theta n r') C
      | _, _ => None
      end
  end.

(** * The equations entail the unifier *)

Section Derivation.

Variable Gamma : list cof.

Definition entails_unifier (theta : nat -> dim) : Prop :=
  forall k, entails Gamma (ceq (dvar k) (theta k)).

Lemma entails_unifier_dim theta r :
  entails_unifier theta -> entails Gamma (ceq r (dsubst theta r)).
Proof. intros H; destruct r; simpl; [apply E_refl | apply E_refl | apply H]. Qed.

Lemma entails_unifier_assign theta n t :
  entails_unifier theta -> entails Gamma (ceq (dvar n) t) ->
  entails_unifier (assign theta n t).
Proof.
  intros H Hn k; unfold assign; specialize (H k).
  destruct (theta k) as [| |m]; simpl; [exact H | exact H|].
  unfold dassign; destruct (Nat.eqb m n) eqn:En; [|exact H].
  apply Nat.eqb_eq in En; subst m.
  apply (dim_conv_trans _ _ (dvar n)); [exact H | exact Hn].
Qed.

Lemma solve_entails C theta :
  (forall e, In e C -> entails Gamma (eqc e)) -> entails_unifier theta ->
  match solve theta C with
  | None => entails Gamma cbot
  | Some theta' => entails_unifier theta'
  end.
Proof.
  revert theta; induction C as [|[r s] C IH]; intros theta HC Ht; simpl; [exact Ht|].
  assert (Hrs : entails Gamma (ceq (dsubst theta r) (dsubst theta s))).
  { apply (dim_conv_trans _ _ r); [apply dim_conv_sym, entails_unifier_dim, Ht|].
    apply (dim_conv_trans _ _ s); [apply (HC (r, s)); now left|].
    apply entails_unifier_dim, Ht. }
  assert (HC' : forall e, In e C -> entails Gamma (eqc e))
    by (intros e He; apply HC; now right).
  destruct (dim_eqb _ _) eqn:Eq; [now apply IH|].
  destruct (dsubst theta r) as [| |n], (dsubst theta s) as [| |m];
    try discriminate Eq;
    try (apply IH; [exact HC'|]; apply entails_unifier_assign; [exact Ht|];
         first [exact Hrs | apply dim_conv_sym, Hrs]).
  - exact Hrs.
  - apply dim_conv_sym, Hrs.
Qed.

End Derivation.

(** * The unifier satisfies the equations *)

Definition idempotent (theta : nat -> dim) : Prop :=
  forall k, dsubst theta (theta k) = theta k.

Definition unifies (theta : nat -> dim) (C : list eqn) : Prop :=
  forall e, In e C -> dsubst theta (fst e) = dsubst theta (snd e).

(** [theta'] is an instance of [theta]. *)
Definition extends (theta' theta : nat -> dim) : Prop :=
  forall k, theta' k = dsubst theta' (theta k).

Lemma extends_dim theta' theta r :
  extends theta' theta -> dsubst theta' r = dsubst theta' (dsubst theta r).
Proof. intros H; destruct r; simpl; auto. Qed.

Lemma extends_trans theta'' theta' theta :
  extends theta'' theta' -> extends theta' theta -> extends theta'' theta.
Proof.
  intros H2 H1 k; rewrite H2, H1, dsubst_comp.
  apply dsubst_ext; intros j; symmetry; apply H2.
Qed.

Lemma idempotent_dim theta r :
  idempotent theta -> dsubst theta (dsubst theta r) = dsubst theta r.
Proof. intros H; destruct r; simpl; auto. Qed.

(** Eliminating a variable fixed by an idempotent substitution keeps it
    idempotent. *)
Lemma assign_props theta n t :
  idempotent theta -> theta n = dvar n -> dsubst theta t = t -> t <> dvar n ->
  idempotent (assign theta n t) /\ extends (assign theta n t) theta
  /\ dsubst (assign theta n t) (dvar n) = t
  /\ dsubst (assign theta n t) t = t.
Proof.
  intros Hi Hn Ht Htn.
  assert (HA : dsubst (dassign n t) t = t).
  { destruct t as [| |m]; simpl; auto; unfold dassign.
    destruct (Nat.eqb m n) eqn:E; [apply Nat.eqb_eq in E; congruence | auto]. }
  assert (Hcomp : forall u, dsubst theta u = u ->
            dsubst (assign theta n t) u = dsubst (dassign n t) u).
  { intros u Hu; destruct u; simpl in *; auto; unfold assign; now rewrite Hu. }
  assert (Hfix : forall u, dsubst theta u = u ->
            dsubst (assign theta n t) (dsubst (dassign n t) u)
            = dsubst (dassign n t) u).
  { intros u Hu; destruct u as [| |m]; simpl; auto; unfold dassign.
    destruct (Nat.eqb m n) eqn:E.
    - rewrite Hcomp; [exact HA | exact Ht].
    - rewrite Hcomp; [simpl; unfold dassign; now rewrite E | exact Hu]. }
  repeat split.
  - intros k; unfold assign at 2; apply Hfix, Hi.
  - intros k; unfold assign at 1; rewrite Hcomp; [reflexivity | apply Hi].
  - simpl; unfold assign; rewrite Hn; simpl; unfold dassign; now rewrite Nat.eqb_refl.
  - rewrite Hcomp; [exact HA | exact Ht].
Qed.

Lemma solve_unifies C theta theta' :
  idempotent theta -> solve theta C = Some theta' ->
  idempotent theta' /\ unifies theta' C /\ extends theta' theta.
Proof.
  revert theta; induction C as [|[r s] C IH]; intros theta Hi; simpl.
  - intros [=<-]; split; [exact Hi|].
    split; [intros e [] | intros k; symmetry; apply Hi].
  - assert (Hstep : forall theta1, idempotent theta1 -> extends theta1 theta ->
              dsubst theta1 (dsubst theta r) = dsubst theta1 (dsubst theta s) ->
              solve theta1 C = Some theta' ->
              idempotent theta' /\ unifies theta' ((r, s) :: C)
              /\ extends theta' theta).
    { intros theta1 Hi1 He1 Hu1 Hs.
      destruct (IH theta1 Hi1 Hs) as (Hi' & Hu' & He').
      split; [exact Hi'|]; split; [| exact (extends_trans _ _ _ He' He1)].
      intros e [<- | Hin]; [simpl | now apply Hu'].
      rewrite (extends_dim _ _ r He'), (extends_dim _ _ s He').
      rewrite (extends_dim _ _ r He1), (extends_dim _ _ s He1), Hu1.
      reflexivity. }
    assert (Hr := idempotent_dim theta r Hi).
    assert (Hs := idempotent_dim theta s Hi).
    destruct (dim_eqb _ _) eqn:Eq.
    + apply dim_eqb_spec in Eq; apply Hstep; auto.
      * intros k; symmetry; apply Hi.
      * now rewrite Eq.
    + intros Hsol.
      destruct (dsubst theta r) as [| |n], (dsubst theta s) as [| |m];
        try discriminate Eq; try discriminate Hsol.
      (* The five cases that eliminate a variable [k] for a term [t]. *)
      all: match goal with
        | Hsol : solve (assign ?th ?k ?t) _ = Some _,
          Eq : dim_eqb _ _ = false |- _ =>
            assert (Hneq : t <> dvar k)
              by (intros E; rewrite E in Eq; simpl in Eq;
                  rewrite Nat.eqb_refl in Eq; discriminate);
            destruct (assign_props th k t Hi ltac:(assumption)
                        ltac:(assumption) Hneq) as (Hi1 & He1 & Hn1 & Ht1);
            apply (Hstep _ Hi1 He1); [now rewrite Hn1, Ht1 | exact Hsol]
        end.
Qed.
