(** The resource properties of the multiplicative linear λ-calculus:
    a well-typed term uses each available variable exactly once and no
    other, and so every reduction step shrinks a closed term, which
    bounds the length of every reduction sequence by the term's size.

    Source: Written here. Exact usage is the reading of the typing rules
    in Walker, Substructural Type Systems, in Pierce (ed.), Advanced
    Topics in Types and Programming Languages, 2005, chapter 1; the
    size bound is the λ-calculus form of the observation that cut
    elimination in multiplicative linear logic shrinks proofs (Girard,
    Linear Logic, TCS 50, 1987).

    System: Linear. Layer: semantic metatheory.
    Dependencies: Linear.Syntax, Linear.Sigma, Linear.Typing,
    Linear.Contexts, Linear.Substitution, Linear.Safety, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.Linear Require Import
  Syntax Sigma Typing Contexts Substitution Safety.
Import ListNotations.

(** * Usage *)

(** The number of occurrences of variable [x] in [t]. *)
Fixpoint occ (x : nat) (t : tm) : nat :=
  match t with
  | var y => if x =? y then 1 else 0
  | lam _ t => occ (S x) t
  | app t u | letu t u | pair t u => occ x t + occ x u
  | unit => 0
  | letp t u => occ x t + occ (S (S x)) u
  end.

(** [avail G x] is 1 when [x] is available in [G], and 0 otherwise. *)
Definition avail (G : ctx) (x : nat) : nat :=
  match nth_error G x with
  | Some (Some _) => 1
  | _ => 0
  end.

Lemma avail_S a G z : avail (a :: G) (S z) = avail G z.
Proof. reflexivity. Qed.

Lemma avail_all_none G z : all_none G -> avail G z = 0.
Proof.
  intros H. revert z. induction H; intros [|z]; [reflexivity | reflexivity
    | reflexivity | rewrite avail_S; auto].
Qed.

Lemma avail_sole G y A z :
  sole G y A -> avail G z = if z =? y then 1 else 0.
Proof.
  intros H. revert z.
  induction H; intros [|z]; [reflexivity | | reflexivity |];
    rewrite avail_S; simpl; auto using avail_all_none.
Qed.

Lemma avail_split G G1 G2 z :
  split G G1 G2 -> avail G z = avail G1 z + avail G2 z.
Proof.
  intros H. revert z. induction H; intros [|z]; try reflexivity;
    rewrite !avail_S; auto.
Qed.

(** Every available variable occurs exactly once, and no other. *)
Theorem usage G t A : has_type G t A -> forall z, occ z t = avail G z.
Proof.
  induction 1; intros z; simpl;
    repeat match goal with
    | Hs : split _ _ _ |- _ => rewrite (avail_split _ _ _ z Hs); clear Hs
    end; auto.
  - symmetry. eapply avail_sole; eauto.
  - symmetry. now apply avail_all_none.
Qed.

(** * Size *)

Fixpoint size (t : tm) : nat :=
  match t with
  | var _ | unit => 1
  | lam _ t => S (size t)
  | app t u | letu t u | pair t u | letp t u => S (size t + size u)
  end.

Lemma size_ren t : forall xi, size (ren xi t) = size t.
Proof. induction t; intros xi; simpl; auto. Qed.

(** Substitution at [k] adds [size v - 1] for each occurrence of [k]. *)
Lemma size_subst_at t : forall k v,
  size (subst (subst_at k v) t) + occ k t = size t + occ k t * size v.
Proof.
  induction t; intros k v; simpl.
  - unfold subst_at. destruct (Nat.compare_spec n k) as [-> | H | H].
    + rewrite Nat.eqb_refl. simpl. lia.
    + replace (k =? n) with false by (symmetry; apply Nat.eqb_neq; lia).
      simpl. lia.
    + replace (k =? n) with false by (symmetry; apply Nat.eqb_neq; lia).
      simpl. lia.
  - rewrite (subst_ext _ _ _ (up_subst_at k v)).
    specialize (IHt (S k) (ren S v)). rewrite size_ren in IHt. lia.
  - specialize (IHt1 k v). specialize (IHt2 k v). nia.
  - lia.
  - specialize (IHt1 k v). specialize (IHt2 k v). nia.
  - specialize (IHt1 k v). specialize (IHt2 k v). nia.
  - rewrite (subst_ext _ _ _ (up_up_subst_at k v)).
    specialize (IHt1 k v). specialize (IHt2 (S (S k)) (ren S (ren S v))).
    rewrite !size_ren in IHt2. nia.
Qed.

(** Substituting for a variable used once. *)
Lemma size_subst_once t k v :
  occ k t = 1 -> size (subst (subst_at k v) t) + 1 = size t + size v.
Proof. intros H. pose proof (size_subst_at t k v). lia. Qed.

(** * Each step shrinks a closed term *)

Theorem step_size t t' A :
  has_type [] t A -> step t t' -> size t' < size t.
Proof.
  intros Ht Hs. revert A Ht.
  induction Hs; intros T Ht; inversion Ht; subst;
    repeat match goal with
    | Hsp : split [] _ _ |- _ => inversion Hsp; subst; clear Hsp
    end; simpl; try (specialize (IHHs _ ltac:(eassumption)); lia).
  - (* S_beta *)
    match goal with H : has_type _ (lam _ _) _ |- _ => inversion H; subst end.
    unfold subst1. rewrite <- (subst_ext _ _ _ (subst_at_0 v)).
    pose proof (size_subst_once t 0 v
                  ltac:(erewrite usage by eassumption; reflexivity)).
    lia.
  - (* S_letu_unit *)
    lia.
  - (* S_letp_pair *)
    match goal with H : has_type _ (pair _ _) _ |- _ => inversion H; subst end.
    repeat match goal with
    | Hsp : split [] _ _ |- _ => inversion Hsp; subst; clear Hsp
    end.
    rewrite subst2_twice.
    match goal with Hu : has_type [Some _; Some ?A] u _ |- _ =>
      assert (Hu1 : has_type [Some A] (subst (subst_at 0 (ren S w)) u) T)
    end.
    { eapply typing_subst;
        [eassumption | constructor | apply typing_weaken; eassumption |].
      repeat constructor. }
    pose proof (size_subst_once u 0 (ren S w)
                  ltac:(erewrite usage by eassumption; reflexivity)) as H1.
    pose proof (size_subst_once _ 0 v
                  ltac:(erewrite usage by eassumption; reflexivity)) as H2.
    rewrite size_ren in H1. simpl in *. lia.
Qed.

(** * Reduction sequences are bounded by size *)

(** [stepn n t t']: [t] reaches [t'] in exactly [n] steps. *)
Inductive stepn : nat -> tm -> tm -> Prop :=
| sn_refl t : stepn 0 t t
| sn_step n t t' t'' : step t t' -> stepn n t' t'' -> stepn (S n) t t''.

Theorem steps_bound n t t' A :
  has_type [] t A -> stepn n t t' -> n + size t' <= size t.
Proof.
  intros Ht Hn. revert Ht. induction Hn; intros Ht; [lia |].
  pose proof (step_size _ _ _ Ht H).
  specialize (IHHn (preservation _ _ _ Ht H)). lia.
Qed.
