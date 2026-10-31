(** An order on C2-Plain's readings in which the out-of-fuel reading
    [RBot] is least, and the monotonicity in it of renaming, reflection
    and [unglue] off the cofibration.

    Source: Written here, following C2's FuelOrder.v (CartesianGlue)
    for the fragment's readings, after Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §3.2 (p. 21), whose partial evaluation, defined
    by its graph, the fuel of Evaluation.v approximates. As in C2,
    environments and stages are compared pointwise, since readings hold
    Coq functions and no function extensionality is assumed.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.Domain, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue_Plain Require Export Domain.
Import ListNotations.

(** * The order *)

(** [rle a b]: [b] is [a] with some of its [RBot] readings defined,
    and stages compared pointwise. *)
Fixpoint rle (a b : rd) {struct a} : Prop :=
  match a with
  | RBot => True
  | RNf t => b = RNf t
  | RNe A rho delta e =>
      match b with
      | RNe A' rho' delta' e' =>
          A = A' /\ (forall i, delta i = delta' i) /\ e = e' /\
          forall k sigma, rle (rho k sigma) (rho' k sigma)
      | _ => False
      end
  | RGlue a1 => match b with RGlue b1 => rle a1 b1 | _ => False end
  end.

Definition vle (v v' : val) : Prop := forall sigma, rle (v sigma) (v' sigma).
Definition env_le (rho rho' : nat -> val) : Prop := forall k, vle (rho k) (rho' k).

Lemma rle_refl a : rle a a.
Proof. induction a; simpl; auto. Qed.

Lemma vle_refl v : vle v v.
Proof. intros sigma; apply rle_refl. Qed.

Lemma env_le_refl rho : env_le rho rho.
Proof. intros k; apply vle_refl. Qed.

Lemma vle_shift tau v v' : vle v v' -> vle (vshift tau v) (vshift tau v').
Proof. intros H sigma; apply H. Qed.

Lemma env_le_venv tau rho rho' : env_le rho rho' -> env_le (venv tau rho) (venv tau rho').
Proof. intros H k sigma; apply H. Qed.

Lemma env_le_econs v v' rho rho' :
  vle v v' -> env_le rho rho' -> env_le (econs v rho) (econs v' rho').
Proof. intros Hv H [|k]; simpl; auto. Qed.

Lemma rle_ren xi a b : rle a b -> rle (rd_ren xi a) (rd_ren xi b).
Proof.
  revert b; induction a as [t | A rho IH delta e | a IH |]; intros b' Hle; simpl in *.
  - subst; reflexivity.
  - destruct b'; try contradiction; destruct Hle as (-> & Hd & -> & Hle); simpl; auto.
  - destruct b'; try contradiction; simpl; auto.
  - exact I.
Qed.

Lemma env_le_renv xi rho rho' : env_le rho rho' -> env_le (renv xi rho) (renv xi rho').
Proof. intros H k sigma; apply rle_ren, H. Qed.

Lemma rle_reflect A rho rho' delta delta' e :
  env_le rho rho' -> seq delta delta' ->
  rle (rreflect A rho delta e) (rreflect A rho' delta' e).
Proof.
  intros H Hd; induction A; simpl; auto.
  rewrite (csubst_ext _ _ c Hd); destruct (decide _ _); simpl; auto.
Qed.

Lemma vle_reflect A rho rho' delta delta' e :
  env_le rho rho' -> seq delta delta' ->
  vle (vreflect A rho delta e) (vreflect A rho' delta' e).
Proof.
  intros H Hd sigma; apply rle_reflect;
    [apply env_le_venv, H | exact (dcomp_seq _ _ _ _ (seq_refl _) Hd)].
Qed.

Lemma rle_unglue a b : rle a b -> rle (vunglue a) (vunglue b).
Proof.
  destruct a; simpl; intros H; try (subst; simpl; reflexivity); auto.
  - destruct b; try contradiction; destruct H as (<- & Hd & <- & H).
    destruct t; simpl; auto; rewrite (csubst_ext _ _ c Hd); apply rle_reflect; assumption.
  - destruct b; try contradiction; exact H.
Qed.

Lemma rnfo_le a b x : rle a b -> rnfo a = Some x -> rnfo b = Some x.
Proof.
  destruct a; simpl; intros H E; try discriminate.
  - subst; exact E.
  - destruct b; try contradiction; exact E.
  - destruct b; try contradiction; exact E.
Qed.
