(** Readings of C1c that read pointwise equal stages alike: a relation
    [rrel] on readings whose closures and reflected neutrals hold
    environments that read pointwise equal stages alike, with the
    relations [vrel] and [erel] it induces on values and environments,
    partial equivalences contained in [req] and preserved by renaming,
    reflection, the projections and C1b's stuck composition at [bool].

    Source: Written here, following C1b's StageLaws.v (CartesianPaths),
    whose [vrel] and [erel] these restate, extended into closures: a
    value of C1c is a Coq function of stages that may hold closures, so
    reading equal stages alike is asked of the environments the
    closures hold too, which [req] compares only at one stage.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.EvalRen, CartesianPiSigma.SyntaxLaws,
    CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianPiSigma Require Export EvalRen.
From Loquat.CartesianPiSigma Require Import SyntaxLaws.

(** * The relations *)

(** [rrel a b]: [a] and [b] are the same reading, and the environments
    of their closures and neutrals read pointwise equal stages alike. *)
Fixpoint rrel (a b : rd) {struct a} : Prop :=
  match a with
  | RNf t => b = RNf t
  | RNe A rho delta e =>
      match b with
      | RNe A' rho' delta' e' =>
          A = A' /\ seq delta delta' /\ e = e' /\
          forall k sigma sigma', seq sigma sigma' -> rrel (rho k sigma) (rho' k sigma')
      | _ => False
      end
  | RLam t rho delta =>
      match b with
      | RLam t' rho' delta' =>
          t = t' /\ seq delta delta' /\
          forall k sigma sigma', seq sigma sigma' -> rrel (rho k sigma) (rho' k sigma')
      | _ => False
      end
  | RPair a1 a2 => match b with RPair b1 b2 => rrel a1 b1 /\ rrel a2 b2 | _ => False end
  | RPath f => match b with RPath g => forall r, rrel (f r) (g r) | _ => False end
  | RBot => b = RBot
  end.

Definition vrel (v w : val) : Prop :=
  forall sigma sigma', seq sigma sigma' -> rrel (v sigma) (w sigma').
Definition erel (rho rho' : nat -> val) : Prop := forall k, vrel (rho k) (rho' k).

(** * A partial equivalence within [req] *)

Lemma rrel_sym a b : rrel a b -> rrel b a.
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH |];
    intros b H; destruct b; simpl in *; try contradiction; try discriminate.
  - injection H as ->; reflexivity.
  - destruct H as (-> & Hd & -> & H); repeat split; [apply seq_sym, Hd |].
    intros k sigma sigma' Hs; apply IH, H, seq_sym, Hs.
  - destruct H as (-> & Hd & H); repeat split; [apply seq_sym, Hd |].
    intros k sigma sigma' Hs; apply IH, H, seq_sym, Hs.
  - destruct H; split; auto.
  - intros x; apply IH, H.
  - reflexivity.
Qed.

Lemma rrel_trans a b c : rrel a b -> rrel b c -> rrel a c.
Proof.
  revert b c;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH |];
    intros b c Hab Hbc; destruct b; simpl in *; try contradiction; try discriminate.
  - injection Hab as ->; exact Hbc.
  - destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & -> & H1), Hbc as (-> & Hd2 & -> & H2).
    repeat split; [intros i; now rewrite Hd1 |].
    intros k sigma sigma' Hs; apply (IH _ _ _ _ (H1 _ _ _ (seq_refl sigma)) (H2 _ _ _ Hs)).
  - destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & H1), Hbc as (-> & Hd2 & H2).
    repeat split; [intros i; now rewrite Hd1 |].
    intros k sigma sigma' Hs; apply (IH _ _ _ _ (H1 _ _ _ (seq_refl sigma)) (H2 _ _ _ Hs)).
  - destruct c; try contradiction; destruct Hab, Hbc; split; eauto.
  - destruct c; try contradiction; intros x; eauto.
  - subst; reflexivity.
Qed.

Lemma rrel_req a b : rrel a b -> req a b.
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH |];
    intros b H; destruct b; simpl in *; try contradiction; try discriminate.
  - injection H as ->; apply req_refl.
  - destruct H as (-> & Hd & -> & H); apply req_ne; [| exact Hd].
    intros k sigma; apply IH, H, seq_refl.
  - destruct H as (-> & Hd & H); apply req_lam; [| exact Hd].
    intros k sigma; apply IH, H, seq_refl.
  - destruct H; apply req_pair; auto.
  - apply req_path; intros x; apply IH, H.
  - apply req_refl.
Qed.

Lemma rrel_ren xi a b : rrel a b -> rrel (rd_ren xi a) (rd_ren xi b).
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH |];
    intros b H; destruct b; simpl in *; try contradiction; try discriminate.
  - injection H as ->; reflexivity.
  - destruct H as (-> & Hd & -> & H); repeat split; [exact Hd |].
    intros k sigma sigma' Hs; apply IH, H, Hs.
  - destruct H as (-> & Hd & H); repeat split; [exact Hd |].
    intros k sigma sigma' Hs; apply IH, H, Hs.
  - destruct H; split; auto.
  - intros x; apply IH, H.
  - reflexivity.
Qed.

Lemma rnfo_rrel a b : rrel a b -> rnfo a = rnfo b.
Proof. intros H; apply rnfo_req, rrel_req, H. Qed.

(** * Stages, values and environments *)

Lemma seq_dcomp2 sigma sigma' delta delta' :
  seq sigma sigma' -> seq delta delta' -> seq (dcomp sigma delta) (dcomp sigma' delta').
Proof. intros Hs Hd i; unfold dcomp; rewrite (Hd i); apply dsubst_ext, Hs. Qed.

Lemma vrel_shift v w sigma sigma' :
  vrel v w -> seq sigma sigma' -> vrel (vshift sigma v) (vshift sigma' w).
Proof. intros H Hs k k' Hk; apply H, seq_dcomp2; assumption. Qed.

Lemma erel_venv rho rho' sigma sigma' :
  erel rho rho' -> seq sigma sigma' -> erel (venv sigma rho) (venv sigma' rho').
Proof. intros H Hs k; apply vrel_shift; [apply H | exact Hs]. Qed.

Lemma erel_econs v v' rho rho' :
  vrel v v' -> erel rho rho' -> erel (econs v rho) (econs v' rho').
Proof. intros Hv H [| k]; simpl; auto. Qed.

Lemma erel_renv xi rho rho' : erel rho rho' -> erel (renv xi rho) (renv xi rho').
Proof. intros H k sigma sigma' Hs; apply rrel_ren, H, Hs. Qed.

Lemma vrel_nf t : vrel (fun _ => RNf t) (fun _ => RNf t).
Proof. intros sigma sigma' _; reflexivity. Qed.

(** * Reflection, projections and composition at [bool] *)

Lemma rrel_reflect A rho rho' delta delta' e :
  erel rho rho' -> seq delta delta' -> rrel (rreflect A rho delta e) (rreflect A rho' delta' e).
Proof. intros H Hd; destruct A; simpl; repeat split; auto. Qed.

Lemma vrel_reflect A rho rho' delta delta' e :
  erel rho rho' -> seq delta delta' -> vrel (vreflect A rho delta e) (vreflect A rho' delta' e).
Proof.
  intros H Hd sigma sigma' Hs; unfold vreflect; rewrite (tm_dsubst_ext e _ _ Hs).
  apply rrel_reflect; [apply erel_venv | apply seq_dcomp2]; assumption.
Qed.

Lemma rrel_fst a b : rrel a b -> rrel (vfst a) (vfst b).
Proof.
  destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate;
    simpl; try reflexivity.
  - destruct H as (<- & Hd & <- & H); destruct t; simpl; try reflexivity.
    apply rrel_reflect; assumption.
  - destruct H; assumption.
Qed.

Lemma rrel_snd a b : rrel a b -> rrel (vsnd a) (vsnd b).
Proof.
  destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate;
    simpl; try reflexivity.
  - destruct H as (<- & Hd & <- & H); destruct t; simpl; try reflexivity.
    apply rrel_reflect; [apply erel_econs; [apply vrel_reflect |] |]; assumption.
  - destruct H; assumption.
Qed.

Lemma rstuck_nf r r' a t b : rstuck r r' a t b = RBot \/ exists x, rstuck r r' a t b = RNf x.
Proof.
  unfold rstuck; cbv zeta; destruct (rnfo b); [| left; reflexivity].
  destruct (rsys _ _); [| left; reflexivity].
  right; destruct (_ && _); eexists; reflexivity.
Qed.

Lemma rrel_stuck r r' a t t' b b' :
  vrel t t' -> rrel b b' -> rrel (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Ht Hb.
  assert (Hf : forall e, rnfo (t (dup (face_mgu e))) = rnfo (t' (dup (face_mgu e))))
    by (intros e; apply rnfo_rrel, Ht, seq_refl).
  assert (E : rstuck r r' a t b = rstuck r r' a t' b').
  { unfold rstuck; cbv zeta; rewrite (rnfo_rrel _ _ Hb).
    rewrite (rsys_ext _ (fun e => rnfo (t (dup (face_mgu e)))) _ Hf).
    destruct (rnfo b') as [bn |]; [| reflexivity].
    destruct (rsys _ _); [| reflexivity].
    rewrite (forallb_in_ext
      (fun e => match rnfo (t (dup (face_mgu e))) with
                | Some n => bool_eqb bn n | None => false end)
      (fun e => match rnfo (t' (dup (face_mgu e))) with
                | Some n => bool_eqb bn n | None => false end));
      [reflexivity | intros e _; rewrite Hf; reflexivity]. }
  rewrite E; destruct (rstuck_nf r r' a t' b') as [-> | (x & ->)]; reflexivity.
Qed.
