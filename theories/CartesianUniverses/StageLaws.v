(** Readings of C4 that read pointwise equal stages alike: a relation
    [rrel] on readings whose closures, codes and reflected neutrals hold
    environments, and whose stuck compositions in the circle hold a
    tube and a base, that read pointwise equal stages alike, with the
    relations [vrel] and [erel] it induces on values and environments,
    partial equivalences contained in [req] and preserved by renaming,
    the lift of a code and C1b's stuck composition at [bool].

    Source: Written here, following C3's StageLaws.v (CartesianCircle),
    with codes [RCode], and through it C2's, C1c's and C1b's: a value
    is a Coq function of stages that may hold closures and stuck
    compositions, so reading equal stages alike is asked of the
    environments, tubes and bases they hold too, which [req] compares
    only at one stage. C3's departures stay. Departure for the
    universes: reflection and the projections are by fuel
    (Evaluation.v), so their laws, C3's here, join EvalStageExt.v's
    induction.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.RenLaws, CartesianUniverses.SyntaxLaws,
    CartesianInterval.Faces, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianUniverses Require Export RenLaws.
From Loquat.CartesianUniverses Require Import SyntaxLaws.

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
  | RGlue a1 => match b with RGlue b1 => rrel a1 b1 | _ => False end
  | RHcom r r' a t u =>
      match b with
      | RHcom r2 r2' a2 t2 u2 =>
          r = r2 /\ r' = r2' /\ a = a2 /\
          (forall sigma sigma', seq sigma sigma' -> rrel (t sigma) (t2 sigma')) /\
          forall sigma sigma', seq sigma sigma' -> rrel (u sigma) (u2 sigma')
      | _ => False
      end
  | RCode A rho delta =>
      match b with
      | RCode A' rho' delta' =>
          A = A' /\ seq delta delta' /\
          forall k sigma sigma', seq sigma sigma' -> rrel (rho k sigma) (rho' k sigma')
      | _ => False
      end
  | RBot => b = RBot
  end.

Definition vrel (v w : val) : Prop :=
  forall sigma sigma', seq sigma sigma' -> rrel (v sigma) (w sigma').
Definition erel (rho rho' : nat -> val) : Prop := forall k, vrel (rho k) (rho' k).

(** * A partial equivalence within [req] *)

Lemma rrel_sym a b : rrel a b -> rrel b a.
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta |];
    intros b H; destruct b; simpl in *; try contradiction; try discriminate.
  - injection H as ->; reflexivity.
  - destruct H as (-> & Hd & -> & H); repeat split; [apply seq_sym, Hd |].
    intros k sigma sigma' Hs; apply IH, H, seq_sym, Hs.
  - destruct H as (-> & Hd & H); repeat split; [apply seq_sym, Hd |].
    intros k sigma sigma' Hs; apply IH, H, seq_sym, Hs.
  - destruct H; split; auto.
  - intros x; apply IH, H.
  - apply IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; intros s s' Hs;
      [apply IHt, Ht | apply IHu, Hu]; apply seq_sym, Hs.
  - destruct H as (-> & Hd & H); repeat split; [apply seq_sym, Hd |].
    intros k sigma sigma' Hs; apply IH, H, seq_sym, Hs.
  - reflexivity.
Qed.

Lemma rrel_trans a b c : rrel a b -> rrel b c -> rrel a c.
Proof.
  revert b c;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta |];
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
  - destruct c; try contradiction; eauto.
  - destruct c; try contradiction.
    destruct Hab as (-> & -> & -> & Ht1 & Hu1), Hbc as (-> & -> & -> & Ht2 & Hu2).
    repeat split; intros s s' Hs;
      [apply (IHt _ _ _ (Ht1 _ _ (seq_refl s)) (Ht2 _ _ Hs))
      | apply (IHu _ _ _ (Hu1 _ _ (seq_refl s)) (Hu2 _ _ Hs))].
  - destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & H1), Hbc as (-> & Hd2 & H2).
    repeat split; [intros i; now rewrite Hd1 |].
    intros k sigma sigma' Hs; apply (IH _ _ _ _ (H1 _ _ _ (seq_refl sigma)) (H2 _ _ _ Hs)).
  - subst; reflexivity.
Qed.

Lemma rrel_req a b : rrel a b -> req a b.
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta |];
    intros b H; destruct b; simpl in *; try contradiction; try discriminate.
  - injection H as ->; apply req_refl.
  - destruct H as (-> & Hd & -> & H); apply req_ne; [| exact Hd].
    intros k sigma; apply IH, H, seq_refl.
  - destruct H as (-> & Hd & H); apply req_lam; [| exact Hd].
    intros k sigma; apply IH, H, seq_refl.
  - destruct H; apply req_pair; auto.
  - apply req_path; intros x; apply IH, H.
  - apply req_glue, IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); apply req_hcom; intros s;
      [apply IHt, Ht | apply IHu, Hu]; apply seq_refl.
  - destruct H as (-> & Hd & H); apply req_code; [| exact Hd].
    intros k sigma; apply IH, H, seq_refl.
  - apply req_refl.
Qed.

Lemma rrel_ren xi a b : rrel a b -> rrel (rd_ren xi a) (rd_ren xi b).
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta |];
    intros b H; destruct b; simpl in *; try contradiction; try discriminate.
  - injection H as ->; reflexivity.
  - destruct H as (-> & Hd & -> & H); repeat split; [exact Hd |].
    intros k sigma sigma' Hs; apply IH, H, Hs.
  - destruct H as (-> & Hd & H); repeat split; [exact Hd |].
    intros k sigma sigma' Hs; apply IH, H, Hs.
  - destruct H; split; auto.
  - intros x; apply IH, H.
  - apply IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; intros s s' Hs;
      [apply IHt, Ht | apply IHu, Hu]; exact Hs.
  - destruct H as (-> & Hd & H); repeat split; [exact Hd |].
    intros k sigma sigma' Hs; apply IH, H, Hs.
  - reflexivity.
Qed.

Lemma rnfo_rrel a b : rrel a b -> rnfo a = rnfo b.
Proof. intros H; apply rnfo_req, rrel_req, H. Qed.

(** * Stages, values and environments *)

Lemma vrel_shift v w sigma sigma' :
  vrel v w -> seq sigma sigma' -> vrel (vshift sigma v) (vshift sigma' w).
Proof. intros H Hs k k' Hk; apply H, dcomp_seq; assumption. Qed.

Lemma erel_venv rho rho' sigma sigma' :
  erel rho rho' -> seq sigma sigma' -> erel (venv sigma rho) (venv sigma' rho').
Proof. intros H Hs k; apply vrel_shift; [apply H | exact Hs]. Qed.

Lemma erel_venv_id rho : erel rho rho -> erel (venv dvar rho) rho.
Proof. intros H k s s' Hs; apply H, Hs. Qed.

Lemma erel_econs v v' rho rho' :
  vrel v v' -> erel rho rho' -> erel (econs v rho) (econs v' rho').
Proof. intros Hv H [| k]; simpl; auto. Qed.

Lemma erel_renv xi rho rho' : erel rho rho' -> erel (renv xi rho) (renv xi rho').
Proof. intros H k sigma sigma' Hs; apply rrel_ren, H, Hs. Qed.

Lemma vrel_nf t : vrel (fun _ => RNf t) (fun _ => RNf t).
Proof. intros sigma sigma' _; reflexivity. Qed.

Lemma vrel_loop0 : vrel vloop0 vloop0.
Proof. intros sigma sigma' Hs; unfold vloop0; rewrite (Hs 0); destruct (sigma' 0); reflexivity. Qed.

(** A tube read as a path, as [s1ind] on a stuck composition reads it. *)
Lemma vrel_tube t t' : vrel t t' -> vrel (vtube t) (vtube t').
Proof. intros H sigma sigma' Hs x; apply H, dscons_seq, Hs. Qed.

(** * Codes and composition at [bool] *)

(** A neutral read alike under environments and stages related. *)
Lemma rrel_ne A rho rho' delta delta' e :
  erel rho rho' -> seq delta delta' -> rrel (RNe A rho delta e) (RNe A rho' delta' e).
Proof. intros H Hd; simpl; repeat split; [exact Hd | intros k; apply H]. Qed.

Lemma rrel_lift a b : rrel a b -> rrel (rlift a) (rlift b).
Proof.
  destruct a; intros H; destruct b; simpl in H; try contradiction; try discriminate;
    simpl; try exact H; try reflexivity; [injection H as ->; reflexivity |].
  destruct H as (-> & H); split; [reflexivity | exact H].
Qed.

Lemma vrel_code A rho rho' delta delta' :
  erel rho rho' -> seq delta delta' -> vrel (vcode A rho delta) (vcode A rho' delta').
Proof.
  intros H Hd sigma sigma' Hs; simpl; repeat split;
    [apply dcomp_seq; assumption | apply erel_venv; assumption].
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
  assert (E : rstuck r r' a t b = rstuck r r' a t' b')
    by (apply rstuck_ext; [apply rnfo_rrel, Hb | intros e _; apply rnfo_rrel, Ht, seq_refl]).
  rewrite E; destruct (rstuck_nf r r' a t' b') as [-> | (x & ->)]; reflexivity.
Qed.
