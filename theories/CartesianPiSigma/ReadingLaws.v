(** Laws of C1c's readings: the order of FuelOrder.v is a preorder and
    its symmetric part [req] an equivalence; renaming of readings is
    extensional, has an identity and composes, up to [req]; and
    evaluation and readback at one fuel respect equivalent environments
    and stages equal pointwise.

    Source: Written here, following C1b's ReadingLaws.v
    (CartesianPaths), whose pointwise equality of readings [req]
    restates: readings hold Coq functions and no function
    extensionality is assumed, so readings are compared as a setoid.
    Here [req] is the order in both directions, so that it equates
    [RBot] only with itself, and extensionality of evaluation is the
    monotonicity of Fuel.v at one fuel.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.Fuel, CartesianPiSigma.SyntaxLaws,
    CartesianPiSigma.ContextLaws.

    License: MIT. *)

From Loquat.CartesianPiSigma Require Export Fuel.
From Loquat.CartesianPiSigma Require Import SyntaxLaws ContextLaws.

(** * The order is a preorder *)

Lemma rle_trans a b c : rle a b -> rle b c -> rle a c.
Proof.
  revert b c; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH |];
    intros b c Hab Hbc; simpl in *.
  - subst; exact Hbc.
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & -> & H1), Hbc as (-> & Hd2 & -> & H2).
    repeat split; [intros i; now rewrite Hd1 | intros k sigma; eapply IH; eauto].
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & H1), Hbc as (-> & Hd2 & H2).
    repeat split; [intros i; now rewrite Hd1 | intros k sigma; eapply IH; eauto].
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab, Hbc; split; eauto.
  - destruct b; try contradiction; destruct c; try contradiction; eauto.
  - exact I.
Qed.

(** Readings equal but for the pointwise equality of their stages and
    functions. *)
Definition req (a b : rd) : Prop := rle a b /\ rle b a.

Lemma req_refl a : req a a.
Proof. split; apply rle_refl. Qed.

Lemma req_sym a b : req a b -> req b a.
Proof. intros []; split; assumption. Qed.

Lemma req_trans a b c : req a b -> req b c -> req a c.
Proof. intros [] []; split; eapply rle_trans; eauto. Qed.

(** * Renaming *)

Lemma rd_ren_comp xi zeta a :
  req (rd_ren xi (rd_ren zeta a)) (rd_ren (fun n => xi (zeta n)) a).
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH |]; simpl.
  - rewrite tm_ren_comp; apply req_refl.
  - rewrite tm_ren_comp; split; simpl; repeat split; auto;
      intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - apply req_refl.
Qed.

Lemma rd_ren_ext xi zeta a : (forall n, xi n = zeta n) -> req (rd_ren xi a) (rd_ren zeta a).
Proof.
  intros H.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH |]; simpl.
  - rewrite (tm_ren_ext t xi zeta H); apply req_refl.
  - rewrite (tm_ren_ext e xi zeta H); split; simpl; repeat split; auto;
      intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - apply req_refl.
Qed.

Lemma rd_ren_id a : req (rd_ren (fun n => n) a) a.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH |]; simpl.
  - rewrite tm_ren_id; apply req_refl.
  - rewrite tm_ren_id; split; simpl; repeat split; auto; intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - apply req_refl.
Qed.

(** * Extensionality of evaluation and readback *)

Definition vreq (v v' : val) : Prop := forall sigma, req (v sigma) (v' sigma).
Definition env_req (rho rho' : nat -> val) : Prop := forall k, vreq (rho k) (rho' k).

Lemma env_req_le rho rho' : env_req rho rho' -> env_le rho rho'.
Proof. intros H k sigma; apply H. Qed.

Lemma env_req_le' rho rho' : env_req rho rho' -> env_le rho' rho.
Proof. intros H k sigma; apply H. Qed.

Lemma seq_sym delta delta' : seq delta delta' -> seq delta' delta.
Proof. intros H i; symmetry; apply H. Qed.

Corollary eval_ext n t rho rho' delta delta' :
  env_req rho rho' -> seq delta delta' -> vreq (eval n t rho delta) (eval n t rho' delta').
Proof.
  intros Hr Hd sigma; split.
  - apply (proj1 (fuel_mono n n (le_n n))); [apply env_req_le, Hr | exact Hd].
  - apply (proj1 (fuel_mono n n (le_n n))); [apply env_req_le', Hr | apply seq_sym, Hd].
Qed.

Corollary readback_ext n A rho rho' delta delta' v v' :
  env_req rho rho' -> seq delta delta' -> vreq v v' ->
  readback n A rho delta v = readback n A rho' delta' v'.
Proof.
  intros Hr Hd Hv; destruct (fuel_mono n n (le_n n)) as (_ & _ & _ & _ & Hrb & _).
  destruct (readback n A rho delta v) as [x |] eqn:E1.
  - symmetry; eapply Hrb; [apply env_req_le, Hr | exact Hd | intros sigma; apply Hv | exact E1].
  - destruct (readback n A rho' delta' v') as [y |] eqn:E2; [| reflexivity].
    rewrite <- E1; eapply Hrb;
      [apply env_req_le', Hr | apply seq_sym, Hd | intros sigma; apply Hv | exact E2].
Qed.

Corollary readback_ty_ext n A rho rho' delta delta' :
  env_req rho rho' -> seq delta delta' ->
  readback_ty n A rho delta = readback_ty n A rho' delta'.
Proof.
  intros Hr Hd; destruct (fuel_mono n n (le_n n)) as (_ & _ & _ & _ & _ & Hrt).
  destruct (readback_ty n A rho delta) as [X |] eqn:E1.
  - symmetry; eapply Hrt; [apply env_req_le, Hr | exact Hd | exact E1].
  - destruct (readback_ty n A rho' delta') as [Y |] eqn:E2; [| reflexivity].
    rewrite <- E1; eapply Hrt; [apply env_req_le', Hr | apply seq_sym, Hd | exact E2].
Qed.
