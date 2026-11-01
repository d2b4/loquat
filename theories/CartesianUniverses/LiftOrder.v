(** An order on C4's readings for the readback of lifted codes (C4's
    Norm, part (n3d8e6b2b), docs/plans/c4-norm.md): the fuel order of
    FuelOrder.v, but that the type of a reflected neutral on the right
    may be the lift of the type on the left (Domain.v's [ty_lift]), as
    when the right reflects a variable at the lifted domain of a lifted
    code of Π; and its laws: it holds of readings in the fuel order,
    composes with the fuel order on either side, and is kept by stages,
    renaming, the lift of a code and C1b's stuck composition at [bool].

    Source: Written here, following C4's FuelOrder.v, whose order this
    one extends at the types of reflected neutrals; C3 (CartesianCircle)
    has no universes. The types of codes stay equal, since both sides
    of (n3d8e6b2c) evaluate the same terms.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.FuelOrder, CartesianInterval.Faces,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianUniverses Require Export FuelOrder.
Import ListNotations.

(** * The order *)

(** [rlle a b]: [b] is [a] with some of its [RBot] readings defined,
    stages compared pointwise, and the types of some reflected neutrals
    lifted. *)
Fixpoint rlle (a b : rd) {struct a} : Prop :=
  match a with
  | RBot => True
  | RNf t => b = RNf t
  | RNe A rho delta e =>
      match b with
      | RNe A' rho' delta' e' =>
          (A' = A \/ A' = ty_lift A) /\ (forall i, delta i = delta' i) /\ e = e' /\
          forall k sigma, rlle (rho k sigma) (rho' k sigma)
      | _ => False
      end
  | RLam t rho delta =>
      match b with
      | RLam t' rho' delta' =>
          t = t' /\ (forall i, delta i = delta' i) /\ forall k sigma, rlle (rho k sigma) (rho' k sigma)
      | _ => False
      end
  | RPair a1 a2 => match b with RPair b1 b2 => rlle a1 b1 /\ rlle a2 b2 | _ => False end
  | RPath f => match b with RPath g => forall r, rlle (f r) (g r) | _ => False end
  | RGlue a1 => match b with RGlue b1 => rlle a1 b1 | _ => False end
  | RHcom r r' a t u =>
      match b with
      | RHcom r2 r2' a2 t2 u2 =>
          r = r2 /\ r' = r2' /\ a = a2 /\ (forall sigma, rlle (t sigma) (t2 sigma)) /\
          forall sigma, rlle (u sigma) (u2 sigma)
      | _ => False
      end
  | RCode A rho delta =>
      match b with
      | RCode A' rho' delta' =>
          A = A' /\ (forall i, delta i = delta' i) /\ forall k sigma, rlle (rho k sigma) (rho' k sigma)
      | _ => False
      end
  end.

Definition vlle (v v' : val) : Prop := forall sigma, rlle (v sigma) (v' sigma).
Definition env_lle (rho rho' : nat -> val) : Prop := forall k, vlle (rho k) (rho' k).

(** * The fuel order *)

Lemma rle_rlle a b : rle a b -> rlle a b.
Proof.
  revert b;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH
                   | r r' a t IHt u IHu | A rho IH delta |];
    intros b H; destruct b; simpl in *; try contradiction; auto.
  - destruct H as (-> & Hd & -> & H); repeat split; auto.
  - destruct H as (-> & Hd & H); repeat split; auto.
  - destruct H; split; auto.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; auto.
  - destruct H as (-> & Hd & H); repeat split; auto.
Qed.

Lemma rlle_refl a : rlle a a.
Proof. apply rle_rlle, rle_refl. Qed.

Lemma vlle_refl v : vlle v v.
Proof. intros sigma; apply rlle_refl. Qed.

Lemma env_lle_refl rho : env_lle rho rho.
Proof. intros k; apply vlle_refl. Qed.

(** The order composes with the fuel order on the right... *)
Lemma rlle_rle_trans a b c : rlle a b -> rle b c -> rlle a c.
Proof.
  revert b c;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH
                   | r r' a t IHt u IHu | A rho IH delta |];
    intros b c H1 H2; simpl in *; try exact I.
  - subst; exact H2.
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction.
    destruct H1 as (HA & Hd & -> & H1), H2 as (<- & Hd' & -> & H2).
    repeat split; [exact HA | intros i; rewrite Hd; apply Hd' | eauto].
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction.
    destruct H1 as (-> & Hd & H1), H2 as (-> & Hd' & H2).
    repeat split; [intros i; rewrite Hd; apply Hd' | eauto].
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction.
    destruct H1, H2; split; eauto.
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction; eauto.
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction; eauto.
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction.
    destruct H1 as (-> & -> & -> & Ht & Hu), H2 as (-> & -> & -> & Ht' & Hu').
    repeat split; eauto.
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction.
    destruct H1 as (-> & Hd & H1), H2 as (-> & Hd' & H2).
    repeat split; [intros i; rewrite Hd; apply Hd' | eauto].
Qed.

(** ...and on the left. *)
Lemma rle_rlle_trans a b c : rle a b -> rlle b c -> rlle a c.
Proof.
  revert b c;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH
                   | r r' a t IHt u IHu | A rho IH delta |];
    intros b c H1 H2; simpl in *; try exact I.
  - subst; exact H2.
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction.
    destruct H1 as (<- & Hd & -> & H1), H2 as (HA & Hd' & -> & H2).
    repeat split; [exact HA | intros i; rewrite Hd; apply Hd' | eauto].
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction.
    destruct H1 as (-> & Hd & H1), H2 as (-> & Hd' & H2).
    repeat split; [intros i; rewrite Hd; apply Hd' | eauto].
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction.
    destruct H1, H2; split; eauto.
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction; eauto.
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction; eauto.
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction.
    destruct H1 as (-> & -> & -> & Ht & Hu), H2 as (-> & -> & -> & Ht' & Hu').
    repeat split; eauto.
  - destruct b; try contradiction; destruct c; simpl in H2; try contradiction.
    destruct H1 as (-> & Hd & H1), H2 as (-> & Hd' & H2).
    repeat split; [intros i; rewrite Hd; apply Hd' | eauto].
Qed.

Lemma vlle_vle_trans u v w : vlle u v -> vle v w -> vlle u w.
Proof. intros H1 H2 sigma; exact (rlle_rle_trans _ _ _ (H1 sigma) (H2 sigma)). Qed.

Lemma vle_vlle_trans u v w : vle u v -> vlle v w -> vlle u w.
Proof. intros H1 H2 sigma; exact (rle_rlle_trans _ _ _ (H1 sigma) (H2 sigma)). Qed.

(** * Stages and environments *)

Lemma vlle_shift tau v v' : vlle v v' -> vlle (vshift tau v) (vshift tau v').
Proof. intros H sigma; apply H. Qed.

Lemma vlle_vtube t t' : vlle t t' -> vlle (vtube t) (vtube t').
Proof. intros H s; cbn; intros s'; apply H. Qed.

Lemma env_lle_venv tau rho rho' : env_lle rho rho' -> env_lle (venv tau rho) (venv tau rho').
Proof. intros H k sigma; apply H. Qed.

Lemma env_lle_econs v v' rho rho' :
  vlle v v' -> env_lle rho rho' -> env_lle (econs v rho) (econs v' rho').
Proof. intros Hv H [|k]; simpl; auto. Qed.

(** A neutral read alike, or at the lift of its type, under
    environments and stages below each other. *)
Lemma rlle_ne A rho rho' delta delta' e :
  env_lle rho rho' -> seq delta delta' -> rlle (RNe A rho delta e) (RNe A rho' delta' e).
Proof. intros H Hd; simpl; repeat split; [left; reflexivity | exact Hd | apply H]. Qed.

Lemma rlle_ne_lift A rho rho' delta delta' e :
  env_lle rho rho' -> seq delta delta' -> rlle (RNe A rho delta e) (RNe (ty_lift A) rho' delta' e).
Proof. intros H Hd; simpl; repeat split; [right; reflexivity | exact Hd | apply H]. Qed.

(** * Renaming *)

Lemma rlle_ren xi a b : rlle a b -> rlle (rd_ren xi a) (rd_ren xi b).
Proof.
  revert b;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH
                   | r r' a t IHt u IHu | A rho IH delta |];
    intros b' Hle; simpl in *.
  - subst; reflexivity.
  - destruct b'; try contradiction; destruct Hle as (HA & Hd & -> & Hle); simpl; auto.
  - destruct b'; try contradiction; destruct Hle as (-> & Hd & Hle); simpl; auto.
  - destruct b'; try contradiction; destruct Hle; simpl; auto.
  - destruct b'; try contradiction; simpl; auto.
  - destruct b'; try contradiction; simpl; auto.
  - destruct b'; try contradiction; destruct Hle as (-> & -> & -> & Ht & Hu); simpl.
    repeat split; intros sigma; [apply IHt, Ht | apply IHu, Hu].
  - destruct b'; try contradiction; destruct Hle as (-> & Hd & Hle); simpl; auto.
  - exact I.
Qed.

Lemma env_lle_renv xi rho rho' : env_lle rho rho' -> env_lle (renv xi rho) (renv xi rho').
Proof. intros H k sigma; apply rlle_ren, H. Qed.

(** * Codes *)

Lemma rlle_lift a b : rlle a b -> rlle (rlift a) (rlift b).
Proof.
  intros H; destruct a, b; cbn in H |- *; try exact I; try contradiction; try discriminate; try exact H;
    try (injection H as ->; reflexivity).
  destruct H as (-> & H); split; [reflexivity | exact H].
Qed.

Lemma vlle_code A rho rho' delta delta' :
  env_lle rho rho' -> seq delta delta' -> vlle (vcode A rho delta) (vcode A rho' delta').
Proof.
  intros H Hd sigma; simpl; repeat split;
    [exact (dcomp_seq _ _ _ _ (seq_refl _) Hd) | apply env_lle_venv, H].
Qed.

(** * Normal forms *)

Lemma rnfo_lle a b x : rlle a b -> rnfo a = Some x -> rnfo b = Some x.
Proof.
  destruct a; simpl; intros H E; try discriminate; try (subst; exact E);
    destruct b; try contradiction; exact E.
Qed.

(** * Composition at [bool] *)

Lemma rlle_stuck r r' a t t' b b' :
  vlle t t' -> rlle b b' -> rlle (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; unfold rstuck.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I].
  destruct (rsys _ _) as [T |] eqn:ET; [| exact I].
  assert (Hf : forall e x, rnfo (t (dup (face_mgu e))) = Some x ->
                 rnfo (t' (dup (face_mgu e))) = Some x)
    by (intros e x; apply rnfo_lle, Ht).
  rewrite (rnfo_lle _ _ _ Hb Eb), (rsys_le _ _ _ _ Hf ET).
  erewrite forallb_in_ext; [apply rlle_refl |].
  intros e Hin; pose proof (rsys_some _ _ _ ET e Hin) as Hn.
  destruct (rnfo (t (dup (face_mgu e)))) eqn:E; [| contradiction].
  now rewrite (Hf _ _ E).
Qed.

(** * Examples *)

(** A neutral function reflected at [Π (x : El a). bool] is below the
    same neutral reflected at the lift of that type, whose domain
    decodes the lift of [a]. *)
Example rlle_ne_pi a rho delta e :
  rlle (RNe (TPi (TEl a) TBool) rho delta e) (RNe (TPi (TEl (clift a)) TBool) rho delta e).
Proof. apply (rlle_ne_lift (TPi (TEl a) TBool)); [apply env_lle_refl | apply seq_refl]. Qed.
