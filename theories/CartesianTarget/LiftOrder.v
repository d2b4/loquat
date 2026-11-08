(** An order on C5's readings for the readback of lifted codes: the fuel
    order of FuelOrder.v, but that the type of a reflected neutral on
    the right may be the lift of the type on the left (Domain.v's
    [ty_lift]), as when the right reflects a variable at the lifted
    domain of a lifted code of Π; and its laws: it holds of readings in
    the fuel order, composes with the fuel order on either side, and is
    kept by stages, renaming, the lift of a code and the stuck
    compositions.

    Source: Written here, following C4's LiftOrder.v
    (CartesianUniverses), with the clauses of C5's injections and
    elements of identity types, and with stuck compositions over the
    clauses of a canonical cofibration.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export FuelOrder.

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
  | RInl a1 => match b with RInl b1 => rlle a1 b1 | _ => False end
  | RInr a1 => match b with RInr b1 => rlle a1 b1 | _ => False end
  | RIdPair c a1 => match b with RIdPair c' b1 => c = c' /\ rlle a1 b1 | _ => False end
  end.

Definition vlle (v v' : val) : Prop := forall sigma, rlle (v sigma) (v' sigma).
Definition env_lle (rho rho' : nat -> val) : Prop := forall k, vlle (rho k) (rho' k).

(** * The fuel order *)

Lemma rle_rlle a b : rle a b -> rlle a b.
Proof.
  revert b;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH
                   | r r' a t IHt u IHu | A rho IH delta | a IH | a IH | c a IH |];
    intros b H; destruct b; simpl in *; try contradiction; auto.
  - destruct H as (-> & Hd & -> & H); repeat split; auto.
  - destruct H as (-> & Hd & H); repeat split; auto.
  - destruct H; split; auto.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; auto.
  - destruct H as (-> & Hd & H); repeat split; auto.
  - destruct H as (-> & H); split; auto.
Qed.

Lemma rlle_refl a : rlle a a.
Proof. apply rle_rlle, rle_refl. Qed.

Lemma vlle_refl v : vlle v v.
Proof. intros sigma; apply rlle_refl. Qed.

Lemma env_lle_refl rho : env_lle rho rho.
Proof. intros k; apply vlle_refl. Qed.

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

Lemma rlle_ne_lift A rho rho' delta delta' e :
  env_lle rho rho' -> seq delta delta' -> rlle (RNe A rho delta e) (RNe (ty_lift A) rho' delta' e).
Proof. intros H Hd; simpl; repeat split; [right; reflexivity | exact Hd | apply H]. Qed.

(** * Renaming *)

Lemma rlle_ren xi a b : rlle a b -> rlle (rd_ren xi a) (rd_ren xi b).
Proof.
  revert b;
    induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH
                   | r r' a t IHt u IHu | A rho IH delta | a IH | a IH | c a IH |];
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
  - destruct b'; try contradiction; simpl; auto.
  - destruct b'; try contradiction; simpl; auto.
  - destruct b'; try contradiction; destruct Hle as (-> & Hle); simpl; auto.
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

(** * The parts of readings *)

Lemma rlle_ne A rho rho' delta delta' e :
  env_lle rho rho' -> seq delta delta' -> rlle (RNe A rho delta e) (RNe A rho' delta' e).
Proof. intros H Hd; simpl; repeat split; [left; reflexivity | exact Hd | apply H]. Qed.

Lemma vlle_ren xi v v' : vlle v v' -> vlle (vren xi v) (vren xi v').
Proof. intros H sigma; apply rlle_ren, H. Qed.

Lemma rlle_succ a b : rlle a b -> rlle (rsucc a) (rsucc b).
Proof.
  destruct a; intros H; simpl in H;
    first [exact I | subst; apply rlle_refl | destruct b; try contradiction; apply rlle_refl].
Qed.

Lemma vlle_pred x x' : vlle x x' -> vlle (vpred x) (vpred x').
Proof.
  intros H sigma; unfold vpred; specialize (H sigma); destruct (x sigma); simpl in H;
    first [exact I | rewrite H; destruct t; apply rlle_refl
          | destruct (x' sigma); try contradiction; apply rlle_refl].
Qed.

Lemma vlle_out x x' : vlle x x' -> vlle (vout x) (vout x').
Proof.
  intros H sigma; unfold vout; specialize (H sigma); destruct (x sigma); simpl in H;
    first [exact I | rewrite H; apply rlle_refl
          | destruct (x' sigma); try contradiction; first [exact H | apply rlle_refl]].
Qed.

Lemma vlle_idpath x x' : vlle x x' -> vlle (vidpath x) (vidpath x').
Proof.
  intros H sigma; unfold vidpath; specialize (H sigma); destruct (x sigma); simpl in H;
    first [exact I | rewrite H; apply rlle_refl
          | destruct (x' sigma); try contradiction; first [apply H | apply rlle_refl]].
Qed.

(** * Heads under the order *)

Lemma rlle_ridpair_head c p b : rlle (RIdPair c p) b -> exists p', b = RIdPair c p'.
Proof. destruct b; simpl; try contradiction; intros (-> & _); eauto. Qed.

Lemma is_rinl_lle a b : rlle a b -> is_rinl a = true -> is_rinl b = true.
Proof. destruct a; simpl; try discriminate; destruct b; try contradiction; auto. Qed.
Lemma is_rinr_lle a b : rlle a b -> is_rinr a = true -> is_rinr b = true.
Proof. destruct a; simpl; try discriminate; destruct b; try contradiction; auto. Qed.
Lemma is_ridpair_lle a b : rlle a b -> is_ridpair a = true -> is_ridpair b = true.
Proof. destruct a; simpl; try discriminate; destruct b; try contradiction; auto. Qed.

Lemma is_rinl_lgap a b : rlle a b -> is_rinl b = true -> a = RBot \/ is_rinl a = true.
Proof. destruct a; simpl; auto; destruct b; try discriminate; intros H; try contradiction; try discriminate; auto. Qed.
Lemma is_rinr_lgap a b : rlle a b -> is_rinr b = true -> a = RBot \/ is_rinr a = true.
Proof. destruct a; simpl; auto; destruct b; try discriminate; intros H; try contradiction; try discriminate; auto. Qed.
Lemma is_ridpair_lgap a b : rlle a b -> is_ridpair b = true -> a = RBot \/ is_ridpair a = true.
Proof. destruct a; simpl; auto; destruct b; try discriminate; intros H; try contradiction; try discriminate; auto. Qed.

(** * Stuck compositions *)

Lemma rnfo_lle_ole a b : rlle a b -> ole (rnfo a) (rnfo b).
Proof. intros H x; apply rnfo_lle, H. Qed.

Lemma rlle_stuck r r' a t t' b b' :
  vlle t t' -> rlle b b' -> rlle (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; apply rle_rlle, rle_stuck_nfo;
    [intros C; apply rnfo_lle_ole, Ht | apply rnfo_lle_ole, Hb].
Qed.

Lemma rlle_stuck_nat r r' a t t' b b' :
  vlle t t' -> rlle b b' -> rlle (rstuck_nat r r' a t b) (rstuck_nat r r' a t' b').
Proof.
  intros Ht Hb; apply rle_rlle, rle_stuck_nat_nfo;
    [intros C; apply rnfo_lle_ole, Ht | apply rnfo_lle_ole, Hb].
Qed.

Lemma rlle_stuck_empty r r' a t t' b b' :
  vlle t t' -> rlle b b' -> rlle (rstuck_empty r r' a t b) (rstuck_empty r r' a t' b').
Proof.
  intros Ht Hb; apply rle_rlle, rle_stuck_empty_nfo;
    [intros C; apply rnfo_lle_ole, Ht | apply rnfo_lle_ole, Hb].
Qed.

(** * Examples *)

(** A neutral function reflected at [Π (x : El a). bool] is below the
    same neutral reflected at the lift of that type, whose domain
    decodes the lift of [a]. *)
Example rlle_ne_pi a rho delta e :
  rlle (RNe (TPi (TEl a) TBool) rho delta e) (RNe (TPi (TEl (clift a)) TBool) rho delta e).
Proof. apply (rlle_ne_lift (TPi (TEl a) TBool)); [apply env_lle_refl | apply seq_refl]. Qed.
