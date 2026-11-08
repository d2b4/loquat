(** The laws of SubstOrder.v's order of C5's readings up to a
    substitution of terms: its preservation by renaming of readings,
    its environments under a stage, the binders of a term and of a
    dimension variable, renaming and a single substitution, and its
    preservation by the normal form, the stuck compositions at [bool],
    the natural numbers and the empty type, the components of the new
    types and the tube read as a path.

    Source: Written here, following C4's SubstOrderLaws.v
    (CartesianUniverses), with the clauses of C5's injections and
    elements of identity types, and with stuck compositions over the
    clauses of a canonical cofibration.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export SubstOrder.
From Loquat.CartesianTarget Require Import EvalRen EvalStage.

(** * Renaming of readings *)

Lemma rsub_ren g zeta b : forall a, rsub g a b -> rsub g (rd_ren zeta a) (rd_ren zeta b).
Proof.
  induction b as [t | A rho IH delta e | t rho IH delta | b1 IH1 b2 IH2 | f IH | b IH | r r' c t IHt u IHu | A rho IH delta | c IH | c IH | d c IH |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | a1 a2 | f0 | a0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 | a0 | a0 | d0 a0 |] H;
    cbn in H |- *; try easy; try (subst; reflexivity).
  - destruct H as (-> & sg & tau & -> & Hd & Hr); split; [reflexivity |].
    exists sg, tau; split; [reflexivity | split; [exact Hd |]].
    intros k j sigma Hj; apply (rsub_le_l _ _ _ (rd_ren zeta (eval j (sg k) rho0 delta0 sigma)));
      [apply (proj2 (eval_vren j (sg k) zeta rho0 delta0 sigma)) | apply IH, Hr, Hj].
  - destruct H as (sg & tau & -> & Hd & Hr); exists sg, tau; split; [reflexivity | split; [exact Hd |]].
    intros k j sigma Hj; apply (rsub_le_l _ _ _ (rd_ren zeta (eval j (sg k) rho0 delta0 sigma)));
      [apply (proj2 (eval_vren j (sg k) zeta rho0 delta0 sigma)) | apply IH, Hr, Hj].
  - destruct H; split; [apply IH1 | apply IH2]; assumption.
  - intros r; apply IH, H.
  - apply IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; intros s; [apply IHt, Ht | apply IHu, Hu].
  - destruct H as (sg & tau & -> & Hd & Hr); exists sg, tau; split; [reflexivity | split; [exact Hd |]].
    intros k j sigma Hj; apply (rsub_le_l _ _ _ (rd_ren zeta (eval j (sg k) rho0 delta0 sigma)));
      [apply (proj2 (eval_vren j (sg k) zeta rho0 delta0 sigma)) | apply IH, Hr, Hj].
  - apply IH, H.
  - apply IH, H.
  - destruct H as (-> & H); split; [reflexivity | apply IH, H].
Qed.

(** * Environments *)

Lemma env_sub_id g rho delta : env_sub g var rho delta rho.
Proof.
  intros k j sigma _; destruct (eval_var_cases j k rho delta sigma) as [-> | ->];
    [apply rsub_bot | apply rsub_refl].
Qed.

Lemma env_sub_scons g u sg rho delta v rho' :
  (forall j sigma, j <= g -> rsub g (eval j u rho delta sigma) (v sigma)) ->
  env_sub g sg rho delta rho' -> env_sub g (scons u sg) rho delta (econs v rho').
Proof. intros Hu H [| k] j sigma Hj; [apply Hu, Hj | apply H, Hj]. Qed.

Lemma env_sub_seq g sg rho delta delta' rho' :
  env_sub g sg rho delta rho' -> seq delta delta' -> env_sub g sg rho delta' rho'.
Proof.
  intros H Hd k j sigma Hj; apply (rsub_le_l _ _ _ (eval j (sg k) rho delta sigma)); [| apply H, Hj].
  apply (proj2 (eval_ext j (sg k) rho rho delta delta' (env_req_refl _) Hd sigma)).
Qed.

(** Under the stage [s], by naturality of evaluation, for a regular
    environment. *)
Lemma env_sub_venv g s sg rho delta rho' :
  erel rho rho -> env_sub g sg rho delta rho' ->
  env_sub g sg (venv s rho) (dcomp s delta) (venv s rho').
Proof.
  intros Hrr H k j sigma Hj; apply (rsub_le_l _ _ _ (eval j (sg k) rho delta (dcomp sigma s)));
    [| apply H, Hj].
  exact (proj1 (rrel_req _ _ (rrel_sym _ _ (eval_nat j (sg k) rho delta s Hrr sigma sigma (seq_refl _))))).
Qed.

Lemma env_sub_up g sg rho delta rho' x x' :
  env_sub g sg rho delta rho' -> vsub g x x' -> env_sub g (up sg) (econs x rho) delta (econs x' rho').
Proof.
  intros H Hx [| k] j sigma Hj.
  - change (rsub g (eval j (var 0) (econs x rho) delta sigma) (x' sigma)).
    destruct (eval_var_cases j 0 (econs x rho) delta sigma) as [-> | ->]; [apply rsub_bot | apply Hx].
  - change (rsub g (eval j (tm_ren S (sg k)) (econs x rho) delta sigma) (rho' k sigma)).
    apply (rsub_sim_l _ _ _ (eval j (sg k) rho delta sigma)); [| apply H, Hj].
    exact (eval_ren_sim j (sg k) S (econs x rho) delta sigma).
Qed.

(** Under the binder of a dimension, at a stage [D] that [dshift]
    takes back to [δ]. *)
Lemma env_sub_dlift g sg rho delta D rho' :
  env_sub g sg rho delta rho' -> seq (dcomp D dshift) delta -> env_sub g (dlift sg) rho D rho'.
Proof.
  intros H Hd k j sigma Hj; apply (rsub_sim_l _ _ _ (eval j (sg k) rho (dcomp D dshift) sigma)).
  - exact (eval_dsubst_sim j (sg k) dshift rho D sigma).
  - apply (env_sub_seq _ _ _ _ _ _ H (seq_sym _ _ Hd)), Hj.
Qed.

Lemma env_sub_renv g zeta sg rho delta rho' :
  env_sub g sg rho delta rho' -> env_sub g sg (renv zeta rho) delta (renv zeta rho').
Proof.
  intros H k j sigma Hj; apply (rsub_le_l _ _ _ (rd_ren zeta (eval j (sg k) rho delta sigma))).
  - apply (proj2 (eval_vren j (sg k) zeta rho delta sigma)).
  - apply rsub_ren, H, Hj.
Qed.

(** * Normal forms, composition at [bool] and the tube *)

Lemma rnfo_sub g a b x : rsub g a b -> rnfo a = Some x -> rnfo b = Some x.
Proof.
  destruct a; intros H E; cbn in E; try discriminate; destruct b; cbn in H; try contradiction;
    subst; exact E.
Qed.

Lemma rnfo_sub_ole g a b : rsub g a b -> ole (rnfo a) (rnfo b).
Proof. intros H x; apply rnfo_sub with g, H. Qed.

Lemma rsub_stuck g r r' a t t' b b' :
  vsub g t t' -> rsub g b b' -> rsub g (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; apply rsub_of_rle, rle_stuck_nfo;
    [intros C; apply (rnfo_sub_ole g), Ht | apply (rnfo_sub_ole g), Hb].
Qed.

Lemma rsub_stuck_nat g r r' a t t' b b' :
  vsub g t t' -> rsub g b b' -> rsub g (rstuck_nat r r' a t b) (rstuck_nat r r' a t' b').
Proof.
  intros Ht Hb; apply rsub_of_rle, rle_stuck_nat_nfo;
    [intros C; apply (rnfo_sub_ole g), Ht | apply (rnfo_sub_ole g), Hb].
Qed.

Lemma rsub_stuck_empty g r r' a t t' b b' :
  vsub g t t' -> rsub g b b' -> rsub g (rstuck_empty r r' a t b) (rstuck_empty r r' a t' b').
Proof.
  intros Ht Hb; apply rsub_of_rle, rle_stuck_empty_nfo;
    [intros C; apply (rnfo_sub_ole g), Ht | apply (rnfo_sub_ole g), Hb].
Qed.

(** * Heads under the order *)

Lemma is_rinl_sub g a b : rsub g a b -> is_rinl a = true -> is_rinl b = true.
Proof. destruct a; try discriminate; destruct b; simpl; intros H; try contradiction; auto. Qed.
Lemma is_rinr_sub g a b : rsub g a b -> is_rinr a = true -> is_rinr b = true.
Proof. destruct a; try discriminate; destruct b; simpl; intros H; try contradiction; auto. Qed.
Lemma is_ridpair_sub g a b : rsub g a b -> is_ridpair a = true -> is_ridpair b = true.
Proof. destruct a; try discriminate; destruct b; simpl; intros H; try contradiction; auto. Qed.

Lemma is_rinl_sub_gap g a b : rsub g a b -> is_rinl b = true -> a = RBot \/ is_rinl a = true.
Proof. destruct a; simpl; auto; destruct b; try discriminate; intros H; try contradiction; auto. Qed.
Lemma is_rinr_sub_gap g a b : rsub g a b -> is_rinr b = true -> a = RBot \/ is_rinr a = true.
Proof. destruct a; simpl; auto; destruct b; try discriminate; intros H; try contradiction; auto. Qed.
Lemma is_ridpair_sub_gap g a b : rsub g a b -> is_ridpair b = true -> a = RBot \/ is_ridpair a = true.
Proof. destruct a; simpl; auto; destruct b; try discriminate; intros H; try contradiction; auto. Qed.

Lemma rsub_ridpair_head g c p b : rsub g (RIdPair c p) b -> exists p', b = RIdPair c p'.
Proof. destruct b; simpl; try contradiction; intros (-> & _); eauto. Qed.

(** * Components of the new types *)

Lemma rsub_succ g a b : rsub g a b -> rsub g (rsucc a) (rsucc b).
Proof.
  destruct a; intros H; destruct b; cbn in H; try contradiction; try exact I;
    simpl; first [exact I | reflexivity | apply rsub_bot | (subst; reflexivity)].
Qed.

Lemma vsub_pred g x x' : vsub g x x' -> vsub g (vpred x) (vpred x').
Proof.
  intros H sigma; unfold vpred; pose proof (H sigma) as H0.
  destruct (x sigma); destruct (x' sigma); cbn in H0; try contradiction;
    first [exact I | apply rsub_bot | (subst; apply rsub_refl)].
Qed.

Lemma vsub_out g x x' : vsub g x x' -> vsub g (vout x) (vout x').
Proof.
  intros H sigma; unfold vout; pose proof (H sigma) as H0.
  destruct (x sigma); destruct (x' sigma); cbn in H0; try contradiction;
    first [exact I | exact H0 | apply rsub_bot | reflexivity].
Qed.

Lemma vsub_idpath g x x' : vsub g x x' -> vsub g (vidpath x) (vidpath x').
Proof.
  intros H sigma; unfold vidpath; pose proof (H sigma) as H0.
  destruct (x sigma); destruct (x' sigma); cbn in H0; try contradiction;
    first [exact I | apply H0 | apply rsub_bot | reflexivity].
Qed.

Lemma vsub_tube g t t' : vsub g t t' -> vsub g (vtube t) (vtube t').
Proof. intros H sigma s; apply H. Qed.

(** * Examples *)

(** The substitution of [true] for the variable [0] is below the
    environment that holds [true] there. *)
Example env_sub_true g rho delta : env_sub g (scons ttrue var) rho delta (econs vtrue rho).
Proof.
  apply env_sub_scons; [| apply env_sub_id].
  intros [| j] sigma _; [exact I | reflexivity].
Qed.
