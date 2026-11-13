(** Extensionality of C5's evaluation and readback in the environment
    and the stage, up to the equality [req] of ReadingReq.v, and laws
    of [req] on the parts of readings, with their inversions; and
    [unglue] reads no term variable of its environment.

    Source: Written here, following C4's ReadingLaws.v
    (CartesianUniverses), with the readings [RInl], [RInr] and
    [RIdPair].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export ReadingReq.

(** * Extensionality of evaluation and readback *)

Definition vreq (v v' : val) : Prop := forall sigma, req (v sigma) (v' sigma).
Definition env_req (rho rho' : nat -> val) : Prop := forall k, vreq (rho k) (rho' k).

Lemma env_req_le rho rho' : env_req rho rho' -> env_le rho rho'.
Proof. intros H k sigma; apply H. Qed.

Lemma env_req_le' rho rho' : env_req rho rho' -> env_le rho' rho.
Proof. intros H k sigma; apply H. Qed.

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
  intros Hr Hd Hv; destruct (readback n A rho delta v) as [x |] eqn:E1.
  - symmetry; eapply readback_le;
      [apply le_n | apply env_req_le, Hr | exact Hd | intros sigma; apply Hv | exact E1].
  - destruct (readback n A rho' delta' v') as [y |] eqn:E2; [| reflexivity].
    rewrite <- E1; eapply readback_le;
      [apply le_n | apply env_req_le', Hr | apply seq_sym, Hd | intros sigma; apply Hv
      | exact E2].
Qed.

Corollary readback_ty_ext n A rho rho' delta delta' :
  env_req rho rho' -> seq delta delta' ->
  readback_ty n A rho delta = readback_ty n A rho' delta'.
Proof.
  intros Hr Hd; destruct (readback_ty n A rho delta) as [X |] eqn:E1.
  - symmetry; eapply readback_ty_le; [apply le_n | apply env_req_le, Hr | exact Hd | exact E1].
  - destruct (readback_ty n A rho' delta') as [Y |] eqn:E2; [| reflexivity].
    rewrite <- E1; eapply readback_ty_le;
      [apply le_n | apply env_req_le', Hr | apply seq_sym, Hd | exact E2].
Qed.

(** * Equal readings, by their parts *)

Lemma env_req_refl rho : env_req rho rho.
Proof. intros k sigma; apply req_refl. Qed.

Lemma req_ren xi a b : req a b -> req (rd_ren xi a) (rd_ren xi b).
Proof. intros []; split; apply rle_ren; assumption. Qed.

Lemma env_req_sym rho rho' : env_req rho rho' -> env_req rho' rho.
Proof. intros H k sigma; apply req_sym, H. Qed.

Lemma env_req_renv xi rho rho' : env_req rho rho' -> env_req (renv xi rho) (renv xi rho').
Proof. intros H k sigma; apply req_ren, H. Qed.

Lemma env_req_renv_id rho : env_req (renv (fun n => n) rho) rho.
Proof. intros k z; apply rd_ren_id. Qed.

Lemma env_req_cons x rho rho' : env_req rho rho' -> env_req (econs x rho) (econs x rho').
Proof. intros H [| k] sigma; [apply req_refl | apply H]. Qed.

Lemma req_vapp n f f' x : req f f' -> req (vapp n f x) (vapp n f' x).
Proof.
  intros [H H']; split; apply vapp_le; auto using vle_refl.
Qed.

Lemma req_ne A rho rho' delta delta' e :
  env_req rho rho' -> seq delta delta' -> req (RNe A rho delta e) (RNe A rho' delta' e).
Proof.
  intros H Hd; split; simpl; repeat split; intros; try apply H; try apply Hd.
  symmetry; apply Hd.
Qed.

Lemma req_lam t rho rho' delta delta' :
  env_req rho rho' -> seq delta delta' -> req (RLam t rho delta) (RLam t rho' delta').
Proof.
  intros H Hd; split; simpl; repeat split; intros; try apply H; try apply Hd.
  symmetry; apply Hd.
Qed.

Lemma req_pair a a' b b' : req a a' -> req b b' -> req (RPair a b) (RPair a' b').
Proof. intros [] []; split; split; assumption. Qed.

Lemma req_path f g : (forall r, req (f r) (g r)) -> req (RPath f) (RPath g).
Proof. intros H; split; intros r; apply H. Qed.

Lemma req_glue a b : req a b -> req (RGlue a) (RGlue b).
Proof. intros []; split; assumption. Qed.

Lemma req_hcom r r' a t t' u u' :
  vreq t t' -> vreq u u' -> req (RHcom r r' a t u) (RHcom r r' a t' u').
Proof. intros Ht Hu; split; simpl; repeat split; intros sigma; first [apply Ht | apply Hu]. Qed.

Lemma req_code A rho rho' delta delta' :
  env_req rho rho' -> seq delta delta' -> req (RCode A rho delta) (RCode A rho' delta').
Proof.
  intros H Hd; split; simpl; repeat split; intros; try apply H; try apply Hd.
  symmetry; apply Hd.
Qed.

Lemma req_inl a b : req a b -> req (RInl a) (RInl b).
Proof. intros []; split; assumption. Qed.

Lemma req_inr a b : req a b -> req (RInr a) (RInr b).
Proof. intros []; split; assumption. Qed.

Lemma req_idpair c a b : req a b -> req (RIdPair c a) (RIdPair c b).
Proof. intros []; split; split; auto. Qed.

Lemma req_lift a b : req a b -> req (rlift a) (rlift b).
Proof. intros []; split; apply rle_lift; assumption. Qed.

Lemma req_reflect n A rho rho' delta delta' e :
  env_req rho rho' -> seq delta delta' ->
  req (reflect n A rho delta e) (reflect n A rho' delta' e).
Proof.
  intros H Hd; split; apply reflect_le;
    [apply le_n | apply env_req_le, H | exact Hd | apply le_n | apply env_req_le', H
    | apply seq_sym, Hd].
Qed.

Lemma req_fst n a b : req a b -> req (vfst n a) (vfst n b).
Proof. intros []; split; apply vfst_le; auto. Qed.

Lemma req_snd n a b x y : req a b -> vreq x y -> req (vsnd n a x) (vsnd n b y).
Proof. intros [] Hx; split; apply vsnd_le; auto; intros s; apply Hx. Qed.

(** * Inversion of equal readings *)

Lemma req_nf_inv t b : req (RNf t) b -> b = RNf t.
Proof. intros []; assumption. Qed.

Lemma req_bot_inv b : req RBot b -> b = RBot.
Proof. intros [_ H]; destruct b; simpl in H; try contradiction; congruence. Qed.

Lemma req_ne_inv A rho delta e b :
  req (RNe A rho delta e) b ->
  exists rho' delta', b = RNe A rho' delta' e /\ env_req rho rho' /\ seq delta delta'.
Proof.
  intros [H1 H2]; destruct b; simpl in H1; try contradiction.
  destruct H1 as (<- & Hd & <- & H1), H2 as (_ & _ & _ & H2).
  eexists _, _; repeat split; auto.
Qed.

Lemma req_lam_inv t rho delta b :
  req (RLam t rho delta) b ->
  exists rho' delta', b = RLam t rho' delta' /\ env_req rho rho' /\ seq delta delta'.
Proof.
  intros [H1 H2]; destruct b; simpl in H1; try contradiction.
  destruct H1 as (<- & Hd & H1), H2 as (_ & _ & H2).
  eexists _, _; repeat split; auto.
Qed.

Lemma req_pair_inv a1 a2 b :
  req (RPair a1 a2) b -> exists b1 b2, b = RPair b1 b2 /\ req a1 b1 /\ req a2 b2.
Proof.
  intros [H1 H2]; destruct b; simpl in H1; try contradiction.
  destruct H1, H2; exists b1, b2; repeat split; auto.
Qed.

Lemma req_path_inv f b :
  req (RPath f) b -> exists g, b = RPath g /\ forall r, req (f r) (g r).
Proof.
  intros [H1 H2]; destruct b; simpl in H1; try contradiction.
  eexists; split; [reflexivity | split; auto].
Qed.

Lemma req_glue_inv a b : req (RGlue a) b -> exists c, b = RGlue c /\ req a c.
Proof.
  intros [H1 H2]; destruct b; simpl in H1; try contradiction.
  eexists; split; [reflexivity | split; auto].
Qed.

Lemma req_hcom_inv r r' a t u b :
  req (RHcom r r' a t u) b ->
  exists t' u', b = RHcom r r' a t' u' /\ vreq t t' /\ vreq u u'.
Proof.
  intros [H1 H2]; destruct b; simpl in H1; try contradiction.
  destruct H1 as (<- & <- & <- & Ht1 & Hu1), H2 as (_ & _ & _ & Ht2 & Hu2).
  eexists _, _; repeat split; auto.
Qed.

Lemma req_code_inv A rho delta b :
  req (RCode A rho delta) b ->
  exists rho' delta', b = RCode A rho' delta' /\ env_req rho rho' /\ seq delta delta'.
Proof.
  intros [H1 H2]; destruct b; simpl in H1; try contradiction.
  destruct H1 as (<- & Hd & H1), H2 as (_ & _ & H2).
  eexists _, _; repeat split; auto.
Qed.

Lemma req_inl_inv a b : req (RInl a) b -> exists c, b = RInl c /\ req a c.
Proof.
  intros [H1 H2]; destruct b; simpl in H1; try contradiction.
  eexists; split; [reflexivity | split; auto].
Qed.

Lemma req_inr_inv a b : req (RInr a) b -> exists c, b = RInr c /\ req a c.
Proof.
  intros [H1 H2]; destruct b; simpl in H1; try contradiction.
  eexists; split; [reflexivity | split; auto].
Qed.

Lemma req_idpair_inv c a b :
  req (RIdPair c a) b -> exists b1, b = RIdPair c b1 /\ req a b1.
Proof.
  intros [H1 H2]; destruct b; simpl in H1; try contradiction.
  destruct H1 as (<- & H1), H2 as (_ & H2).
  eexists; split; [reflexivity | split; auto].
Qed.

Lemma rnfo_req a b : req a b -> rnfo a = rnfo b.
Proof.
  intros H; destruct (rnfo a) as [x |] eqn:E.
  - symmetry; exact (rnfo_le _ _ (proj1 H) _ E).
  - destruct (rnfo b) as [y |] eqn:E'; [| reflexivity].
    rewrite <- E; exact (rnfo_le _ _ (proj2 H) _ E').
Qed.

(** [unglue] reads no term variable of its environment; moved here from
    Computations.v, whose functor (LibCubical's ComputationsRow.v) takes
    it as a law. *)
Lemma vunglue_at_env n a rho rho' delta wf g :
  vunglue_at n a rho delta wf g = vunglue_at n a rho' delta wf g.
Proof. destruct n; reflexivity. Qed.
