(** Laws of C4's readings: the order of FuelOrder.v is a preorder and
    its symmetric part [req] an equivalence; renaming of readings is
    extensional, has an identity and composes, up to [req]; and
    evaluation and readback at one fuel respect equivalent environments
    and stages equal pointwise; and readings are equivalent when their
    parts are, and only then.

    Source: Written here, following C3's ReadingLaws.v
    (CartesianCircle), with codes [RCode], and through it C2's, C1c's
    and C1b's: readings hold Coq functions and no function
    extensionality is assumed, so readings are compared as a setoid,
    [req] being the order in both directions, and extensionality of
    evaluation is the monotonicity of Fuel.v at one fuel. C3's
    departures stay. Departure for the universes: reflection and the
    projections are by fuel (Evaluation.v), so their laws here take
    the fuel, and readback of codes is extensional too.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Fuel, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.ContextLaws.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export Fuel.
From Loquat.CartesianUniverses Require Import SyntaxLaws ContextLaws.

(** * The order is a preorder *)

Lemma rle_trans a b c : rle a b -> rle b c -> rle a c.
Proof.
  revert b c; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta |];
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
  - destruct b; try contradiction; destruct c; try contradiction; eauto.
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab as (-> & -> & -> & Ht1 & Hu1), Hbc as (-> & -> & -> & Ht2 & Hu2).
    repeat split; intros sigma; [eapply IHt | eapply IHu]; eauto.
  - destruct b; try contradiction; destruct c; try contradiction.
    destruct Hab as (-> & Hd1 & H1), Hbc as (-> & Hd2 & H2).
    repeat split; [intros i; now rewrite Hd1 | intros k sigma; eapply IH; eauto].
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
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta |]; simpl.
  - rewrite tm_ren_comp; apply req_refl.
  - rewrite tm_ren_comp; split; simpl; repeat split; auto;
      intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - destruct IH; split; simpl; auto.
  - split; simpl; repeat split; intros sigma; first [apply IHt | apply IHu].
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - apply req_refl.
Qed.

Lemma rd_ren_ext xi zeta a : (forall n, xi n = zeta n) -> req (rd_ren xi a) (rd_ren zeta a).
Proof.
  intros H.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta |]; simpl.
  - rewrite (tm_ren_ext t xi zeta H); apply req_refl.
  - rewrite (tm_ren_ext e xi zeta H); split; simpl; repeat split; auto;
      intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - destruct IH; split; simpl; auto.
  - split; simpl; repeat split; intros sigma; first [apply IHt | apply IHu].
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - apply req_refl.
Qed.

Lemma rd_ren_id a : req (rd_ren (fun n => n) a) a.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' ca t IHt u IHu
                   | A rho IH delta |]; simpl.
  - rewrite tm_ren_id; apply req_refl.
  - rewrite tm_ren_id; split; simpl; repeat split; auto; intros k sigma; apply IH.
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - destruct IH1, IH2; split; simpl; auto.
  - split; simpl; intros r; apply IH.
  - destruct IH; split; simpl; auto.
  - split; simpl; repeat split; intros sigma; first [apply IHt | apply IHu].
  - split; simpl; repeat split; auto; intros k sigma; apply IH.
  - apply req_refl.
Qed.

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

Corollary readback_code_ext n l A rho rho' delta delta' :
  env_req rho rho' -> seq delta delta' ->
  readback_code n l A rho delta = readback_code n l A rho' delta'.
Proof.
  intros Hr Hd; destruct (readback_code n l A rho delta) as [x |] eqn:E1.
  - symmetry; eapply readback_code_le; [apply le_n | apply env_req_le, Hr | exact Hd | exact E1].
  - destruct (readback_code n l A rho' delta') as [y |] eqn:E2; [| reflexivity].
    rewrite <- E1; eapply readback_code_le;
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

Lemma req_unglue n a b : req a b -> req (vunglue n a) (vunglue n b).
Proof. intros []; split; apply vunglue_le; auto. Qed.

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

Lemma rnfo_req a b : req a b -> rnfo a = rnfo b.
Proof.
  intros H; destruct (rnfo a) as [x |] eqn:E.
  - symmetry; exact (rnfo_le _ _ _ (proj1 H) E).
  - destruct (rnfo b) as [y |] eqn:E'; [| reflexivity].
    rewrite <- E; exact (rnfo_le _ _ _ (proj2 H) E').
Qed.
