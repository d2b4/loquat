(** The laws of SubstOrder.v's order of C4's readings up to a
    substitution of terms: its preservation by renaming of readings,
    its environments under a stage, the binders of a term and of a
    dimension variable, renaming and a single substitution, and its
    preservation by the normal form at [bool], C1b's stuck composition
    at [bool] and the tube read as a path. Part (n3d8h3c1) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's SubstOrderLaws.v
    (CartesianCircle). Departures: the clause at the codes, as
    SubstOrder.v's; C3's laws of reflection, the projections and
    [unglue] are not here, since C4's reflection and projections are by
    fuel (Evaluation.v), so they join the induction on the fuel, as they
    do in C4's EvalSimilar.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.SubstOrder, CartesianUniverses.EvalRen,
    CartesianUniverses.EvalStage, CartesianUniverses.ReadingLaws,
    CartesianInterval.Faces, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianUniverses Require Export SubstOrder.
From Loquat.CartesianUniverses Require Import EvalRen EvalStage ReadingLaws.

(** * Renaming of readings *)

Lemma rsub_ren g zeta b : forall a, rsub g a b -> rsub g (rd_ren zeta a) (rd_ren zeta b).
Proof.
  induction b as [t | A rho IH delta e | t rho IH delta | b1 IH1 b2 IH2 | f IH | b IH | r r' c t IHt u IHu | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | a1 a2 | f0 | a0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |] H;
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

Lemma rsub_stuck g r r' a t t' b b' :
  vsub g t t' -> rsub g b b' -> rsub g (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; apply rsub_of_rle; unfold rstuck.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I].
  destruct (rsys _ _) as [T |] eqn:ET; [| exact I].
  assert (Hf : forall e x, rnfo (t (dup (face_mgu e))) = Some x ->
                 rnfo (t' (dup (face_mgu e))) = Some x)
    by (intros e x; apply rnfo_sub with g, Ht).
  rewrite (rnfo_sub _ _ _ _ Hb Eb), (rsys_le _ _ _ _ Hf ET).
  erewrite forallb_in_ext; [apply rle_refl |].
  intros e Hin; pose proof (rsys_some _ _ _ ET e Hin) as Hn.
  destruct (rnfo (t (dup (face_mgu e)))) eqn:E; [| contradiction].
  now rewrite (Hf _ _ E).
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
