(** The formation laws of validity at every substitution of dimensions
    ([ckv], NbeKanValid.v) in C5's completeness model, from the parts:
    at booleans, the circle and the universes, at Π, Σ and path types,
    and at two Glue types. NbeKanValidEquiv.v's [ckv_pi], [ckv_sigma]
    and [ckv_path] take the pair's equality as a premise; these give
    it. Where the left cofibration holds under [φ], [ckv] reads the
    left Glue type as its [T], and the right one is its [T'] there, by
    its head under [φ]; elsewhere neither cofibration holds under [φ],
    and the parts are the clause. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeValidForm.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanValidEquiv NbeSemEquiv.
From Loquat.CartesianTarget Require Import NbeSemPath NbeSemS1 NbeSemEl ComGlueLaws.
Import ListNotations.

(** * Formation *)

Lemma ckv_bool phi Gamma : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  ckv phi Gamma TBool TBool.
Proof. intros H; split; [intros zeta; exact (csem_bool _ _ (H zeta)) | exact I]. Qed.

Lemma ckv_s1 phi Gamma : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  ckv phi Gamma TS1 TS1.
Proof. intros H; split; [intros zeta; exact (csem_s1 _ _ (H zeta)) | exact I]. Qed.

Lemma ckv_univ phi Gamma l : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  ckv phi Gamma (TU l) (TU l).
Proof. intros H; split; [intros zeta; exact (csem_univ _ _ _ (H zeta)) | exact I]. Qed.

Lemma ckv_pi_parts phi Gamma A A' B B' : ckv phi Gamma A A' -> ckv phi (A :: Gamma) B B' ->
  ckv phi Gamma (TPi A B) (TPi A' B').
Proof.
  intros HA HB; apply ckv_pi; [| assumption | assumption].
  exact (csv_pi _ _ _ _ _ _ (ckv_csv _ _ _ _ HA) (ckv_csv _ _ _ _ HB)).
Qed.

Lemma ckv_sigma_parts phi Gamma A A' B B' : ckv phi Gamma A A' -> ckv phi (A :: Gamma) B B' ->
  ckv phi Gamma (TSigma A B) (TSigma A' B').
Proof.
  intros HA HB; apply ckv_sigma; [intros zeta | assumption | assumption].
  exact (csem_ty_sigma _ _ _ _ _ _ (ckv_csv _ _ _ _ HA zeta) (ckv_csv _ _ _ _ HB zeta)).
Qed.

Lemma ckv_path_parts phi Gamma A A' a0 a0' a1 a1' : ckv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0)
     (tm_dsubst zeta a0') (ty_dsubst zeta (ty_dsubst1 d0 A))) ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1)
     (tm_dsubst zeta a1') (ty_dsubst zeta (ty_dsubst1 d1 A))) ->
  ckv phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros HA H0 H1; apply ckv_path; [intros zeta | exact HA].
  specialize (H0 zeta); specialize (H1 zeta); rewrite ty_dsubst_dsubst1 in H0, H1.
  pose proof (ckv_csv _ _ _ _ HA (dup zeta)) as H.
  rewrite <- CartesianInterval_Conj.Stability.cshift_ctx_dsubst, <- dshift_ctx_dsubst in H.
  exact (csem_ty_path _ _ _ _ _ _ _ _ H H0 H1).
Qed.

(** Two Glue types with equivalent cofibrations and valid parts. *)
Lemma ckv_glue phi Gamma a a' T T' f f' B B' :
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  ckv (a :: phi) Gamma T T' -> ckv phi Gamma B B' ->
  (forall zeta, csem_tm_eq (map (csubst zeta) (a :: phi)) (dctx zeta Gamma)
     (tm_dsubst zeta f) (tm_dsubst zeta f') (ty_dsubst zeta (equiv T B))) ->
  ckv phi Gamma (TGlue a T f B) (TGlue a' T' f' B').
Proof.
  intros Ha Ha' HT HB Hf.
  assert (H : csv phi Gamma (TGlue a T f B) (TGlue a' T' f' B')).
  { intros zeta; cbn [ty_dsubst].
    pose proof (Hf zeta) as Hz; rewrite ty_dsubst_equiv in Hz.
    pose proof (csv_equiv _ _ _ _ _ _ (ckv_csv _ _ _ _ HT)
      (csv_le _ _ _ _ _ (CartesianInterval_Conj.Stability.cof_le_tl _ _) (ckv_csv _ _ _ _ HB)) zeta) as HE.
    rewrite !ty_dsubst_equiv in HE.
    exact (csem_ty_glue _ _ _ _ _ _ _ _ _ _ (CartesianInterval_Conj.Stability.entails_subst _ _ Ha zeta)
      (CartesianInterval_Conj.Stability.entails_subst _ _ Ha' zeta) (ckv_csv _ _ _ _ HT zeta) Hz (ckv_csv _ _ _ _ HB zeta)). }
  split; [exact H |]; cbn [ckv ty_head_at].
  destruct (decide phi a) eqn:Hd.
  - pose proof (decide_sound _ _ Hd) as Hp.
    pose proof (CartesianInterval_Conj.Stability.entails_cut _ _ _ Hp Ha) as Hp'.
    apply (ckv_head_r _ _ _ _ _ (ckv_le _ _ _ _ _ (CartesianInterval_Conj.Stability.cof_le_cut _ _ Hp) HT)).
    + cbn [ty_head_at]; rewrite (decide_complete _ _ Hp'); reflexivity.
    + exact (csv_sym _ _ _ _ (csv_glue_face _ _ _ _ _ _ (csv_wf_r _ _ _ _ H) Hp')).
  - destruct (decide phi a') eqn:Hd'.
    + rewrite (decide_complete _ _ (CartesianInterval_Conj.Stability.entails_cut _ _ _ (decide_sound _ _ Hd') Ha')) in Hd.
      discriminate.
    + exact (Logic.conj Ha (Logic.conj Ha' (Logic.conj HT (Logic.conj HB Hf)))).
Qed.
