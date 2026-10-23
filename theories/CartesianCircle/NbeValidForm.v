(** The formation laws of validity at every substitution of dimensions
    ([ckv], NbeKanValid.v) in C3's completeness model: at booleans, Π,
    Σ and path types as in C1c, at the circle as at booleans, and at
    two Glue types from their parts.
    Where the left cofibration holds under [φ], [ckv] reads the left
    Glue type as its [T], and the right one is its [T'] there, by its
    head under [φ]; elsewhere neither cofibration holds under [φ], and
    the parts are the clause. A line valid at every substitution of
    dimensions is valid at each of its instances.

    Source: Written here, following C2's NbeValidForm.v
    (CartesianGlue), with the circle's case, after C1c's NbeValid.v
    (CartesianPiSigma), § Formation, for the Glue types of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (p. 448), read
    in the completeness model of NbePer.v at judgment level
    (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeValidSym, CartesianCircle.NbeSemGlueTy,
    CartesianCircle.NbeSemPath, CartesianCircle.NbeSemS1,
    CartesianCircle.NbeKanValidDsubst,
    CartesianCircle.ContextLaws, CartesianCircle.ComGlueLaws,
    CartesianCircle.SyntaxLaws, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianCircle Require Export NbeValidSym.
From Loquat.CartesianCircle Require Import NbeSemGlueTy NbeSemPath NbeSemS1 NbeKanValidDsubst ContextLaws
  ComGlueLaws SyntaxLaws.
Import ListNotations.

(** * Formation *)

Lemma ckv_bool phi Gamma : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  ckv phi Gamma TBool TBool.
Proof. intros H; split; [intros zeta; exact (csem_bool _ _ (H zeta)) | exact I]. Qed.

Lemma ckv_s1 phi Gamma : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  ckv phi Gamma TS1 TS1.
Proof. intros H; split; [intros zeta; exact (csem_s1 _ _ (H zeta)) | exact I]. Qed.

Lemma ckv_pi phi Gamma A A' B B' : ckv phi Gamma A A' -> ckv phi (A :: Gamma) B B' ->
  ckv phi Gamma (TPi A B) (TPi A' B').
Proof.
  intros HA HB; split; [| split; assumption].
  exact (csv_pi _ _ _ _ _ _ (ckv_csv _ _ _ _ HA) (ckv_csv _ _ _ _ HB)).
Qed.

Lemma ckv_sigma phi Gamma A A' B B' : ckv phi Gamma A A' -> ckv phi (A :: Gamma) B B' ->
  ckv phi Gamma (TSigma A B) (TSigma A' B').
Proof.
  intros HA HB; split; [| split; assumption]; intros zeta.
  exact (csem_ty_sigma _ _ _ _ _ _ (ckv_csv _ _ _ _ HA zeta) (ckv_csv _ _ _ _ HB zeta)).
Qed.

Lemma ckv_path phi Gamma A A' a0 a0' a1 a1' : ckv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0)
     (tm_dsubst zeta a0') (ty_dsubst zeta (ty_dsubst1 d0 A))) ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1)
     (tm_dsubst zeta a1') (ty_dsubst zeta (ty_dsubst1 d1 A))) ->
  ckv phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros HA H0 H1; split; [| exact HA]; intros zeta.
  specialize (H0 zeta); specialize (H1 zeta); rewrite ty_dsubst_dsubst1 in H0, H1.
  pose proof (ckv_csv _ _ _ _ HA (dup zeta)) as H.
  rewrite <- Stability.cshift_ctx_dsubst, <- dshift_ctx_dsubst in H.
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
    exact (csem_ty_glue _ _ _ _ _ _ _ _ _ _ (Stability.entails_subst _ _ Ha zeta)
      (Stability.entails_subst _ _ Ha' zeta) (ckv_csv _ _ _ _ HT zeta) Hz (ckv_csv _ _ _ _ HB zeta)). }
  split; [exact H |]; cbn [ckv ty_head_at].
  destruct (decide phi a) eqn:Hd.
  - pose proof (decide_sound _ _ Hd) as Hp.
    pose proof (Stability.entails_cut _ _ _ Hp Ha) as Hp'.
    apply (ckv_head_r _ _ _ _ _ (ckv_le _ _ _ _ _ (Stability.cof_le_cut _ _ Hp) HT)).
    + cbn [ty_head_at]; rewrite (decide_complete _ _ Hp'); reflexivity.
    + exact (csv_sym _ _ _ _ (csv_glue_face _ _ _ _ _ _ (csv_wf_r _ _ _ _ H) Hp')).
  - destruct (decide phi a') eqn:Hd'.
    + rewrite (decide_complete _ _ (Stability.entails_cut _ _ _ (decide_sound _ _ Hd') Ha')) in Hd.
      discriminate.
    + exact (conj Ha (conj Ha' (conj HT (conj HB Hf)))).
Qed.

(** * Instances *)

(** The instance of a valid line at a direction. *)
Lemma ckv_dsubst1 phi Gamma A A' r : ckv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  ckv phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r A').
Proof.
  intros K; pose proof (ckv_dsubst _ (dscons r dvar) _ _ _ K) as H.
  rewrite Stability.cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H; exact H.
Qed.
