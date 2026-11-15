(** The normal parts of a Glue type glued to a closure of C5's gluing family
    (Gluing.v), off its cofibration, which [no_unglue] and [nf_glue] name:
    the closure reads as a chain of its [T] and a system of its equivalence
    at the faces of its cofibration, and its base; the parts of the clause
    (GluingClauses.v) are related to them, the equivalence's given
    reification at it. Part (n5d2) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingPartsGlue.v
    (CartesianUniverses). Departures: the faces of a cofibration are
    clauses, consistent by [faces_canonical] ([faces_ok]), and a system over
    them is C5's ([nftysys_of], [nfsys_of]); the canonical cofibration's
    equivalence is C1a-Conj's [ccanon_entails], composed by
    [entails_one_trans] (GluingS1Per.v).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require FacesStages.
From Loquat.CartesianTarget Require Export GluingParts.
From Loquat.CartesianTarget Require Import GluingS1Per NbeRbPi.
Import ListNotations.

(** * Systems *)

(** A clause of a cofibration's faces is consistent. *)
Lemma faces_ok a C : In C (faces a) -> clause_ok C = true.
Proof. intros H; exact (proj1 (faces_canonical _ _ H)). Qed.

Lemma rbsys_ty_nftysys Gamma T rb Cs S0 :
  (forall C, In C Cs -> clause_ok C = true) ->
  (forall C X, In C Cs -> rb C = Some X ->
     nfty_of (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) T) X) ->
  rbsys_ty rb Cs = Some S0 -> nftysys_of Gamma T Cs S0.
Proof.
  revert S0; induction Cs as [| C Cs IH]; intros S0 Hp He Hs; cbn [rbsys_ty] in Hs.
  - injection Hs as <-; apply nts_nil.
  - destruct (rb C) as [X |] eqn:HX; [| discriminate].
    destruct (rbsys_ty rb Cs) as [S' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply nts_cons; [now apply Hp; left | exact (He C X (or_introl eq_refl) HX) |].
    apply IH; [intros C' H; apply Hp; now right | intros C' X' H; apply He; now right | reflexivity].
Qed.

Lemma rbsys_nfsys Gamma T u rb Cs s :
  (forall C, In C Cs -> clause_ok C = true) ->
  (forall C n, In C Cs -> rb C = Some n ->
     nf_of (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) T) (tm_dsubst (face_mgu C) u) n) ->
  rbsys rb Cs = Some s -> nfsys_of Gamma T u Cs s.
Proof.
  revert s; induction Cs as [| C Cs IH]; intros s Hp He Hs; cbn [rbsys] in Hs.
  - injection Hs as <-; apply ns_nil.
  - destruct (rb C) as [n |] eqn:Hn; [| discriminate].
    destruct (rbsys rb Cs) as [s' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply ns_cons; [now apply Hp; left | exact (He C n (or_introl eq_refl) Hn) |].
    apply IH; [intros C' H; apply Hp; now right | intros C' n' H; apply He; now right | reflexivity].
Qed.

(** * What a Glue type's closure reads as *)

Lemma crbty_glue_inv a T f B rho delta N : decide [] (csubst delta a) = false ->
  crbty (TGlue a T f B) rho delta N ->
  exists m S' s X, N = TGlue (ccanon (csubst delta a)) S' s X /\
    rbsys_ty (fun e => readback_ty m T (venv (face_mgu e) (cat rho (S m))) (dcomp (face_mgu e) delta))
      (faces (csubst delta a)) = Some S' /\
    rbsys (fun e => readback m (equiv T B) (venv (face_mgu e) (cat rho (S m))) (dcomp (face_mgu e) delta)
                      (eval m f (venv (face_mgu e) (cat rho (S m))) (dcomp (face_mgu e) delta)))
      (faces (csubst delta a)) = Some s /\
    readback_ty m B (cat rho (S m)) delta = Some X.
Proof.
  intros E ([| m] & Hm); [discriminate |]; cbn [readback_ty] in Hm; rewrite E in Hm.
  destruct (rbsys_ty _ _) as [S' |] eqn:E1; [| discriminate].
  destruct (rbsys _ _) as [s |] eqn:E2; [| discriminate].
  destruct (readback_ty m B _ _) as [X |] eqn:E3; [| discriminate].
  injection Hm as <-; exists m, S', s, X; repeat split; assumption.
Qed.

(** A reading at a face is a reading of the closure at its stage. *)
Lemma crbty_venv T rho sigma delta m X :
  readback_ty m T (venv sigma (cat rho (S m))) delta = Some X -> crbty T (cenv_shift sigma rho) delta X.
Proof.
  intros H; exists (S m).
  exact (readback_ty_le _ _ _ _ _ _ _ _ (le_S _ _ (le_n _)) (env_le_refl _) (seq_refl _) H).
Qed.

Lemma crb_venv_eval A f rho sigma delta m t :
  readback m A (venv sigma (cat rho (S m))) delta (eval m f (venv sigma (cat rho (S m))) delta) = Some t ->
  crb A (cenv_shift sigma rho) delta (ceval f (cenv_shift sigma rho) delta) t.
Proof.
  intros H; exists (S m).
  refine (readback_le m (S m) A _ _ delta delta _ _ t (le_S _ _ (le_n _)) (env_le_refl _) (seq_refl _) _ H).
  intros s'; apply eval_le; [exact (le_S _ _ (le_n _)) | apply env_le_refl].
Qed.

(** * The parts *)

(** A Glue type's parts, off its cofibration, are related to the parts
    the closure reads, given reification at its equivalence. *)
Lemma gglue_parts_read l G a T f B rho delta (PB : stage -> gtype) (EB : stage -> gterm)
    (PT : stage -> gtype) (ET : stage -> gterm) EF Gamma a' T' f' B' N :
  cereg rho -> decide [] (csubst delta a) = false ->
  (forall s, glu_ l G B (cenv_shift s rho) (dcomp s delta) (PB s) (EB s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     glu_ l G T (cenv_shift s rho) (dcomp s delta) (PT s) (ET s)) ->
  wf_ty [] Gamma (TGlue a' T' f' B') ->
  crbty (TGlue a T f B) rho delta N ->
  gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' ->
  exists S' s X, N = TGlue (ccanon (csubst delta a)) S' s X /\
    nfglue_of Gamma a' T' f' B' (faces (csubst delta a)) S' s X.
Proof.
  intros Gr Hoff HB HT Hw Hr (Ha1 & Ha2 & Pb & Pt).
  assert (Hc : forall e, In e (faces (csubst delta a)) -> decide [] (csubst (dcomp (face_mgu e) delta) a) = true)
    by (intros e He; exact (proj2 (FacesStages.decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He))).
  destruct (crbty_glue_inv _ _ _ _ _ _ _ Hoff Hr) as (m & S' & s & X & -> & E1 & E2 & E3).
  exists S', s, X; split; [reflexivity |].
  pose proof (entails_one_trans _ _ _ Ha1 (proj1 (ccanon_entails _ Hoff))) as H1.
  pose proof (entails_one_trans _ _ _ (proj2 (ccanon_entails _ Hoff)) Ha2) as H2.
  apply ng_parts; [exact Hw | | exact H1 | exact H2 | | |].
  - intros H; pose proof (decide_agree _ _ Ha1 Ha2) as Ag.
    rewrite (decide_complete _ _ H), Hoff in Ag; discriminate.
  - refine (rbsys_ty_nftysys _ _ _ _ _ (faces_ok _) _ E1).
    intros e Y He EY.
    destruct (Pt _ (Hc _ He)) as [Pe _].
    pose proof (cereg_shift (face_mgu e) _ Gr) as Gre.
    exact (proj1 (tyof_read _ _ _ _ _ _ Gre (glu_tyof _ _ _ _ _ _ _ (HT _ (Hc _ He)) Gre _ _ Pe)
      (crbty_venv _ _ _ _ _ _ EY))).
  - refine (rbsys_nfsys _ _ _ _ _ _ (faces_ok _) _ E2).
    intros e t He Et; destruct (Pt _ (Hc _ He)) as (_ & _ & _ & Pn).
    exact (gequiv_nf_read _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) Pn (crb_venv_eval _ _ _ _ _ _ _ Et)).
  - pose proof (Pb dvar) as P0; rewrite ty_dsubst_id, dctx_id in P0.
    pose proof (cereg_shift dvar _ Gr) as G0.
    refine (proj1 (tyof_read _ _ _ _ _ _ G0 (glu_tyof _ _ _ _ _ _ _ (HB dvar) G0 _ _ P0) _)).
    refine (crbty_ext _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) (seq_sym _ _ (dcomp_id_l _)) _).
    exists (S m); exact (readback_ty_le _ _ _ _ _ _ _ _ (le_S _ _ (le_n _)) (env_le_refl _) (seq_refl _) E3).
Qed.

Lemma gglue_parts_nf l G a T f B rho delta (PB : stage -> gtype) (EB : stage -> gterm)
    (PT : stage -> gtype) (ET : stage -> gterm) EF Gamma a' T' f' B' :
  cereg rho -> decide [] (csubst delta a) = false ->
  (forall s, glu_ l G B (cenv_shift s rho) (dcomp s delta) (PB s) (EB s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     glu_ l G T (cenv_shift s rho) (dcomp s delta) (PT s) (ET s)) ->
  tyof (TGlue a T f B) rho delta Gamma (TGlue a' T' f' B') ->
  gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' ->
  exists S' s X, crbty (TGlue a T f B) rho delta (TGlue (ccanon (csubst delta a)) S' s X) /\
    nfglue_of Gamma a' T' f' B' (faces (csubst delta a)) S' s X /\
    nbety Gamma (TGlue a' T' f' B') (TGlue (ccanon (csubst delta a)) S' s X).
Proof.
  intros Gr Hoff HB HT (N & Hr & Hn & Hb) Hp.
  destruct (gglue_parts_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Hoff HB HT (nfty_of_wf _ _ _ Hn) Hr Hp)
    as (S' & s & X & -> & Ng).
  exists S', s, X; exact (Logic.conj Hr (Logic.conj Ng Hb)).
Qed.

(** * Examples *)

(** At no faces, the chain and the system are empty. *)
Example rbsys_ty_nil Gamma T : nftysys_of Gamma T [] TBool.
Proof.
  apply (rbsys_ty_nftysys _ _ (fun _ => None) [] TBool); [intros _ [] | intros _ _ [] | reflexivity].
Qed.
