(** The normal parts of a Glue type glued to a closure of C4's gluing
    family (Gluing.v), off its cofibration, which [no_unglue] and [nf_glue]
    name: the closure reads as a chain of its [T] and a system of its
    equivalence at the faces of its cofibration, and its base; the parts
    of the clause (GluingClauses.v) are related to them, the equivalence's
    given reification at it. Part (n4c4b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReifyTy.v and
    GluingReflectionLaws.v (CartesianCircle), whose [rbsys_ty_nftysys] and
    [rbsys_nfsys] it restates, over the clauses of GluingClauses.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingParts,
    CartesianUniverses.NbeRbPi,
    CartesianInterval.Decision, CartesianInterval.Faces,
    CartesianInterval.FacesCanon, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Faces FacesCanon.
From Loquat.CartesianUniverses Require Export GluingParts.
From Loquat.CartesianUniverses Require Import NbeRbPi.
Import ListNotations.

(** * Systems *)

Lemma rbsys_ty_nftysys Gamma T rb es S0 :
  (forall e, In e es -> proper e = true) ->
  (forall e X, In e es -> rb e = Some X ->
     nfty_of (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) X) ->
  rbsys_ty rb es = Some S0 -> nftysys_of Gamma T es S0.
Proof.
  revert S0; induction es as [| e es IH]; intros S0 Hp He Hs; cbn [rbsys_ty] in Hs.
  - injection Hs as <-; apply nts_nil.
  - destruct (rb e) as [X |] eqn:HX; [| discriminate].
    destruct (rbsys_ty rb es) as [S' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply nts_cons; [now apply Hp; left | exact (He e X (or_introl eq_refl) HX) |].
    apply IH; [intros e' H; apply Hp; now right | intros e' X' H; apply He; now right | reflexivity].
Qed.

Lemma rbsys_nfsys Gamma T u rb es s :
  (forall e, In e es -> proper e = true) ->
  (forall e n, In e es -> rb e = Some n ->
     nf_of (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) (tm_dsubst (face_mgu e) u) n) ->
  rbsys rb es = Some s -> nfsys_of Gamma T u (fun c => c) face_mgu es s.
Proof.
  revert s; induction es as [| e es IH]; intros s Hp He Hs; cbn [rbsys] in Hs.
  - injection Hs as <-; apply ns_nil.
  - destruct (rb e) as [n |] eqn:Hn; [| discriminate].
    destruct (rbsys rb es) as [s' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply ns_cons; [now apply Hp; left | exact (He e n (or_introl eq_refl) Hn) |].
    apply IH; [intros e' H; apply Hp; now right | intros e' n' H; apply He; now right | reflexivity].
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
    by (intros e He; exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He))).
  destruct (crbty_glue_inv _ _ _ _ _ _ _ Hoff Hr) as (m & S' & s & X & -> & E1 & E2 & E3).
  exists S', s, X; split; [reflexivity |].
  destruct (ccanon_entails _ _ Ha1 Ha2 Hoff) as [H1 H2].
  apply ng_parts; [exact Hw | | exact H1 | exact H2 | | |].
  - intros H; pose proof (decide_agree _ _ Ha1 Ha2) as Ag.
    rewrite (decide_complete _ _ H), Hoff in Ag; discriminate.
  - refine (rbsys_ty_nftysys _ _ _ _ _ (faces_proper _) _ E1).
    intros e Y He EY.
    destruct (Pt _ (Hc _ He)) as [Pe _].
    pose proof (cereg_shift (face_mgu e) _ Gr) as Gre.
    exact (proj1 (tyof_read _ _ _ _ _ _ Gre (glu_tyof _ _ _ _ _ _ _ (HT _ (Hc _ He)) Gre _ _ Pe)
      (crbty_venv _ _ _ _ _ _ EY))).
  - refine (rbsys_nfsys _ _ _ _ _ _ (faces_proper _) _ E2).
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
  exists S', s, X; exact (conj Hr (conj Ng Hb)).
Qed.

(** * Examples *)

(** At no faces, the chain and the system are empty. *)
Example rbsys_ty_nil Gamma T : nftysys_of Gamma T [] TBool.
Proof.
  apply (rbsys_ty_nftysys _ _ (fun _ => None) [] TBool); [intros _ [] | intros _ _ [] | reflexivity].
Qed.
