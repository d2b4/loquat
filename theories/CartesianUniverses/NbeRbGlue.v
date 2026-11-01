(** Readback, eventual definedness and type readback in C4's
    completeness model at Glue types (C4's Norm, part (n3d7b3d1),
    docs/plans/c4-norm.md): where its cofibration holds, a Glue type
    reads back as its [T], with one fuel more; off it, an element reads
    back as [glue] of the system of its readbacks at [T] at the faces of
    the cofibration and of its [unglue]'s readback at the base, and the
    type as [TGlue] of its base's readback.

    Source: Written here, following C3's NbeGlueGlue.v (CartesianCircle),
    whose [crbsys], [crbsys_agree], [crb_glue_off], [crb_glue] and
    [cdef_glue] it restates; readback where the cofibration holds is
    NbeReflectBool.v's [crb_glue_on]. Departures:
    - C3's statements at a type take every closure equal to it; C4's
      are at the premises of a derivation of [teq_] at a Glue type: at
      [teq_glue], from readback at the base and at [T] at the later
      stages where the cofibration holds, with the [unglue]s
      interchanged by the derivation's premise; at [teq_glue_l] and
      [teq_glue_r], from readback at [T] on the side whose cofibration
      holds.
    - Type readback, which C3 does not state at one type, reads a Glue
      type off its cofibration as [TGlue] with placeholders for [T] and
      the equivalence (Evaluation.v's [readback_ty]), from its base's
      readback.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflectBool, CartesianUniverses.NbeS1Agree,
    CartesianUniverses.Fuel, CartesianInterval.Faces, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianUniverses Require Import Fuel NbeS1Agree.
From Loquat.CartesianUniverses Require Export NbeReflectBool.
Import ListNotations.

(** * Cofibrations written by their faces *)

Lemma ccanon_agree a a' delta delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  ccanon (csubst delta a) = ccanon (csubst delta' a').
Proof. intros H; unfold ccanon; f_equal; apply faces_agree, H. Qed.

(** * Readback where the cofibration holds *)

Lemma crbty_glue_on a T f B rho delta X : cereg rho ->
  decide [] (csubst delta a) = true -> crbty T rho delta X -> crbty (TGlue a T f B) rho delta X.
Proof.
  intros G E (m & Hm); exists (S m); simpl; rewrite E.
  refine (readback_ty_le m m _ _ _ _ _ _ (le_n m) _ (seq_refl _) Hm).
  intros k; apply (cereg_mono _ G); lia.
Qed.

(** * The system of readbacks at the faces *)

(** The system of readbacks at the faces [es], at some fuel. *)
Definition crbsys (A : ty) (rho : cenv) (delta : stage) (c : comp) (es : list eqn) (s : tm)
  : Prop :=
  exists m, rbsys (fun e => readback m A (venv (face_mgu e) (cat rho m))
                             (dcomp (face_mgu e) delta) (vshift (face_mgu e) (c m))) es
            = Some s.

Lemma crbsys_up A rho delta c es s m0 m m' : cereg rho -> creg c -> m0 <= m -> m <= m' ->
  rbsys (fun e => readback m0 A (venv (face_mgu e) (cat rho m0))
                    (dcomp (face_mgu e) delta) (vshift (face_mgu e) (c m0))) es = Some s ->
  rbsys (fun e => readback m A (venv (face_mgu e) (cat rho m'))
                    (dcomp (face_mgu e) delta) (vshift (face_mgu e) (c m'))) es = Some s.
Proof.
  intros G Rc H0 H1; apply rbsys_mono; intros e x; apply readback_le; [exact H0 | | apply seq_refl |].
  - intros k; apply vle_shift, (cereg_mono _ G); lia.
  - apply vle_shift, (proj1 Rc); lia.
Qed.

(** Readbacks that agree at each face give systems that agree. *)
Lemma crbsys_agree T rho delta T' rho' delta' c c' es :
  cereg rho -> cereg rho' -> creg c -> creg c' ->
  (forall e, In e es -> exists t,
     crb T (cenv_shift (face_mgu e) rho) (dcomp (face_mgu e) delta) (comp_shift (face_mgu e) c) t /\
     crb T' (cenv_shift (face_mgu e) rho') (dcomp (face_mgu e) delta')
       (comp_shift (face_mgu e) c') t) ->
  exists s, crbsys T rho delta c es s /\ crbsys T' rho' delta' c' es s.
Proof.
  intros G G' Rc Rc' H; induction es as [| e es IH].
  { exists abort; split; exists 0; reflexivity. }
  destruct IH as (s & (m1 & H1) & (m1' & H1')); [intros e' He'; apply H; right; exact He' |].
  destruct (H e (or_introl eq_refl)) as (t & (m2 & H2) & (m2' & H2')).
  exists (tsplit (eqc e) t (disj es) s); split.
  - exists (Nat.max m1 m2); cbn [rbsys].
    rewrite (crbsys_up _ _ _ _ _ s m1 _ _ G Rc (Nat.le_max_l _ _) (le_n _) H1).
    erewrite (readback_le m2 (Nat.max m1 m2) _ _ _ _ _ _ _ t (Nat.le_max_r _ _));
      [reflexivity | | apply seq_refl | | exact H2].
    + intros k; apply vle_shift, (cereg_mono _ G); lia.
    + apply vle_shift, (proj1 Rc); lia.
  - exists (Nat.max m1' m2'); cbn [rbsys].
    rewrite (crbsys_up _ _ _ _ _ s m1' _ _ G' Rc' (Nat.le_max_l _ _) (le_n _) H1').
    erewrite (readback_le m2' (Nat.max m1' m2') _ _ _ _ _ _ _ t (Nat.le_max_r _ _));
      [reflexivity | | apply seq_refl | | exact H2'].
    + intros k; apply vle_shift, (cereg_mono _ G'); lia.
    + apply vle_shift, (proj1 Rc'); lia.
Qed.

(** * Readback off the cofibration *)

(** Off the cofibration, readback is [glue] of the system of the
    readbacks at the faces of the cofibration and of the readback of
    the [unglue] at the base. *)
Lemma crb_glue_off a T f B rho delta c s u : cereg rho -> creg c ->
  decide [] (csubst delta a) = false ->
  crbsys T rho delta c (faces (csubst delta a)) s ->
  crb B rho delta (cunglue a rho delta (ceval f rho delta) c) u ->
  crb (TGlue a T f B) rho delta c (glue (ccanon (csubst delta a)) s u).
Proof.
  intros G Rc E (m0 & Hs) (m1 & Hm); exists (S (Nat.max m0 m1)); simpl; rewrite E.
  set (m := Nat.max m0 m1) in *.
  rewrite (crbsys_up _ _ _ _ _ s m0 m (S m) G Rc (Nat.le_max_l _ _) (le_S _ _ (le_n _)) Hs).
  assert (Hr : env_le (cat rho m1) (cat rho (S m))) by (intros k; apply (cereg_mono _ G); lia).
  unfold cunglue, ceval in Hm.
  erewrite (readback_le m1 m B (cat rho m1) (cat rho (S m)) delta delta); [reflexivity | lia
    | exact Hr | apply seq_refl | | exact Hm].
  apply vunglue_at_le; [lia | exact Hr | apply seq_refl | | apply (proj1 Rc); lia].
  intros sigma; apply eval_le; [lia | exact Hr].
Qed.

(** * Readback, definedness and type readback at a Glue type *)

(** At [teq_glue]: both cofibrations fail, hold at the same later
    stages, and the [unglue]s interchange. *)
Lemma crb_glue a T f B rho delta a' T' f' B' rho' delta' (RB0 : crel) (RT : stage -> crel) R :
  cereg rho -> cereg rho' ->
  decide [] (csubst delta a) = false -> decide [] (csubst delta' a') = false ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  (forall c c', creg c -> creg c' ->
     RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c') ->
     (forall s, decide [] (csubst (dcomp s delta) a) = true ->
        RT s (comp_shift s c) (comp_shift s c')) ->
     RB0 (cunglue a rho delta (ceval f rho delta) c)
       (cunglue a' rho' delta' (ceval f' rho' delta') c')) ->
  releq R (fun c c' => creg c /\ creg c' /\
    RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c') /\
    forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
      RT sigma (comp_shift sigma c) (comp_shift sigma c')) ->
  crb_at B rho delta B' rho' delta' RB0 ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     crb_at T (cenv_shift sigma rho) (dcomp sigma delta)
       T' (cenv_shift sigma rho') (dcomp sigma delta') (RT sigma)) ->
  crb_at (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' R.
Proof.
  intros Gr Gr' E E' Ed I1 HR BB BT c c' Hc; apply HR in Hc as (Rc & Rc' & PB & PT).
  destruct (BB _ _ (I1 c c' Rc Rc' PB PT)) as (u & Hu & Hu').
  destruct (crbsys_agree T rho delta T' rho' delta' c c' (faces (csubst delta a)) Gr Gr' Rc Rc')
    as (s & Hs & Hs').
  { intros e He.
    assert (Ee : decide [] (csubst (dcomp (face_mgu e) delta) a) = true)
      by exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He)).
    exact (BT _ Ee _ _ (PT _ Ee)). }
  exists (glue (ccanon (csubst delta a)) s u); split;
    [| rewrite (ccanon_agree _ _ _ _ Ed); rewrite (faces_agree _ _ _ _ Ed) in Hs'];
    apply crb_glue_off; assumption.
Qed.

Lemma cdef_glue a f rho delta (RB0 : crel) (RT : stage -> crel) R :
  releq R (fun c c' => creg c /\ creg c' /\
    RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c') /\
    forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
      RT sigma (comp_shift sigma c) (comp_shift sigma c')) ->
  cdef_at RB0 -> (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> cdef_at (RT sigma)) ->
  cdef_at R.
Proof.
  intros HR DB DT c c' Hc sigma; apply HR in Hc as (Rc & _ & PB & PT).
  destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Es.
  - destruct (DT _ Es _ _ (PT _ Es) dvar) as (m & Hm); exists m; intros E0; apply Hm.
    pose proof (creg_rle c m _ _ Rc (dcomp_id_l sigma)) as L; rewrite E0 in L.
    exact (rle_bot_inv _ L).
  - destruct (DB _ _ PB sigma) as ([| m] & Hm); [contradiction |].
    exists (S m); intros E0; apply Hm; unfold cunglue; simpl; rewrite Es, E0; destruct m; reflexivity.
Qed.

Lemma crbty_glue a T f B rho delta a' T' f' B' rho' delta' : cereg rho -> cereg rho' ->
  decide [] (csubst delta a) = false -> decide [] (csubst delta' a') = false ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  crbty_at B rho delta B' rho' delta' ->
  crbty_at (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta'.
Proof.
  intros Gr Gr' E E' Ed (X & (m & Hm) & (m' & Hm')).
  exists (TGlue (ccanon (csubst delta a)) TBool abort X); split;
    [exists (S m) | exists (S m'); rewrite (ccanon_agree _ _ _ _ Ed)]; simpl.
  - rewrite E, (readback_ty_le m m _ _ (cat rho (S m)) _ _ _ (le_n m)
      (fun k => cereg_mono _ Gr k _ _ (le_S _ _ (le_n m))) (seq_refl _) Hm); reflexivity.
  - rewrite E', (readback_ty_le m' m' _ _ (cat rho' (S m')) _ _ _ (le_n m')
      (fun k => cereg_mono _ Gr' k _ _ (le_S _ _ (le_n m'))) (seq_refl _) Hm'); reflexivity.
Qed.

(** At [teq_glue_l] and [teq_glue_r]: the laws at [T], on the side whose
    cofibration holds. *)
Lemma crb_glue_l a T f B rho delta A' rho' delta' R : cereg rho ->
  (forall c c', R c c' -> creg c /\ creg c') -> decide [] (csubst delta a) = true ->
  crb_at T rho delta A' rho' delta' R -> crb_at (TGlue a T f B) rho delta A' rho' delta' R.
Proof.
  intros Gr HR E BT c c' Hc; destruct (BT _ _ Hc) as (t & Ht & Ht').
  exists t; split; [exact (crb_glue_on _ _ _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 (proj1 (HR _ _ Hc))) E Ht) | exact Ht'].
Qed.

Lemma crb_glue_r A rho delta a' T' f' B' rho' delta' R : cereg rho' ->
  (forall c c', R c c' -> creg c /\ creg c') -> decide [] (csubst delta' a') = true ->
  crb_at A rho delta T' rho' delta' R -> crb_at A rho delta (TGlue a' T' f' B') rho' delta' R.
Proof.
  intros Gr HR E BT c c' Hc; destruct (BT _ _ Hc) as (t & Ht & Ht').
  exists t; split; [exact Ht | exact (crb_glue_on _ _ _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 (proj2 (HR _ _ Hc))) E Ht')].
Qed.

Lemma crbty_glue_l a T f B rho delta A' rho' delta' : cereg rho ->
  decide [] (csubst delta a) = true ->
  crbty_at T rho delta A' rho' delta' -> crbty_at (TGlue a T f B) rho delta A' rho' delta'.
Proof.
  intros Gr E (X & H & H'); exists X; split; [exact (crbty_glue_on _ _ _ _ _ _ _ Gr E H) | exact H'].
Qed.

Lemma crbty_glue_r A rho delta a' T' f' B' rho' delta' : cereg rho' ->
  decide [] (csubst delta' a') = true ->
  crbty_at A rho delta T' rho' delta' -> crbty_at A rho delta (TGlue a' T' f' B') rho' delta'.
Proof.
  intros Gr E (X & H & H'); exists X; split; [exact H | exact (crbty_glue_on _ _ _ _ _ _ _ Gr E H')].
Qed.

(** * Examples *)

(** A Glue type whose cofibration fails, at the base [bool], reads back
    with two units of fuel as [TGlue] of [bool], with its placeholders. *)
Example readback_ty_glue_bool rho delta :
  readback_ty 2 (TGlue cbot TBool abort TBool) rho delta
  = Some (TGlue (ccanon cbot) TBool abort TBool).
Proof. reflexivity. Qed.
