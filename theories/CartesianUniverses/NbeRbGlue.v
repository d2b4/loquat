(** Readback, eventual definedness and type readback in C4's
    completeness model at Glue types (C4's Norm, part (n3d7b3d1),
    docs/plans/c4-norm.md): where its cofibration holds, a Glue type
    reads back as its [T], with one fuel more; off it, an element reads
    back as [glue] of the system of its readbacks at [T] at the faces of
    the cofibration and of its [unglue]'s readback at the base, and the
    type as [TGlue] of the chain of its [T] and the system of its
    equivalence at those faces, and of its base's readback.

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
    - Type readback, which C3's NbeReifyTyCases.v states at one type
      ([crbtys], [crbeqv], [crbty_glue_off]), takes the equivalences'
      readback at some fuel ([crb]), which C3 asks from some fuel on
      ([crbe]); evaluation's monotonicity gives every larger fuel
      ([crb_venv]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflectBool, CartesianUniverses.NbeS1Agree,
    CartesianUniverses.Fuel, CartesianUniverses.Equivalences, CartesianInterval.FacesCanon, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import FacesCanon Decision.
From Loquat.CartesianUniverses Require Import Fuel NbeS1Agree Equivalences.
From Loquat.CartesianUniverses Require Export NbeReflectBool.
Import ListNotations.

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

(** * The chain and the system of a Glue type at the faces *)

(** The chain of the readbacks of [T] at the faces [es], and the
    system of the readbacks of [f] at [equiv T B] there, from some fuel
    on, in environments read with as much fuel or more. *)
Definition crbtys (T : ty) (rho : cenv) (delta : stage) (es : list eqn) (S' : ty) : Prop :=
  exists m0, forall m k, m0 <= m -> m <= k ->
    rbsys_ty (fun e => readback_ty m T (venv (face_mgu e) (cat rho k)) (dcomp (face_mgu e) delta)) es
    = Some S'.

Definition crbeqv (T B : ty) (f : tm) (rho : cenv) (delta : stage) (es : list eqn) (s : tm) : Prop :=
  exists m0, forall m k, m0 <= m -> m <= k ->
    rbsys (fun e => readback m (equiv T B) (venv (face_mgu e) (cat rho k)) (dcomp (face_mgu e) delta)
                      (eval m f (venv (face_mgu e) (cat rho k)) (dcomp (face_mgu e) delta))) es
    = Some s.

Lemma env_le_venv_cat rho sigma k k' : cereg rho -> k <= k' ->
  env_le (venv sigma (cat rho k)) (venv sigma (cat rho k')).
Proof. intros G Le n; apply vle_shift, (cereg_mono _ G), Le. Qed.

(** Readbacks that agree at each face give chains and systems that
    agree. *)
Lemma crbtys_agree T rho delta T' rho' delta' es : cereg rho -> cereg rho' ->
  (forall e, In e es -> exists X,
     crbty T (cenv_shift (face_mgu e) rho) (dcomp (face_mgu e) delta) X /\
     crbty T' (cenv_shift (face_mgu e) rho') (dcomp (face_mgu e) delta') X) ->
  exists S', crbtys T rho delta es S' /\ crbtys T' rho' delta' es S'.
Proof.
  intros G G' H; induction es as [| e es IH].
  { exists TBool; split; exists 0; intros; reflexivity. }
  destruct IH as (S' & (m1 & H1) & (m1' & H1')); [intros e' He'; apply H; right; exact He' |].
  destruct (H e (or_introl eq_refl)) as (X & (m2 & H2) & (m2' & H2')).
  exists (TGlue (eqc e) X abort S'); split;
    [exists (Nat.max m1 m2) | exists (Nat.max m1' m2')]; intros m k Le Lk; cbn [rbsys_ty].
  - rewrite (H1 m k ltac:(lia) Lk).
    rewrite (readback_ty_le m2 m _ _ _ _ _ _ ltac:(lia) (env_le_venv_cat _ _ m2 k G ltac:(lia))
               (seq_refl _) H2); reflexivity.
  - rewrite (H1' m k ltac:(lia) Lk).
    rewrite (readback_ty_le m2' m _ _ _ _ _ _ ltac:(lia) (env_le_venv_cat _ _ m2' k G' ltac:(lia))
               (seq_refl _) H2'); reflexivity.
Qed.

(** A term's readback at some fuel is its readback at every larger one,
    in environments read with as much fuel or more. *)
Lemma crb_venv A g rho sigma delta t m0 m k : cereg rho -> m0 <= m -> m <= k ->
  readback m0 A (venv sigma (cat rho m0)) delta (eval m0 g (venv sigma (cat rho m0)) delta) = Some t ->
  readback m A (venv sigma (cat rho k)) delta (eval m g (venv sigma (cat rho k)) delta) = Some t.
Proof.
  intros G Lm Lk H.
  refine (readback_le m0 m A _ _ delta delta _ _ t Lm
            (env_le_venv_cat _ _ m0 k G ltac:(lia)) (seq_refl _) _ H).
  intros s'; apply eval_le; [exact Lm | apply env_le_venv_cat; [exact G | lia]].
Qed.

Lemma crbeqv_agree T B f rho delta T' B' f' rho' delta' es : cereg rho -> cereg rho' ->
  (forall e, In e es -> exists t,
     crb (equiv T B) (cenv_shift (face_mgu e) rho) (dcomp (face_mgu e) delta)
       (ceval f (cenv_shift (face_mgu e) rho) (dcomp (face_mgu e) delta)) t /\
     crb (equiv T' B') (cenv_shift (face_mgu e) rho') (dcomp (face_mgu e) delta')
       (ceval f' (cenv_shift (face_mgu e) rho') (dcomp (face_mgu e) delta')) t) ->
  exists s, crbeqv T B f rho delta es s /\ crbeqv T' B' f' rho' delta' es s.
Proof.
  intros G G' H; induction es as [| e es IH].
  { exists abort; split; exists 0; intros; reflexivity. }
  destruct IH as (s & (m1 & H1) & (m1' & H1')); [intros e' He'; apply H; right; exact He' |].
  destruct (H e (or_introl eq_refl)) as (t & (m2 & H2) & (m2' & H2')).
  exists (tsplit (eqc e) t (disj es) s); split;
    [exists (Nat.max m1 m2) | exists (Nat.max m1' m2')]; intros m k Le Lk; cbn [rbsys].
  - rewrite (H1 m k ltac:(lia) Lk).
    rewrite (crb_venv _ _ _ _ _ _ m2 m k G ltac:(lia) Lk H2); reflexivity.
  - rewrite (H1' m k ltac:(lia) Lk).
    rewrite (crb_venv _ _ _ _ _ _ m2' m k G' ltac:(lia) Lk H2'); reflexivity.
Qed.

Lemma crbty_glue_off a T f B rho delta S' s X : cereg rho -> decide [] (csubst delta a) = false ->
  crbtys T rho delta (faces (csubst delta a)) S' ->
  crbeqv T B f rho delta (faces (csubst delta a)) s -> crbty B rho delta X ->
  crbty (TGlue a T f B) rho delta (TGlue (ccanon (csubst delta a)) S' s X).
Proof.
  intros Gr E (m1 & H1) (m2 & H2) (k & H); exists (S (Nat.max k (Nat.max m1 m2))); cbn [readback_ty]; rewrite E.
  set (m := Nat.max k (Nat.max m1 m2)).
  rewrite (H1 m (S m) ltac:(lia) ltac:(lia)), (H2 m (S m) ltac:(lia) ltac:(lia)).
  assert (Hr : env_le (cat rho k) (cat rho (S m))) by (intros i; apply (cereg_mono _ Gr); lia).
  rewrite (readback_ty_le k m _ _ _ _ _ _ ltac:(lia) Hr (seq_refl _) H).
  reflexivity.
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
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
     crbty_at T (cenv_shift sigma rho) (dcomp sigma delta)
       T' (cenv_shift sigma rho') (dcomp sigma delta')) ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> exists t,
     crb (equiv T B) (cenv_shift sigma rho) (dcomp sigma delta)
       (ceval f (cenv_shift sigma rho) (dcomp sigma delta)) t /\
     crb (equiv T' B') (cenv_shift sigma rho') (dcomp sigma delta')
       (ceval f' (cenv_shift sigma rho') (dcomp sigma delta')) t) ->
  crbty_at (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta'.
Proof.
  intros Gr Gr' E E' Ed (X & HX & HX') HT HE.
  assert (Hf : forall e, In e (faces (csubst delta a)) ->
                 decide [] (csubst (dcomp (face_mgu e) delta) a) = true)
    by (intros e He; exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He))).
  destruct (crbtys_agree T rho delta T' rho' delta' (faces (csubst delta a)) Gr Gr'
              (fun e He => HT _ (Hf e He))) as (S' & Hs & Hs').
  destruct (crbeqv_agree T B f rho delta T' B' f' rho' delta' (faces (csubst delta a)) Gr Gr'
              (fun e He => HE _ (Hf e He))) as (s & Hq & Hq').
  exists (TGlue (ccanon (csubst delta a)) S' s X); split;
    [| rewrite (ccanon_agree _ _ _ _ Ed); rewrite (faces_agree _ _ _ _ Ed) in Hs', Hq'];
    apply crbty_glue_off; assumption.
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

(** A Glue type whose cofibration fails at every stage has no faces, so
    it reads back with two units of fuel as [TGlue] of [bool], with the
    empty chain and the empty system. *)
Example readback_ty_glue_bool rho delta :
  readback_ty 2 (TGlue cbot TBool abort TBool) rho delta
  = Some (TGlue (ccanon cbot) TBool abort TBool).
Proof. reflexivity. Qed.
