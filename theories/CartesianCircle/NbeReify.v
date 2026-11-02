(** Reflection, gluing, readback and eventual definedness in C3's
    completeness model at every type, by induction on the type from
    their cases at [bool], [Σ], [Π], path types, Glue types and the
    circle (NbeGlueBool.v, NbeGlueSigma.v, NbeGluePi.v, NbeGluePath.v,
    NbeGlueGlue.v, NbeGlueGlueRefl.v, NbeGlueS1.v); and type readback: equal type
    closures read back to one normal type.

    Source: Written here, following C2's NbeReify.v (CartesianGlue), with
    the circle's case from NbeGlueS1.v. C2's file is written here,
    following C1c's NbeReify.v (CartesianPiSigma), with the right closure
    taken at its head (NbeGlue.v): a Glue type whose cofibration holds
    reads back as its [T], with one fuel more, and one off it as [TGlue]
    of its cofibration written by its faces, the chain of its [T]'s
    readbacks and the system of its equivalence's readbacks at
    [equiv T B] at those faces, and its base's readback, which equal
    Glue closures share (NbeGlueGlue.v's [ccanon_agree], and NbePer.v's
    [ceqv] for the equivalences).
    C1c's file follows Abel, Normalization by Evaluation: Dependent Types
    and Impredicativity, habilitation thesis, LMU München, §4.5
    (pp. 47–48), whose earlier proofs show reflection and reification by
    induction on the type. C1c's departure stays: with no universe, a
    type closure reads back by its own readback.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeGlueBool, CartesianCircle.NbeGlueS1,
    CartesianCircle.NbeGluePath, CartesianCircle.NbeGlueGlueRefl,
    CartesianCircle.Equivalences, CartesianInterval.Decision,
    CartesianInterval.FacesCanon, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision FacesCanon Semantics.
From Loquat.CartesianCircle Require Export NbeGlueBool NbeGlueS1 NbeGluePath NbeGlueGlueRefl.
From Loquat.CartesianCircle Require Import Equivalences.
Import ListNotations.

(** * At every type *)

Theorem creify A : crefl_at A /\ cglue_at A /\ crb_at A /\ cdef_at A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    try destruct IHA as (RA & GA & BA & DA); try destruct IHB as (RB & GB & BB & DB);
    try destruct IHT as (RT & GT & BT & DT).
  - exact (conj crefl_bool (conj cglue_bool (conj crb_bool cdef_bool))).
  - split; [| split; [| split]];
      first [apply crefl_pi | apply cglue_pi | apply crb_pi | apply cdef_pi]; assumption.
  - split; [| split; [| split]];
      first [apply crefl_sigma | apply cglue_sigma | apply crb_sigma | apply cdef_sigma];
      assumption.
  - split; [| split; [| split]];
      first [apply crefl_path | apply cglue_path | apply crb_path | apply cdef_path];
      assumption.
  - split; [| split; [| split]];
      first [apply crefl_glue | apply cglue_glue | apply crb_glue | apply cdef_glue];
      assumption.
  - exact (conj crefl_s1 (conj cglue_s1 (conj crb_s1 cdef_s1))).
Qed.

Corollary crefl A : crefl_at A.
Proof. apply creify. Qed.

Corollary cglue A : cglue_at A.
Proof. apply creify. Qed.

Corollary crb_rel A : crb_at A.
Proof. apply creify. Qed.

Corollary cdef A : cdef_at A.
Proof. apply creify. Qed.

(** * Type readback *)

(** The type closure [(A, ρ, δ)] reads back to [T], at some fuel. *)
Definition crbty (A : ty) (rho : cenv) (delta : stage) (T : ty) : Prop :=
  exists m, readback_ty m A (cat rho m) delta = Some T.

Lemma cat_le rho k m : cereg rho -> k <= m -> env_le (cat rho k) (cat rho m).
Proof. intros Gr Hl j; apply (cenv_mono_reg _ Gr j _ _ Hl). Qed.

(** A regular computation that reads back at one fuel reads back alike
    from it on. *)
Lemma crbe_crb A rho delta c t : cereg rho -> creg c -> crb A rho delta c t -> crbe A rho delta c t.
Proof.
  intros G (Mc & _) (m & E); exists m; intros m' Le.
  exact (readback_le m m' _ _ _ _ _ _ _ _ Le (cat_le _ _ _ G Le) (seq_refl _) (Mc _ _ Le) E).
Qed.

(** A family reads back at the variable reflected at its domain. *)
Lemma crbty_bind A B rho delta TA TB : cereg rho ->
  crbty A rho delta TA ->
  crbty B (ccons (cvar A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta))
             (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) TB ->
  exists n, readback_ty n A (cat rho (S n)) delta = Some TA /\
    readback_ty n B (econs (vreflect A (renv S (cat rho (S n))) delta (var 0))
                       (renv S (cat rho (S n)))) delta = Some TB.
Proof.
  intros Gr (k & E) (k' & E'). exists (Nat.max k k'); split.
  - revert E; apply readback_ty_le; [lia | apply cat_le; [exact Gr | lia] | apply seq_refl].
  - revert E'; apply readback_ty_le; [lia | | apply dcomp_id_l].
    assert (Hr : env_le (cat (cenv_ren S (cenv_shift dvar rho)) k')
                   (renv S (cat rho (S (Nat.max k k')))))
      by (intros j s; apply rle_ren, (vle_shift_id (rho j) k' _ (Gr j)); lia).
    intros [| j]; [| apply Hr].
    apply vle_reflect; [exact Hr | apply dcomp_id_l].
Qed.

Lemma crbty_pi A B rho delta TA TB : cereg rho ->
  crbty A rho delta TA ->
  crbty B (ccons (cvar A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta))
             (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) TB ->
  crbty (TPi A B) rho delta (TPi TA TB).
Proof.
  intros Gr HA HB; destruct (crbty_bind _ _ _ _ _ _ Gr HA HB) as (n & E & E').
  exists (S n); cbn [readback_ty]; rewrite E, E'; reflexivity.
Qed.

Lemma crbty_sigma A B rho delta TA TB : cereg rho ->
  crbty A rho delta TA ->
  crbty B (ccons (cvar A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta))
             (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) TB ->
  crbty (TSigma A B) rho delta (TSigma TA TB).
Proof.
  intros Gr HA HB; destruct (crbty_bind _ _ _ _ _ _ Gr HA HB) as (n & E & E').
  exists (S n); cbn [readback_ty]; rewrite E, E'; reflexivity.
Qed.

(** A path type reads back its component under a fresh dimension
    variable, and its endpoints at the component. *)
Lemma crbty_path A a0 a1 rho delta TL t0 t1 : cereg rho ->
  crbty A (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta)) TL ->
  crb A rho (dscons d0 delta) (ceval a0 rho delta) t0 ->
  crb A rho (dscons d1 delta) (ceval a1 rho delta) t1 ->
  crbty (TPath A a0 a1) rho delta (TPath TL t0 t1).
Proof.
  intros Gr (k & E) (k0 & E0) (k1 & E1).
  set (n := Nat.max k (Nat.max k0 k1)).
  assert (Hn : k <= n /\ k0 <= n /\ k1 <= n) by (unfold n; lia); clearbody n.
  exists (S n); cbn [readback_ty].
  assert (Hr : env_le (cat (cenv_shift dshift rho) k) (venv dshift (cat rho (S n))))
    by (intros j s; apply (cenv_mono_reg _ Gr j k (S n)); lia).
  destruct Hn as (Hk & Hk0 & Hk1).
  rewrite (readback_ty_le k n _ _ _ _ _ _ Hk Hr (seq_refl _) E).
  rewrite (readback_le k0 n _ _ _ _ _ _ _ _ Hk0 (cat_le _ k0 (S n) Gr ltac:(lia))
             (seq_refl _) (proj1 (fuel_mono k0 n Hk0) _ _ _ _ _
                             (cat_le _ k0 (S n) Gr ltac:(lia)) (seq_refl _)) E0).
  rewrite (readback_le k1 n _ _ _ _ _ _ _ _ Hk1 (cat_le _ k1 (S n) Gr ltac:(lia))
             (seq_refl _) (proj1 (fuel_mono k1 n Hk1) _ _ _ _ _
                             (cat_le _ k1 (S n) Gr ltac:(lia)) (seq_refl _)) E1).
  reflexivity.
Qed.

(** A Glue type reads back as its [T] where its cofibration holds,
    with one fuel more, and as [TGlue] over its base's readback off
    it. *)
Lemma crbty_glue_on a T f B rho delta X : cereg rho -> decide [] (csubst delta a) = true ->
  crbty T rho delta X -> crbty (TGlue a T f B) rho delta X.
Proof.
  intros Gr E (k & H); exists (S k); cbn [readback_ty]; rewrite E.
  revert H; apply readback_ty_le; [lia | apply cat_le; [exact Gr | lia] | apply seq_refl].
Qed.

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
Proof. intros G Le n; apply vle_shift, (proj1 (G n)), Le. Qed.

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

Lemma crbe_venv A g rho sigma delta t m0 m k : cereg rho -> m0 <= m -> m <= k ->
  (forall m', m0 <= m' ->
    readback m' A (venv sigma (cat rho m')) delta (eval m' g (venv sigma (cat rho m')) delta) = Some t) ->
  readback m A (venv sigma (cat rho k)) delta (eval m g (venv sigma (cat rho k)) delta) = Some t.
Proof.
  intros G Lm Lk H.
  refine (readback_le m m A _ _ delta delta (eval m g (venv sigma (cat rho m)) delta) _ t (le_n m)
            (env_le_venv_cat _ _ m k G Lk) (seq_refl _) _ (H m Lm)).
  intros s'; apply eval_le; [apply le_n | apply env_le_venv_cat; assumption].
Qed.

Lemma crbeqv_agree T B f rho delta T' B' f' rho' delta' es : cereg rho -> cereg rho' ->
  (forall e, In e es -> exists t,
     crbe (equiv T B) (cenv_shift (face_mgu e) rho) (dcomp (face_mgu e) delta)
       (ceval f (cenv_shift (face_mgu e) rho) (dcomp (face_mgu e) delta)) t /\
     crbe (equiv T' B') (cenv_shift (face_mgu e) rho') (dcomp (face_mgu e) delta')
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
    rewrite (crbe_venv _ _ _ _ _ _ m2 m k G ltac:(lia) Lk H2).
    reflexivity.
  - rewrite (H1' m k ltac:(lia) Lk).
    rewrite (crbe_venv _ _ _ _ _ _ m2' m k G' ltac:(lia) Lk H2').
    reflexivity.
Qed.

Lemma crbty_glue_off a T f B rho delta S' s X : cereg rho -> decide [] (csubst delta a) = false ->
  crbtys T rho delta (faces (csubst delta a)) S' ->
  crbeqv T B f rho delta (faces (csubst delta a)) s -> crbty B rho delta X ->
  crbty (TGlue a T f B) rho delta (TGlue (ccanon (csubst delta a)) S' s X).
Proof.
  intros Gr E (m1 & H1) (m2 & H2) (k & H); exists (S (Nat.max k (Nat.max m1 m2))); cbn [readback_ty]; rewrite E.
  set (m := Nat.max k (Nat.max m1 m2)).
  rewrite (H1 m (S m) ltac:(lia) ltac:(lia)), (H2 m (S m) ltac:(lia) ltac:(lia)).
  rewrite (readback_ty_le k m _ _ _ _ _ _ ltac:(lia) (cat_le _ k (S m) Gr ltac:(lia)) (seq_refl _) H).
  reflexivity.
Qed.

(** Type readback need only be shown at the head of the closure. *)
Lemma crbty_head A rho delta X : cereg rho ->
  crbty (ty_head A delta) rho delta X -> crbty A rho delta X.
Proof.
  intros Gr; induction A; simpl; try exact (fun H => H).
  destruct (decide [] (csubst delta c)) eqn:E; [| exact (fun H => H)].
  intros H; exact (crbty_glue_on _ _ _ _ _ _ _ Gr E (IHA1 H)).
Qed.

(** Equal type closures read back alike. *)
Theorem crbty_rel A : forall rho delta A' rho' delta', cereg rho -> cereg rho' ->
  cteq A rho delta A' rho' delta' -> exists T, crbty A rho delta T /\ crbty A' rho' delta' T.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros rho delta A0 rho' delta' Gr Gr' T0;
    enough (H : exists X, crbty _ rho delta X /\ crbty (ty_head A0 delta') rho' delta' X)
      by (destruct H as (X & H1 & H2); exists X; split;
          [exact H1 | exact (crbty_head _ _ _ _ Gr' H2)]);
    pose proof (proj1 (cteq_head_r _ _ _ _ _ _) T0) as T1; clear T0;
    pose proof (ty_head_idem A0 delta') as Hh;
    destruct (ty_head A0 delta') as [| A' B' | A' B' | A' a0' a1' | a' T' f' B' |];
    simpl in T1, Hh; try rewrite Hh in T1; try contradiction.
  (* A Glue type: its [T] where its cofibration holds, else its base. *)
  5-10: destruct (decide [] (csubst delta a)) eqn:E;
    [destruct (IHT _ _ _ _ _ Gr Gr' T1) as (X & HX & HX');
     exists X; split; [exact (crbty_glue_on _ _ _ _ _ _ _ Gr E HX) | exact HX'] |];
    try contradiction.
  - exists TBool; split; exists 1; reflexivity.
  - destruct (IHA rho delta A' rho' delta' Gr Gr') as (TA & HA & HA').
    { refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (cteq_pi_dom _ _ _ _ _ _ _ _ (fun n => n) Gr Gr' T1)); cregs;
        first [apply ceenv_ren_id | apply seq_refl]. }
    destruct T1 as (T1 & T2).
    assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by cregs.
    assert (G1' : cereg (cenv_ren S (cenv_shift dvar rho'))) by cregs.
    pose proof (cvar_rel _ _ _ _ _ _ (crefl A) G1 G1' (T1 S dvar)) as Hx.
    destruct (IHB _ _ _ _ _ (cereg_ccons _ _ (creg_cvar _ _ _ G1) G1)
                (cereg_ccons _ _ (creg_cvar _ _ _ G1') G1') (T2 S dvar _ _ Hx))
      as (TB & HB & HB').
    exists (TPi TA TB); split; apply crbty_pi; assumption.
  - destruct T1 as (T0 & _ & T1 & T2).
    destruct (IHA rho delta A' rho' delta' Gr Gr' T0) as (TA & HA & HA').
    assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by cregs.
    assert (G1' : cereg (cenv_ren S (cenv_shift dvar rho'))) by cregs.
    pose proof (cvar_rel _ _ _ _ _ _ (crefl A) G1 G1' (T1 S dvar)) as Hx.
    destruct (IHB _ _ _ _ _ (cereg_ccons _ _ (creg_cvar _ _ _ G1) G1)
                (cereg_ccons _ _ (creg_cvar _ _ _ G1') G1') (T2 S dvar _ _ Hx))
      as (TB & HB & HB').
    exists (TSigma TA TB); split; apply crbty_sigma; assumption.
  - destruct T1 as (L & T0 & T1 & E0 & E1).
    destruct (IHA _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr') (L dshift (dvar 0)))
      as (TL & HL & HL').
    destruct (crb_rel A _ _ _ _ _ _ _ Gr Gr' T0 E0) as (t0 & H0 & H0').
    destruct (crb_rel A _ _ _ _ _ _ _ Gr Gr' T1 E1) as (t1 & H1 & H1').
    exists (TPath TL t0 t1); split; apply crbty_path; assumption.
  - (* Off the cofibration: [T] and the equivalences at its faces, where
       the closures relate their [T]s and read their equivalences alike
       ([ceqv]), and the base. *)
    pose proof (ty_head_off (TGlue a' T' f' B') delta' a' T' f' B' Hh) as E'.
    destruct T1 as (D & TB & _ & TT & _ & _ & _ & _ & _ & _ & Q).
    destruct (IHB _ _ _ _ _ Gr Gr' TB) as (X & HX & HX').
    assert (Ee : forall e, In e (faces (csubst delta a)) ->
                 decide [] (csubst (dcomp (face_mgu e) delta) a) = true)
      by (intros e He; exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He))).
    destruct (crbtys_agree T rho delta T' rho' delta' (faces (csubst delta a)) Gr Gr')
      as (S' & HS & HS').
    { intros e He. exact (IHT _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr') (TT _ (Ee e He))). }
    destruct (crbeqv_agree T B f rho delta T' B' f' rho' delta' (faces (csubst delta a)) Gr Gr')
      as (s & Hs & Hs').
    { intros e He. destruct (Q (fun n => n) (face_mgu e) (Ee e He)) as (t & Q1 & Q2).
      exists t; split; [revert Q1 | revert Q2]; apply crbe_ext;
        first [apply ceenv_ren_id | apply seq_refl
              | apply comp_eq_eval; [apply ceenv_ren_id | apply seq_refl]]. }
    exists (TGlue (ccanon (csubst delta a)) S' s X); split;
      [| rewrite (ccanon_agree _ _ _ _ D); rewrite (faces_agree _ _ _ _ D) in HS', Hs'];
      apply crbty_glue_off; assumption.
  - exists TS1; split; exists 1; reflexivity.
Qed.
