(** Type readback in C2-Plain's completeness model: equal type closures
    read back to one normal type. A Glue type off its cofibration reads
    back with its [T] and both open terms of its equivalence at each
    face of the cofibration (Evaluation.v), and equal Glue closures
    ([gteq], NbePerGlue.v) read them alike: [T] by induction, at the
    faces, where the cofibration holds, and each open term at the
    variable reflected at its domain, after the renaming [S], since
    [gteq] relates that domain to itself after every renaming and sends
    related arguments to related results there (NbeReify.v's
    [crb_open]); their cofibrations have the same faces, so the
    systems agree.

    Source: Written here, following C2's NbeReify.v (CartesianGlue) for
    the fragment, with the right closure taken at its head. Departure:
    C2 reads a Glue type off its cofibration with placeholders for [T]
    and the equivalence, so its case needs only the base and the faces
    (C2's NbeGlueGlue.v's [ccanon_agree]); here the systems of [T] and
    of the open terms are read too, the open terms as C2 reads a
    function at [Π], under the binder of its argument. C2's file
    follows Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §4.5
    (pp. 47–48); C1c's departure stays: with no universe, a type
    closure reads back by its own readback.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeReify, CartesianGlue_Plain.Typing,
    CartesianInterval.FacesCanon, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import FacesCanon Decision.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export NbeReify.
Import ListNotations.

(** * Systems at faces *)

(** Families of readbacks at faces, monotone in the fuel, that agree at
    each face give systems that agree. *)
Lemma rbsys_agree (r r' : nat -> eqn -> option tm) es :
  (forall m m' p x, m <= m' -> r m p = Some x -> r m' p = Some x) ->
  (forall m m' p x, m <= m' -> r' m p = Some x -> r' m' p = Some x) ->
  (forall p, In p es -> exists x, (exists m, r m p = Some x) /\ exists m, r' m p = Some x) ->
  exists s, (exists m, rbsys (r m) es = Some s) /\ exists m, rbsys (r' m) es = Some s.
Proof.
  intros M M' H; induction es as [| p es IH]; [exists abort; split; exists 0; reflexivity |].
  destruct IH as (s & (m1 & H1) & (m1' & H1')); [intros q Hq; apply H; right; exact Hq |].
  destruct (H p (or_introl eq_refl)) as (x & (m2 & H2) & (m2' & H2')).
  exists (tsplit (eqc p) x (disj es) s); split;
    [exists (Nat.max m1 m2) | exists (Nat.max m1' m2')]; cbn [rbsys].
  - rewrite (M _ _ _ _ (Nat.le_max_r _ _) H2),
      (rbsys_mono _ _ _ _ (fun q y => M _ _ q y (Nat.le_max_l _ _)) H1); reflexivity.
  - rewrite (M' _ _ _ _ (Nat.le_max_r _ _) H2'),
      (rbsys_mono _ _ _ _ (fun q y => M' _ _ q y (Nat.le_max_l _ _)) H1'); reflexivity.
Qed.

Lemma rbsys_ty_agree (r r' : nat -> eqn -> option ty) es :
  (forall m m' p x, m <= m' -> r m p = Some x -> r m' p = Some x) ->
  (forall m m' p x, m <= m' -> r' m p = Some x -> r' m' p = Some x) ->
  (forall p, In p es -> exists x, (exists m, r m p = Some x) /\ exists m, r' m p = Some x) ->
  exists s, (exists m, rbsys_ty (r m) es = Some s) /\ exists m, rbsys_ty (r' m) es = Some s.
Proof.
  intros M M' H; induction es as [| p es IH]; [exists TBool; split; exists 0; reflexivity |].
  destruct IH as (s & (m1 & H1) & (m1' & H1')); [intros q Hq; apply H; right; exact Hq |].
  destruct (H p (or_introl eq_refl)) as (x & (m2 & H2) & (m2' & H2')).
  exists (TGlue (eqc p) x abort s); split;
    [exists (Nat.max m1 m2) | exists (Nat.max m1' m2')]; cbn [rbsys_ty].
  - rewrite (M _ _ _ _ (Nat.le_max_r _ _) H2),
      (rbsys_ty_mono _ _ _ _ (fun q y => M _ _ q y (Nat.le_max_l _ _)) H1); reflexivity.
  - rewrite (M' _ _ _ _ (Nat.le_max_r _ _) H2'),
      (rbsys_ty_mono _ _ _ _ (fun q y => M' _ _ q y (Nat.le_max_l _ _)) H1'); reflexivity.
Qed.

(** The readbacks at the face [p], at the fuel [m]. *)
Definition rbt_at (T : ty) (rho : cenv) (delta : stage) (m : nat) (p : eqn) : option ty :=
  readback_ty m T (venv (face_mgu p) (cat rho m)) (dcomp (face_mgu p) delta).

Definition rbo_at (A B : ty) (f : tm) (rho : cenv) (delta : stage) (m : nat) (p : eqn)
  : option tm :=
  readback_open m A B f (venv (face_mgu p) (cat rho m)) (dcomp (face_mgu p) delta).

Lemma rbt_at_le T rho delta : cereg rho ->
  forall m m' p x, m <= m' -> rbt_at T rho delta m p = Some x -> rbt_at T rho delta m' p = Some x.
Proof.
  intros Gr m m' p x Hl; apply readback_ty_le; [exact Hl | | apply seq_refl].
  intros k; apply vle_shift, (cat_le _ _ _ Gr Hl).
Qed.

Lemma rbo_at_le A B f rho delta : cereg rho ->
  forall m m' p x, m <= m' -> rbo_at A B f rho delta m p = Some x ->
  rbo_at A B f rho delta m' p = Some x.
Proof.
  intros Gr m m' p x Hl; apply readback_open_le; [exact Hl | | apply seq_refl].
  intros k; apply vle_shift, (cat_le _ _ _ Gr Hl).
Qed.

(** * Type readback *)

(** The type closure [(A, ρ, δ)] reads back to [T], at some fuel. *)
Definition crbty (A : ty) (rho : cenv) (delta : stage) (T : ty) : Prop :=
  exists m, readback_ty m A (cat rho m) delta = Some T.

(** A Glue type reads back as its [T] where its cofibration holds, with
    one fuel more, and off it as [TGlue] of the systems of [T] and of
    the open terms of its equivalence and of its base's readback. *)
Lemma crbty_glue_on a T f B rho delta X : cereg rho -> decide [] (csubst delta a) = true ->
  crbty T rho delta X -> crbty (TGlue a T f B) rho delta X.
Proof.
  intros Gr E (k & H); exists (S k); cbn [readback_ty]; rewrite E.
  revert H; apply readback_ty_le; [lia | apply cat_le; [exact Gr | lia] | apply seq_refl].
Qed.

Lemma crbty_glue_off a T f g B rho delta X F G Y : cereg rho ->
  decide [] (csubst delta a) = false ->
  (exists m, rbsys_ty (rbt_at T rho delta m) (faces (csubst delta a)) = Some X) ->
  (exists m, rbsys (rbo_at T B f rho delta m) (faces (csubst delta a)) = Some F) ->
  (exists m, rbsys (rbo_at B T g rho delta m) (faces (csubst delta a)) = Some G) ->
  crbty B rho delta Y ->
  crbty (TGlue a T (qeqv f g) B) rho delta (TGlue (ccanon (csubst delta a)) X (qeqv F G) Y).
Proof.
  intros Gr E (k1 & H1) (k2 & H2) (k3 & H3) (k4 & H4).
  set (n := Nat.max (Nat.max k1 k2) (Nat.max k3 k4)).
  assert (Hn : k1 <= n /\ k2 <= n /\ k3 <= n /\ k4 <= n) by (unfold n; lia); clearbody n.
  destruct Hn as (L1 & L2 & L3 & L4).
  assert (Hr : forall k, k <= n -> env_le (cat rho k) (cat rho (S n)))
    by (intros k Hk; apply cat_le; [exact Gr | lia]).
  exists (S n); cbn [readback_ty]; rewrite E; unfold qeqv.
  rewrite (rbsys_ty_mono _ _ _ _ (fun p x => readback_ty_le _ _ _ _ _ _ _ x L1
             (env_le_venv _ _ _ (Hr _ L1)) (seq_refl _)) H1).
  rewrite (rbsys_mono _ _ _ _ (fun p x => readback_open_le _ _ _ _ _ _ _ _ _ x L2
             (env_le_venv _ _ _ (Hr _ L2)) (seq_refl _)) H2).
  rewrite (rbsys_mono _ _ _ _ (fun p x => readback_open_le _ _ _ _ _ _ _ _ _ x L3
             (env_le_venv _ _ _ (Hr _ L3)) (seq_refl _)) H3).
  rewrite (readback_ty_le _ _ _ _ _ _ _ _ L4 (Hr _ L4) (seq_refl _) H4); reflexivity.
Qed.

(** Type readback need only be shown at the head of the closure. *)
Lemma crbty_head A rho delta X : cereg rho ->
  crbty (ty_head A delta) rho delta X -> crbty A rho delta X.
Proof.
  intros Gr; induction A; simpl; try exact (fun H => H).
  destruct (decide [] (csubst delta c)) eqn:E; [| exact (fun H => H)].
  intros H; exact (crbty_glue_on _ _ _ _ _ _ _ Gr E (IHA1 H)).
Qed.

(** An open term related by [gteq] reads back alike at each face. *)
Lemma rbo_agree A B f rho delta A' B' f' rho' delta' p : cereg rho -> cereg rho' ->
  cteq A (cenv_at S p rho) delta A' (cenv_at S p rho') delta' ->
  cteq B (cenv_at S p rho) delta B' (cenv_at S p rho') delta' ->
  (forall x x', cper A (cenv_at S p rho) delta x x' ->
     cper B (cenv_at S p rho) delta (capply f (cenv_at S p rho) delta x)
       (capply f' (cenv_at S p rho') delta' x')) ->
  exists t, (exists m, readback_open m A B f (venv p (cat rho m)) delta = Some t) /\
    exists m, readback_open m A' B' f' (venv p (cat rho' m)) delta' = Some t.
Proof.
  intros Gr Gr' TA TB F.
  assert (G1 : cereg (cenv_at S p rho)) by (unfold cenv_at; cregs).
  assert (G1' : cereg (cenv_at S p rho')) by (unfold cenv_at; cregs).
  destruct (crb_rel B _ _ _ _ _ _ _ G1 G1' TB (F _ _ (cvar_rel _ _ _ _ _ _ G1 G1' TA)))
    as (t & Ht & Ht').
  exists t; split; [exact (crb_open _ _ _ _ _ _ (cereg_shift _ _ Gr) Ht)
                   | exact (crb_open _ _ _ _ _ _ (cereg_shift _ _ Gr') Ht')].
Qed.

(** Equal type closures read back alike. *)
Theorem crbty_rel A : forall rho delta A' rho' delta', cereg rho -> cereg rho' ->
  cteq A rho delta A' rho' delta' -> exists T, crbty A rho delta T /\ crbty A' rho' delta' T.
Proof.
  induction A as [| A _ B _ | A _ B _ | A _ a0 a1 | a T IHT f B IHB];
    intros rho delta A0 rho' delta' Gr Gr' T0;
    try (exfalso; exact (cteq_frag _ _ _ _ _ _ T0)).
  - exists TBool; split; [exists 1; reflexivity |].
    apply (crbty_head _ _ _ _ Gr'); rewrite (cteq_bool_head _ _ _ _ _ T0); exists 1; reflexivity.
  - destruct (decide [] (csubst delta a)) eqn:E.
    { destruct (IHT _ _ _ _ _ Gr Gr' (cteq_glue_on _ _ _ _ _ _ _ _ _ E T0)) as (X & HX & HX').
      exists X; split; [exact (crbty_glue_on _ _ _ _ _ _ _ Gr E HX) | exact HX']. }
    destruct (cteq_glue_inv _ _ _ _ _ _ _ _ _ E T0) as (a' & T' & f' & B' & Eh & E').
    pose proof (proj1 (cteq_head_r _ _ _ _ _ _) T0) as T1; rewrite Eh in T1.
    apply (cteq_glue_off _ _ _ _ _ _ _ _ _ _ _ _ E E') in T1.
    destruct T1 as ((Qf & Qf') & D & B0 & _ & Ts & _ & BTx & F & G & _).
    destruct Qf as (f1 & g1 & ->), Qf' as (f1' & g1' & ->).
    assert (Ep : forall p, In p (faces (csubst delta a)) ->
                 decide [] (csubst (dcomp (face_mgu p) delta) a) = true)
      by (intros p Hp; exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ Hp))).
    destruct (IHB _ _ _ _ _ Gr Gr' B0) as (Y & HY & HY').
    destruct (rbsys_ty_agree (rbt_at T rho delta) (rbt_at T' rho' delta') (faces (csubst delta a))
                (rbt_at_le _ _ _ Gr) (rbt_at_le _ _ _ Gr')) as (X & HX & HX').
    { intros p Hp; apply (IHT _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr')), Ts, Ep, Hp. }
    destruct (rbsys_agree (rbo_at T B f1 rho delta) (rbo_at T' B' f1' rho' delta')
                (faces (csubst delta a)) (rbo_at_le _ _ _ _ _ Gr) (rbo_at_le _ _ _ _ _ Gr'))
      as (Fs & HF & HF').
    { intros p Hp; destruct (BTx S _ (Ep p Hp)) as (TB & TT).
      exact (rbo_agree _ _ _ _ _ _ _ _ _ _ _ Gr Gr' TT TB (F S _ (Ep p Hp))). }
    destruct (rbsys_agree (rbo_at B T g1 rho delta) (rbo_at B' T' g1' rho' delta')
                (faces (csubst delta a)) (rbo_at_le _ _ _ _ _ Gr) (rbo_at_le _ _ _ _ _ Gr'))
      as (Gs & HG & HG').
    { intros p Hp; destruct (BTx S _ (Ep p Hp)) as (TB & TT).
      exact (rbo_agree _ _ _ _ _ _ _ _ _ _ _ Gr Gr' TB TT (G S _ (Ep p Hp))). }
    exists (TGlue (ccanon (csubst delta a)) X (qeqv Fs Gs) Y); split;
      [| apply (crbty_head _ _ _ _ Gr'); rewrite Eh, (ccanon_agree _ _ _ _ D);
         rewrite (faces_agree _ _ _ _ D) in HX', HF', HG'];
      apply crbty_glue_off; assumption.
Qed.
