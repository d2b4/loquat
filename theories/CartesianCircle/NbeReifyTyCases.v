(** Type readback in C3's completeness model, case by case: a type
    closure reads back to [T] at some fuel ([crbty]), and a family
    reads back at the variable reflected at its domain, which gives the
    cases of [Π], [Σ] and path types. A Glue type whose cofibration
    holds reads back as its [T], with one fuel more, and one off it as
    [TGlue] of its cofibration written by its faces, the chain of its
    [T]'s readbacks and the system of its equivalence's readbacks at
    [equiv T B] at those faces, and its base's readback; readbacks that
    agree at each face give chains and systems that agree. The
    statement at every type is NbeReifyTy.v.

    Source: Written here, following C2's NbeReifyTyCases.v
    (CartesianGlue). C2's file is written here, following C1c's
    NbeReify.v (CartesianPiSigma), its type readback, which follows
    Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §4.5
    (pp. 47–48). C1c's departure stays: with no universe, a type
    closure reads back by its own readback. Split from NbeReify.v,
    whose reflection and reification at every type it uses.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeReify, CartesianCircle.Equivalences,
    CartesianInterval.Decision, CartesianInterval.FacesCanon,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision FacesCanon Semantics.
From Loquat.CartesianCircle Require Export NbeReify.
From Loquat.CartesianCircle Require Import Equivalences.
Import ListNotations.

(** * Type readback by cases *)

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
