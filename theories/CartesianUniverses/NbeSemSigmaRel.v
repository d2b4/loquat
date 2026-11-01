(** Projections and the relation at [Σ] for C4's semantic rules of [Σ]
    (C4's Norm, part (n3d8d2c), docs/plans/c4-norm.md): the
    projections of an evaluated term cofinal with the projections of
    its evaluation, the projections of an evaluated pair with its
    components, [cper] along cofinal environments, and the relation
    at a [Σ] type read from any derivation of it.

    Source: Written here, following C3's NbeSemSigma.v
    (CartesianCircle), its lemmas on projections of evaluated terms
    and pairs, unchanged but for C4's lemmas of monotonicity in the
    fuel ([vfst_le], [vsnd_le] of Fuel.v). [ccof_snd_at_pair] is new:
    C4's relation at [Σ] asks of each side its second projection at
    any first projection related to its own ([csnd_at], NbePer.v), and
    a pair's is its second component. [cper_sigma_iff] is new, as
    NbeSemPi.v's [cper_pi_iff]: C3's relation at [Σ] is a clause of
    [cper], C4's the relation of a derivation by [teq_sigma], whose
    relations at the parts are moved to [cper] by [cper_iff].
    [cper_cenv_cof] stands for C3's [cper_cle] at a cofinal
    environment, from [teq_cof_lvl].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemPi, CartesianUniverses.NbeCofLevels,
    CartesianUniverses.Fuel, CartesianUniverses.FuelOrder, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbeSemPi.
From Loquat.CartesianUniverses Require Import NbeCofLevels Fuel FuelOrder.

(** * Projections of evaluated terms *)

Lemma ccof_eval_fst t rho delta : cereg rho ->
  ccof (ceval (fst t) rho delta) (cfst (ceval t rho delta)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    apply vfst_le; [lia | apply eval_le; [lia | apply env_le_refl]].
  - exists (S m); intros sigma; apply vfst_le; [lia | apply eval_le; [lia | apply cat_le; [exact G | lia]]].
Qed.

Lemma ccof_eval_snd t rho delta : cereg rho ->
  ccof (ceval (snd t) rho delta) (csnd (ceval t rho delta)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    apply vsnd_le; [lia | apply eval_le; [lia | apply env_le_refl] |].
    intros s; apply vfst_le; [lia | apply eval_le; [lia | apply env_le_refl]].
  - exists (S m); intros sigma.
    apply vsnd_le; [lia | apply eval_le; [lia | apply cat_le; [exact G | lia]] |].
    intros s; apply vfst_le; [lia | apply eval_le; [lia | apply cat_le; [exact G | lia]]].
Qed.

(** A computation that reads nothing at fuel [0] and, at each later
    fuel, what [u] evaluates to with one fuel less. *)
Lemma ccof_later c u rho delta : cereg rho -> (forall sigma, c 0 sigma = RBot) ->
  (forall m sigma, c (S m) sigma = eval m u (cat rho (S m)) delta sigma) ->
  ccof c (ceval u rho delta).
Proof.
  intros G H0 HS; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [rewrite H0; exact I |].
    rewrite HS; apply eval_le; [lia | apply env_le_refl].
  - exists (S m); intros sigma; rewrite HS; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

Lemma ccof_fst_pair u v rho delta : cereg rho ->
  ccof (cfst (ceval (pair u v) rho delta)) (ceval u rho delta).
Proof. intros G; apply ccof_later; [exact G | reflexivity | reflexivity]. Qed.

Lemma ccof_snd_pair u v rho delta : cereg rho ->
  ccof (csnd (ceval (pair u v) rho delta)) (ceval v rho delta).
Proof. intros G; apply ccof_later; [exact G | reflexivity | reflexivity]. Qed.

(** A pair's second projection at any first projection is its second
    component. *)
Lemma ccof_snd_at_pair u v rho delta a : cereg rho ->
  ccof (csnd_at (ceval (pair u v) rho delta) a) (ceval v rho delta).
Proof. intros G; apply ccof_later; [exact G | reflexivity | reflexivity]. Qed.

(** An evaluated pair reads no neutral. *)
Lemma ceval_pair_ne u v rho delta m sigma A rho1 delta1 e :
  ceval (pair u v) rho delta m sigma <> RNe A rho1 delta1 e.
Proof. destruct m; discriminate. Qed.

(** * The relation along cofinal environments *)

Lemma cper_cenv_cof A rho rho1 delta c c' : cereg rho -> cereg rho1 -> cenv_cof rho rho1 ->
  cper A rho delta c c' -> cper A rho1 delta c c'.
Proof.
  intros G G1 H (l & R & D & P); exists l, R; split; [| exact P].
  exact (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D G G) _ _ G1 G1 H H).
Qed.

(** * The relation at a [Σ] type *)

(** The relation at a [Σ] type, read from any derivation from it to
    itself, with its clauses at [cper]. *)
Lemma cper_sigma_iff l A B rho delta R c c' : cereg rho ->
  teq l (TSigma A B) rho delta (TSigma A B) rho delta R ->
  cper (TSigma A B) rho delta c c' <-> creg c /\ creg c' /\ cper A rho delta (cfst c) (cfst c') /\
    cper B (ccons (cfst c) rho) delta (csnd c) (csnd c') /\
    (forall d xi sigma m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
      d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
      forall a a', cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
      forall e', nterm e' ->
      cper B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
        (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) e')
        (creflect B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1 e')) /\
    (forall d xi sigma a, d = c \/ d = c' ->
      cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a (cfst (cren xi (comp_shift sigma d))) ->
      cper B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
        (csnd_at (cren xi (comp_shift sigma d)) a) (csnd (cren xi (comp_shift sigma d)))).
Proof.
  intros G D; rewrite (cper_iff _ _ _ _ _ _ _ _ c c' G G D).
  inversion D as [| | | | ? ? ? ? ? ? ? ? RA0 RB0 RA RB ? HA0 HB0 HA HB Hn HR | | | | | | | ]; subst.
  rewrite (HR c c').
  assert (I0 : forall a a', cper A rho delta a a' <-> RA0 a a')
    by (intros a a'; apply (cper_iff _ _ _ _ _ _ _ _ _ _ G G HA0)).
  assert (J0 : forall a a' x y, RA0 a a' -> cper B (ccons a rho) delta x y <-> RB0 a a' x y).
  { intros a a' x y Ha; destruct (cper_reg _ _ _ _ _ (proj2 (I0 _ _) Ha)) as (Ra & Ra').
    apply (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G) (cereg_ccons _ _ Ra' G) (HB0 a a' Ha)). }
  assert (IA : forall xi sigma a a',
    cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' <-> RA xi sigma a a')
    by (intros xi sigma a a'; apply (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G))
          (cereg_ren _ _ (cereg_shift _ _ G)) (HA xi sigma))).
  assert (IB : forall xi sigma a a' x y, RA xi sigma a a' ->
    cper B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) x y <-> RB xi sigma a a' x y).
  { intros xi sigma a a' x y Ha; destruct (cper_reg _ _ _ _ _ (proj2 (IA _ _ _ _) Ha)) as (Ra & Ra').
    apply (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (cereg_ren _ _ (cereg_shift _ _ G)))
             (cereg_ccons _ _ Ra' (cereg_ren _ _ (cereg_shift _ _ G))) (HB xi sigma a a' Ha)). }
  split; intros (Rc & Rc' & P1 & P2 & P3 & P4);
    (split; [exact Rc | split; [exact Rc' |]]).
  - assert (Q1 : cper A rho delta (cfst c) (cfst c')) by (apply I0, P1).
    split; [exact Q1 | split; [apply (J0 _ _ _ _ P1), P2 | split]].
    + intros d xi sigma m A1 B1 rho1 delta1 e Hd He a a' Ha e' Ne.
      apply (IB _ _ _ _ _ _ (proj1 (IA _ _ _ _) Ha)), (P3 d xi sigma m A1 B1 rho1 delta1 e Hd He), Ne.
      apply IA, Ha.
    + intros d xi sigma a Hd Ha; apply (IB _ _ _ _ _ _ (proj1 (IA _ _ _ _) Ha)), P4, IA, Ha; exact Hd.
  - assert (Q1 : RA0 (cfst c) (cfst c')) by (apply I0, P1).
    split; [exact Q1 | split; [apply (J0 _ _ _ _ Q1), P2 | split]].
    + intros d xi sigma m A1 B1 rho1 delta1 e Hd He a a' Ha e' Ne.
      apply (IB _ _ _ _ _ _ Ha), (P3 d xi sigma m A1 B1 rho1 delta1 e Hd He), Ne.
      apply IA, Ha.
    + intros d xi sigma a Hd Ha; apply (IB _ _ _ _ _ _ Ha), P4, IA, Ha; exact Hd.
Qed.

(** * Examples *)

(** The first projection of the pair of [true] and [false] is cofinal
    with [true]. *)
Example ccof_fst_pair_true rho delta : cereg rho ->
  ccof (cfst (ceval (pair ttrue tfalse) rho delta)) (ceval ttrue rho delta).
Proof. apply ccof_fst_pair. Qed.
