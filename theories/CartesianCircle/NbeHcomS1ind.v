(** C3's [s1ind] on computations at a stage where its scrutinee reads a
    stuck composition: from a fuel at which the scrutinee reads one,
    [s1ind] reads the evaluation of [s1ind_com] under the base, the
    tube read as a path and the branches ([vs1ind_hcom]), and so is
    cofinal at that stage with the evaluation of [s1ind_com] under the
    environment of the scrutinee's base and tube, as computations, and
    of the branches. That environment is regular where the scrutinee
    and the branches are.

    Source: Written here, after C3's NbeNeS1ind.v, whose cofinality of
    [s1ind] with its branch at [base] it restates at a stuck
    composition, with C3's Evaluation.v ([vs1ind]); the scrutinee's
    readings at fuels below and above the one [s1ind] reads it at bound
    the tube and base it composes, as C3's NbeS1Order.v orders them.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeNeS1ind, CartesianCircle.S1indReadings,
    CartesianCircle.NbeS1Order, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianCircle Require Export NbeNeS1ind.
From Loquat.CartesianCircle Require Import S1indReadings NbeS1Order.

(** The environment of [s1ind_comt] for the scrutinee [y] and the
    branches [wb] and [wl] under [rho]: the base and the tube, read as
    a path, of the stuck compositions [y] reads, then the branches. *)
Definition cs1env (y wb wl : comp) (rho : cenv) : cenv :=
  ccons (chbase y) (ccons (fun m => vtube (chtube y m)) (ccons wb (ccons wl rho))).

Lemma vle_vtube t t' : vle t t' -> vle (vtube t) (vtube t').
Proof. intros H s; cbn; intros s'; apply H. Qed.

(** The tube and the base of a regular computation are regular, and so
    is the environment of [s1ind_comt]. *)
Lemma creg_tube_base c : creg c -> creg (chtube c) /\ creg (chbase c).
Proof.
  intros (M & V); destruct (cmono_tube_base _ M) as (Mt & Mb).
  split; (split; [assumption |]); intros m s s' Hs; unfold chtube, chbase;
    pose proof (V m dvar dvar (seq_refl _)) as V0;
    destruct (c m dvar); cbn in V0 |- *; try reflexivity;
    destruct V0 as (_ & _ & _ & Vt & Vu); auto.
Qed.

Lemma cereg_cs1env y wb wl rho : creg y -> creg wb -> creg wl -> cereg rho ->
  cereg (cs1env y wb wl rho).
Proof.
  intros Ry Rb Rl G; destruct (creg_tube_base _ Ry) as ((Mt & Vt) & Rb0).
  apply cereg_ccons; [exact Rb0 |]; apply cereg_ccons; [| apply cereg_ccons; [| apply cereg_ccons]];
    try assumption.
  split; [intros m m' Hm; apply vle_vtube, Mt, Hm | intros m; apply vrel_tube, Vt].
Qed.

Section Hcom.

Variables (C : ty) (b l x : tm) (rho : cenv) (delta sigma : stage) (r r' : dim) (a : cof).
Hypotheses (G : cereg rho) (H : chcom (comp_shift sigma (ceval x rho delta)) r r' a).

Local Notation X := (comp_shift sigma (ceval x rho delta)).
Local Notation env := (cs1env X (comp_shift sigma (ceval b rho delta))
                         (comp_shift sigma (ceval (plam l) rho delta)) (cenv_shift sigma rho)).
Local Notation D := (ceval (s1ind_comt (ty_dsubst (dcomp sigma delta) C) r r' a) env dvar).

(** From a fuel on, [s1ind] reads at [σ] the evaluation of
    [s1ind_comt] under an environment that lies between [env] at the
    fuels up to the scrutinee's and [env] two fuels later. *)
Lemma ceval_s1ind_hcom : exists m0, forall n, m0 <= n -> exists E,
  ceval (s1ind C b l x) rho delta (S (S n)) sigma
  = eval n (s1ind_comt (ty_dsubst (dcomp sigma delta) C) r r' a) E dvar dvar /\
  (forall m, m <= S n -> env_le (cat env m) E) /\ env_le E (cat env (S (S n))).
Proof.
  destruct H as (m0 & Hm); exists m0; intros n Hn.
  set (rho2 := cat rho (S (S n))).
  set (v := eval (S n) x rho2 delta (dcomp dvar sigma)).
  assert (L : forall m, m <= S n -> rle (X m dvar) v).
  { intros m Hm1; unfold v; cbv [comp_shift vshift ceval].
    apply eval_le; [exact Hm1 | apply cat_le; [exact G | lia]]. }
  assert (U : rle v (X (S (S n)) dvar)).
  { unfold v; cbv [comp_shift vshift ceval]; apply eval_le; [lia | apply env_le_refl]. }
  destruct (Hm (S n) ltac:(lia)) as (t0 & u0 & E0).
  pose proof (L (S n) (le_n _)) as L0; rewrite E0 in L0.
  destruct (rle_hcom_inv _ _ _ _ _ _ L0) as (t & u & Ev & _).
  exists (econs u (econs (vtube t) (econs (vshift sigma (eval (S n) b rho2 delta))
            (econs (vshift sigma (eval (S n) (plam l) rho2 delta)) (venv sigma rho2))))).
  split; [| split].
  - unfold ceval at 1; rewrite eval_s1ind; apply vs1ind_hcom; exact Ev.
  - intros m Hm1; pose proof (vle_tube_base _ _ (L m Hm1)) as (Ht & Hu); rewrite Ev in Ht, Hu.
    intros [| [| [| [| k]]]] s; cbv beta iota delta [cat cs1env ccons econs].
    + exact (Hu s).
    + exact (vle_vtube _ _ Ht s).
    + unfold comp_shift, vshift, ceval, rho2; apply eval_le; [lia | apply cat_le; [exact G | lia]].
    + unfold comp_shift, vshift, ceval, rho2; apply eval_le; [lia | apply cat_le; [exact G | lia]].
    + unfold rho2; apply (cat_le rho m (S (S n)) G ltac:(lia)).
  - pose proof (vle_tube_base _ _ U) as (Ht & Hu); rewrite Ev in Ht, Hu.
    intros [| [| [| [| k]]]] s; cbv beta iota delta [cat cs1env ccons econs].
    + exact (Hu s).
    + exact (vle_vtube _ _ Ht s).
    + unfold comp_shift, vshift, ceval, rho2; apply eval_le; [lia | apply env_le_refl].
    + unfold comp_shift, vshift, ceval, rho2; apply eval_le; [lia | apply env_le_refl].
    + apply rle_refl.
Qed.

(** So at that stage [s1ind] reads, up to the fuel, what the evaluation
    of [s1ind_comt] under [env] reads at the stage [dvar]. *)
Lemma rcof_s1ind_hcom :
  rcof (fun m => ceval (s1ind C b l x) rho delta m sigma) (fun m => D m dvar).
Proof.
  destruct ceval_s1ind_hcom as (m0 & E).
  split; intros m; exists (S (S (Nat.max m m0))).
  - destruct (E (Nat.max m m0) ltac:(lia)) as (E1 & Ec & _ & Hle).
    eapply rle_trans; [apply (cmono_eval _ _ _ (cenv_mono_reg _ G) m (S (S (Nat.max m m0)))); lia |].
    rewrite Ec; unfold ceval; apply eval_le; [lia | exact Hle].
  - destruct (E (Nat.max m m0) ltac:(lia)) as (E1 & Ec & Hle & _).
    rewrite Ec; unfold ceval; apply eval_le; [lia |]; apply Hle; lia.
Qed.

End Hcom.
