(** C4's [s1ind] on computations at a stage where its scrutinee reads a
    stuck composition: from a fuel at which the scrutinee reads one,
    [s1ind] reads the evaluation of [s1ind_com] under the base, the
    tube read as a path and the branches ([vs1ind_hcom]), and so is
    cofinal at that stage with the evaluation of [s1ind_com] under the
    environment of the scrutinee's base and tube, as computations, and
    of the branches. That environment is stated by its parts, a tube and
    a base ([cs1envp]), and is regular where they and the branches
    are. At a later stage, the substitution of dimensions passes
    through [s1ind_comt] ([tm_dsubst_s1ind_comt]), and the shifted
    environment is that of the shifted parts
    ([ceenv_shift_cs1envp]). Part (n3d8d4b4a) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's S1indReadings.v, for
    [s1ind_comt] and [vs1ind_hcom], and NbeHcomS1ind.v (CartesianCircle),
    unchanged but for C4's names.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNeS1ind, CartesianUniverses.NbePerS1,
    CartesianUniverses.NbeCofS1, CartesianUniverses.NbeSbS1,
    CartesianUniverses.ComLaws, CartesianUniverses.NbeBeta,
    CartesianUniverses.FuelOrder, CartesianUniverses.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbeNeS1ind NbePerS1.
From Loquat.CartesianUniverses Require Import NbeCofS1 NbeSbS1 ComLaws NbeBeta FuelOrder Fuel.

(** The right side of [E_s1ind_com] that [vs1ind] evaluates at a
    stuck composition: the motive [C] under the base, the tube, and the
    branches at [base] and [loop], variables [0] to [3]. *)
Definition s1ind_comt (C : ty) (r r' : dim) (a : cof) : tm :=
  s1ind_com (ty_ren (up_ren (fun k => 4 + k)) C) (var 2) (papp (var 3) (dvar 0)) r r' a
    (papp (var 1) (dvar 0)) (var 0).

Lemma vs1ind_hcom n C rho delta wb wl x r r' a t u :
  x dvar = RHcom r r' a t u -> vs1ind (S n) C rho delta wb wl x =
  eval n (s1ind_comt (ty_dsubst delta C) r r' a) (econs u (econs (vtube t) (econs wb (econs wl rho))))
    dvar dvar.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

(** The environment of [s1ind_comt] for a tube [t], a base [u] and the
    branches [wb] and [wl] under [rho]: the base, the tube read as a
    path, then the branches. *)
Definition cs1envp (t u wb wl : comp) (rho : cenv) : cenv :=
  ccons u (ccons (fun m => vtube (t m)) (ccons wb (ccons wl rho))).

(** For the scrutinee [y], the base and the tube of the stuck
    compositions [y] reads. *)
Definition cs1env (y wb wl : comp) (rho : cenv) : cenv := cs1envp (chtube y) (chbase y) wb wl rho.

(** A regular tube, read as a path, is regular. *)
Lemma creg_vtube t : creg t -> creg (fun m => vtube (t m)).
Proof.
  intros [Mt Vt]; split; [intros m m' Hm; apply vle_vtube, Mt, Hm | intros m; apply vrel_tube, Vt].
Qed.

Lemma creg_cs1tube y : creg y -> creg (fun m => vtube (chtube y m)).
Proof. intros Ry; apply creg_vtube, (creg_tube_base _ Ry). Qed.

(** The environment of [s1ind_comt] is regular where its parts are. *)
Lemma cereg_cs1envp t u wb wl rho : creg t -> creg u -> creg wb -> creg wl -> cereg rho ->
  cereg (cs1envp t u wb wl rho).
Proof.
  intros Rt Ru Rb Rl G.
  apply cereg_ccons; [exact Ru |].
  apply cereg_ccons; [apply creg_vtube, Rt |]; apply cereg_ccons; [| apply cereg_ccons]; assumption.
Qed.

Lemma cereg_cs1env y wb wl rho : creg y -> creg wb -> creg wl -> cereg rho ->
  cereg (cs1env y wb wl rho).
Proof. intros Ry; apply cereg_cs1envp; apply (creg_tube_base _ Ry). Qed.

(** * At a later stage *)

(** The substitution of dimensions passes through [s1ind_comt]. *)
Lemma tm_dsubst_s1ind_comt s C r r' a :
  tm_dsubst s (s1ind_comt C r r' a) = s1ind_comt (ty_dsubst s C) (dsubst s r) (dsubst s r') (csubst s a).
Proof. unfold s1ind_comt; rewrite tm_dsubst_s1ind_com, ty_dsubst_ren; reflexivity. Qed.

(** The environment of [s1ind_comt] shifted to the stage [s] is that
    of the shifted parts, the tube shifted past its direction. *)
Lemma ceenv_shift_cs1envp s t u wb wl rho : creg t ->
  ceenv (cenv_shift s (cs1envp t u wb wl rho))
    (cs1envp (comp_shift (dup s) t) (comp_shift s u) (comp_shift s wb) (comp_shift s wl) (cenv_shift s rho)).
Proof.
  intros (_ & Vt) [| [| [| [| k]]]] m sigma; try apply req_refl.
  apply req_path; intros z; apply rrel_req, Vt.
  intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn; destruct (s n); reflexivity.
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
    eapply rle_trans; [apply (cmono_eval _ _ _ (cereg_mono _ G) m (S (S (Nat.max m m0)))); lia |].
    rewrite Ec; unfold ceval; apply eval_le; [lia | exact Hle].
  - destruct (E (Nat.max m m0) ltac:(lia)) as (E1 & Ec & Hle & _).
    rewrite Ec; unfold ceval; apply eval_le; [lia |]; apply Hle; lia.
Qed.

End Hcom.
