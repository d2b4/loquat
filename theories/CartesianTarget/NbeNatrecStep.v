(** The natural numbers' eliminator [natrec] in C5's completeness model
    over a computation of its scrutinee ([cnatrec]), cofinal with an
    evaluated [natrec] ([ccof_natrec]) and regular over regular
    computations ([creg_cnatrec]): where the scrutinee reads zero
    at a stage, it reads there its base ([rcof_cnatrec_zero]), and where
    it reads a successor, its step under the predecessor and the
    [natrec] over the predecessor from that stage on
    ([rcof_cnatrec_succ]), the recursive call by which [natrec]'s
    congruence is to induct on the scrutinee's well-founded
    predecessors (NbeNwf.v). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSumrecInj.v
    ([rcof_sumrec_inj]), whose branch binds the payload where the step
    binds the predecessor and the recursive call. C4 has no natural
    numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Import NbeNeNatrec NbeS1Agree EvalStageExt.

(** * [natrec] over a computation *)

(** The predecessor of a computation, reading by reading. *)
Definition cpred (c : comp) : comp := fun m => vpred (c m).

(** [natrec] with motive [C] and step [s] under [E] and [δ], over the
    base [wz] and the scrutinee [x], each read one fuel below. *)
Definition cnatrec (C : ty) (s : tm) (E : cenv) (delta : stage) (wz x : comp) : comp :=
  fun m sigma =>
    match m with
    | 0 => RBot
    | S n => vnatrec n C s (venv sigma (cat E m)) (dcomp sigma delta) (vshift sigma (wz n)) (vshift sigma (x n))
    end.

(** An evaluated [natrec] is cofinal with [natrec] over its evaluated
    base and scrutinee. *)
Lemma ccof_natrec C z s u rho delta : cereg rho ->
  ccof (ceval (natrec C z s u) rho delta) (cnatrec C s rho delta (ceval z rho delta) (ceval u rho delta)).
Proof.
  intros G; split; intros [| n]; [exists 0; intros sigma; exact I | | exists 0; intros sigma; exact I |].
  - exists (S (S n)); intros sigma; unfold ceval; rewrite eval_natrec; cbn [cnatrec].
    apply vnatrec_le; try lia; try apply seq_refl.
    all: first [apply env_le_venv, cat_le; [exact G | lia]
               | apply vle_shift; intros s'; apply eval_le; [lia | apply cat_le; [exact G | lia]]].
  - exists (S n); intros sigma; unfold ceval; rewrite eval_natrec; cbn [cnatrec].
    apply vnatrec_le; try lia; try apply seq_refl.
    all: first [apply env_le_refl
               | apply vle_shift; intros s'; apply eval_le; [lia | apply cat_le; [exact G | lia]]].
Qed.

(** [natrec] over regular computations is regular. *)
Lemma creg_cnatrec C s E delta wz x : cereg E -> creg wz -> creg x -> creg (cnatrec C s E delta wz x).
Proof.
  intros G (Mz & Vz) (Mx & Vx); split.
  - intros [| n] [| n'] Hn sigma; try exact I; [lia |]; cbn [cnatrec].
    apply vnatrec_le; try lia; try apply seq_refl.
    all: first [apply env_le_venv, cat_le; [exact G | lia] | apply vle_shift; first [apply Mz; lia | apply Mx; lia]].
  - intros [| n] sigma sigma' Hs; [reflexivity | cbn [cnatrec]].
    apply (proj1 (proj2 (proj2 (proj2 (proj2 (eval_vrel n)))))); [| apply dcomp_seq; [exact Hs | apply seq_refl] | |].
    + apply erel_venv; [intros k; exact (proj2 (G k) (S n)) | exact Hs].
    + apply vrel_shift; [apply Vz | exact Hs].
    + apply vrel_shift; [apply Vx | exact Hs].
Qed.

(** * At zero and at a successor *)

Lemma rnfo_nf_ne a t : rnfo a = Some t -> t <> abort -> a = RNf t.
Proof. destruct a; cbn; intros H N; try discriminate; try (injection H as <-; contradiction); congruence. Qed.

(** From a fuel on, the scrutinee reads at [σ] what it reads there. *)
Lemma cnf_at x sigma t : creg x -> t <> abort -> cnf x sigma t ->
  exists m0, forall m, m0 <= m -> vshift sigma (x m) dvar = RNf t.
Proof.
  intros R N (m0 & H); exists m0; intros m Hm.
  apply (creg_nf _ _ _ _ _ R (seq_sym _ _ (dcomp_id_l sigma))), rnfo_nf_ne; [apply H, Hm | exact N].
Qed.

Lemma vnatrec_succ n C s rho delta wz x t : x dvar = RNf (tsucc t) ->
  vnatrec (S n) C s rho delta wz x
  = eval n s (econs (fun sigma => vnatrec n C s (venv sigma rho) (dcomp sigma delta) (vshift sigma wz)
                                    (vshift sigma (vpred x)))
                (econs (vpred x) rho)) delta dvar.
Proof. intros E; cbn [vnatrec]; rewrite E; reflexivity. Qed.

Lemma vle_vpred v v' : vle v v' -> vle (vpred v) (vpred v').
Proof.
  intros H tau; unfold vpred; generalize (H tau); destruct (v tau), (v' tau); cbn; intros L;
    try exact I; try contradiction; try discriminate; try exact L; try reflexivity.
  injection L as ->; destruct t; reflexivity.
Qed.

Section Stage.

Variables (C : ty) (s : tm) (E : cenv) (delta : stage) (wz x : comp) (sigma : stage).
Hypotheses (G : cereg E) (Rz : cmono wz) (Rx : creg x).

Lemma cnatrec_mono m m' : m <= m' -> rle (cnatrec C s E delta wz x m sigma) (cnatrec C s E delta wz x m' sigma).
Proof.
  intros Hm; destruct m as [| n]; [exact I |]; destruct m' as [| n']; [lia |]; cbn [cnatrec].
  apply vnatrec_le; try lia; try apply seq_refl.
  all: first [apply env_le_venv, cat_le; [exact G | lia]
             | apply vle_shift; first [apply Rz; lia | apply (proj1 Rx); lia]].
Qed.

(** Where the scrutinee reads zero, [natrec] reads its base. *)
Lemma rcof_cnatrec_zero : cnf x sigma tzero ->
  rcof (fun m => cnatrec C s E delta wz x m sigma) (fun m => comp_shift sigma wz m dvar).
Proof.
  intros H; destruct (cnf_at x sigma tzero Rx ltac:(discriminate) H) as (m0 & Hm).
  assert (Ez : forall n, m0 <= S n -> cnatrec C s E delta wz x (S (S n)) sigma = comp_shift sigma wz (S n) dvar)
    by (intros n Hn; cbn [cnatrec vnatrec]; rewrite (Hm (S n) Hn); reflexivity).
  split; intros m.
  - exists (S (Nat.max m m0)).
    eapply rle_trans; [apply (cnatrec_mono m (S (S (Nat.max m m0)))); lia |].
    rewrite Ez by lia; apply rle_refl.
  - exists (S (S (Nat.max m m0))); rewrite Ez by lia.
    exact (vle_shift sigma _ _ (Rz m (S (Nat.max m m0)) ltac:(lia)) dvar).
Qed.


(** The recursive call: [natrec] over the predecessor from the stage
    [σ] on. *)
Local Notation crec := (cnatrec C s (cenv_shift sigma E) (dcomp sigma delta) (comp_shift sigma wz)
                          (cpred (comp_shift sigma x))).

(** Where the scrutinee reads a successor, [natrec] reads its step
    under the predecessor and the recursive call. *)
Lemma rcof_cnatrec_succ t : cnf x sigma (tsucc t) ->
  rcof (fun m => cnatrec C s E delta wz x m sigma)
    (fun m => ceval s (ccons crec (ccons (cpred (comp_shift sigma x)) (cenv_shift sigma E)))
                (dcomp sigma delta) m dvar).
Proof.
  intros H; destruct (cnf_at x sigma (tsucc t) Rx ltac:(discriminate) H) as (m0 & Hm).
  assert (Es : forall n, m0 <= S n -> cnatrec C s E delta wz x (S (S n)) sigma
    = eval n s (econs (fun tau => vnatrec n C s (venv tau (venv sigma (cat E (S (S n)))))
                                   (dcomp tau (dcomp sigma delta)) (vshift tau (vshift sigma (wz (S n))))
                                   (vshift tau (vpred (vshift sigma (x (S n))))))
                 (econs (vpred (vshift sigma (x (S n)))) (venv sigma (cat E (S (S n))))))
        (dcomp sigma delta) dvar)
    by (intros n Hn; exact (vnatrec_succ _ _ _ _ _ _ _ _ (Hm (S n) Hn))).
  pose proof (proj1 Rx) as Mx.
  split; intros m.
  - exists (S (S (Nat.max m m0))).
    eapply rle_trans; [apply (cnatrec_mono m (S (S (Nat.max m m0)))); lia |].
    rewrite Es by lia; unfold ceval; apply eval_le; [lia |].
    intros [| [| k]]; cbn [cat ccons econs].
    + intros tau; cbn beta; cbn [cnatrec]; apply vnatrec_le; try lia; try apply seq_refl.
      all: first [apply env_le_refl | apply vle_refl].
    + apply vle_vpred, vle_shift, Mx; lia.
    + apply vle_refl.
  - exists (S (S (Nat.max m m0))); rewrite Es by lia; unfold ceval; apply eval_le; [lia |].
    intros [| [| k]]; cbn [cat ccons econs].
    + destruct m as [| n]; [intros ?; exact I |]; intros tau; cbn beta; cbn [cnatrec].
      apply vnatrec_le; try lia; try apply seq_refl.
      all: first [apply env_le_venv; apply (env_le_venv sigma (cat E (S n))), cat_le; [exact G | lia]
                 | apply vle_shift, (vle_shift sigma (wz n)), Rz; lia
                 | apply vle_shift, (vle_vpred (vshift sigma (x n))), vle_shift, Mx; lia].
    + apply vle_vpred, vle_shift, Mx; lia.
    + apply vle_shift, (cat_le E m (S (S (Nat.max m m0))) G ltac:(lia) k).
Qed.

End Stage.

(** * Examples *)

(** [natrec] over no fuel reads nothing. *)
Example cnatrec_zero_fuel C s E delta wz x sigma : cnatrec C s E delta wz x 0 sigma = RBot.
Proof. reflexivity. Qed.
