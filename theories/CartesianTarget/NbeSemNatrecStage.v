(** The natural numbers' eliminator in C5's completeness model where its
    scrutinee reads zero or a successor at every stage: [cnatrec] under
    a shift of stage ([comp_eq_shift_cnatrec]); the predecessors of
    scrutinees related at [nat], from a stage at which they read a
    successor, related at [nat] ([nat_rel_pred]), and such a scrutinee
    related to the successor of its predecessor ([nat_rel_succ_pred]);
    and [cnatrec] related to its base where its scrutinee reads zero at
    every stage ([cper_cnatrec_zero]), and to its step under the
    predecessor and the recursive call where it reads a successor at
    every stage ([cper_cnatrec_succ]), the cases at zero and at a
    successor of [natrec]'s congruence. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSumrecBranch.v
    ([cper_sumrec_branch]), whose scrutinee reads an injection at every
    stage where [natrec]'s reads zero or a successor. C4 has no natural
    numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeNeNatrec NbeNatrecStep NbeCperStat NbeKanNat NbeSemNat NbeShiftSumId
  EvalStage NbeSumHead.

(** * [cnatrec] under a shift of stage *)

Lemma creg_cpred c : creg c -> creg (cpred c).
Proof.
  intros (M & V); split; [intros m m' Hm; apply vle_vpred, M, Hm | intros m; apply vrel_pred, V].
Qed.

Lemma comp_eq_shift_cnatrec tau C s E delta wz x : cereg E -> creg wz -> creg x ->
  comp_eq (comp_shift tau (cnatrec C s E delta wz x))
    (cnatrec C s (cenv_shift tau E) (dcomp tau delta) (comp_shift tau wz) (comp_shift tau x)).
Proof.
  intros G (_ & Vz) (_ & Vx) [| m] sigma; [apply req_refl |].
  unfold comp_shift at 1; cbn [cnatrec]; apply rrel_req.
  apply (proj1 (proj2 (proj2 (proj2 (proj2 (eval_vrel m)))))).
  - exact (erel_venv_comp _ sigma sigma tau (fun k => proj2 (G k) (S m)) (seq_refl _)).
  - exact (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
  - exact (vrel_shift_nat _ _ sigma sigma tau (Vz m) (vrel_shift _ _ _ _ (Vz m) (seq_refl _)) (seq_refl _)).
  - exact (vrel_shift_nat _ _ sigma sigma tau (Vx m) (vrel_shift _ _ _ _ (Vx m) (seq_refl _)) (seq_refl _)).
Qed.

(** * Predecessors at [nat] *)

Lemma cnf_cpred x sigma s0 u : (forall m s, rnfs (x m s)) -> cnf x (dcomp s0 sigma) (tsucc u) ->
  cnf (cpred (comp_shift sigma x)) s0 u.
Proof.
  intros B (m & H); exists m; intros m' Hm; specialize (H m' Hm).
  cbv [cpred vpred comp_shift vshift].
  destruct (B m' (dcomp s0 sigma)) as [E | (t & E)]; rewrite E in H |- *; cbn in H; [discriminate |].
  injection H as ->; reflexivity.
Qed.

Section Pred.

Variables (x : comp) (sigma : stage) (t : tm).
Hypotheses (Rx : creg x) (Nx : cnumeric x) (H : cnf x sigma (tsucc t)).

(** From the stage [σ], the scrutinee reads at each later stage a
    successor, whose predecessor its predecessor reads. *)
Lemma cnf_succ_later s0 : exists u, cnf x (dcomp s0 sigma) (tsucc u).
Proof.
  destruct Nx as (_ & S & _); destruct (S sigma s0 _ H) as (t0 & H0 & E0).
  destruct E0 as (u0 & -> & _); exists u0; exact H0.
Qed.

Lemma cpred_cnf_iff s0 u : cnf (cpred (comp_shift sigma x)) s0 u <-> cnf x (dcomp s0 sigma) (tsucc u).
Proof.
  destruct (cnf_succ_later s0) as (u0 & H0).
  pose proof (cnf_cpred x sigma s0 u0 (proj1 Nx) H0) as P.
  split; intros Hu.
  - rewrite (cnf_unique _ _ _ _ Hu P); exact H0.
  - pose proof (cnf_unique _ _ _ _ Hu H0) as E; injection E as ->; exact P.
Qed.

Lemma cnumeric_pred : cnumeric (cpred (comp_shift sigma x)).
Proof.
  pose proof Nx as (B & S & W); split; [| split].
  - intros m s; cbv [cpred vpred comp_shift vshift].
    destruct (B m (dcomp s sigma)) as [E | (t1 & E)]; rewrite E; [left; reflexivity |].
    destruct t1; right; eexists; reflexivity.
  - intros s0 s u Hu; apply cpred_cnf_iff in Hu.
    destruct (S _ s _ Hu) as (t1 & H1 & (u1 & -> & E1)).
    exists u1; split; [| exact E1]; apply cpred_cnf_iff.
    exact (cnf_seq _ _ _ _ Rx (seq_sym _ _ (dcomp_assoc_seq _ _ _ _ (seq_refl s))) H1).
  - apply (nwf_incl _ _ (nwf_inv _ W sigma t H)); intros s0 u Hu; exact (proj1 (cpred_cnf_iff s0 u) Hu).
Qed.

(** The scrutinee from the stage [σ] is the successor of its
    predecessor. *)
Lemma nat_rel_succ_pred : nat_rel (comp_shift sigma x) (csucc (cpred (comp_shift sigma x))).
Proof.
  pose proof (creg_cpred _ (creg_shift sigma _ Rx)) as Rp.
  split; [apply creg_shift, Rx | split; [apply creg_succ, Rp | split; [apply cnumeric_shift; assumption |]]].
  split; [apply cnumeric_succ; [exact Rp | exact cnumeric_pred] |].
  intros s0; destruct (cnf_succ_later s0) as (u0 & H0); exists (tsucc u0); split; [exact H0 |].
  apply cnf_succ; [intros m; apply (proj1 cnumeric_pred) | apply cpred_cnf_iff, H0].
Qed.

End Pred.

(** The predecessors of scrutinees related at [nat], from a stage at
    which they read a successor, are related at [nat]. *)
Lemma nat_rel_pred x x' sigma t : nat_rel x x' -> cnf x sigma (tsucc t) ->
  nat_rel (cpred (comp_shift sigma x)) (cpred (comp_shift sigma x')).
Proof.
  intros Hn H; pose proof Hn as (Rx & Rx' & Nx & Nx' & _).
  pose proof (proj1 (nat_rel_cnf _ _ _ _ Hn) H) as H'.
  split; [apply creg_cpred, creg_shift, Rx | split; [apply creg_cpred, creg_shift, Rx' |]].
  split; [exact (cnumeric_pred _ _ _ Rx Nx H) | split; [exact (cnumeric_pred _ _ _ Rx' Nx' H') |]].
  intros s0; destruct (cnf_succ_later _ _ _ Nx H s0) as (u0 & H0); exists u0.
  split; [apply (cpred_cnf_iff _ _ _ Nx H), H0 |].
  apply (cpred_cnf_iff _ _ _ Nx' H'), (nat_rel_cnf _ _ _ _ Hn), H0.
Qed.

(** * [cnatrec] at zero and at a successor at every stage *)

Section Glue.

Variables (X : ty) (rhoX : cenv) (deltaX : stage) (C : ty) (s : tm) (E : cenv) (delta : stage) (wz x : comp).
Hypotheses (GX : cereg rhoX) (G : cereg E) (Rz : creg wz) (Rx : creg x).

(** Where the scrutinee reads zero at every stage, [cnatrec] is
    related to its base. *)
Lemma cper_cnatrec_zero : (forall s', cnf x s' tzero) -> cper X rhoX deltaX wz wz ->
  cper X rhoX deltaX (cnatrec C s E delta wz x) wz.
Proof.
  intros Hz Hd; pose proof Hd as (k & R & D & _).
  apply (cper_glue k _ _ _ _ _ GX (ex_intro _ R D) (creg_cnatrec _ _ _ _ _ _ G Rz Rx) Hd); intros s'.
  exists (comp_shift s' wz); split; [apply cper_shift; [exact GX | exact Hd] |].
  left; exact (rcof_cnatrec_zero C s E delta wz x s' G (proj1 Rz) Rx (Hz s')).
Qed.

(** The step under the predecessor and the recursive call. *)
Local Notation dstep := (ceval s (ccons (cnatrec C s E delta wz (cpred x)) (ccons (cpred x) E)) delta).

(** Where the scrutinee reads a successor at every stage, [cnatrec] is
    related to its step under the predecessor and the recursive
    call. *)
Lemma cper_cnatrec_succ : (forall s', exists t, cnf x s' (tsucc t)) -> cper X rhoX deltaX dstep dstep ->
  cper X rhoX deltaX (cnatrec C s E delta wz x) dstep.
Proof.
  intros Hs Hd; pose proof Hd as (k & R & D & _).
  pose proof (creg_cpred _ Rx) as Rp.
  assert (Ge : cereg (ccons (cnatrec C s E delta wz (cpred x)) (ccons (cpred x) E)))
    by (apply cereg_ccons; [apply creg_cnatrec; assumption | apply cereg_ccons; assumption]).
  apply (cper_glue k _ _ _ _ _ GX (ex_intro _ R D) (creg_cnatrec _ _ _ _ _ _ G Rz Rx) Hd); intros s'.
  exists (comp_shift s' dstep); split; [apply cper_shift; [exact GX | exact Hd] |].
  left; destruct (Hs s') as (t & Ht).
  eapply rcof_trans; [exact (rcof_cnatrec_succ C s E delta wz x s' G (proj1 Rz) Rx t Ht) |].
  apply rcof_req; intros m.
  assert (Ee : ceenv (cenv_shift s' (ccons (cnatrec C s E delta wz (cpred x)) (ccons (cpred x) E)))
                 (ccons (cnatrec C s (cenv_shift s' E) (dcomp s' delta) (comp_shift s' wz)
                           (cpred (comp_shift s' x)))
                    (ccons (cpred (comp_shift s' x)) (cenv_shift s' E))))
    by (intros [| [| j]]; [exact (comp_eq_shift_cnatrec s' C s E delta wz (cpred x) G Rz Rp)
                          | apply comp_eq_refl | apply comp_eq_refl]).
  exact (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_eval s' s _ delta Ge)
                            (comp_eq_eval _ _ _ _ _ Ee (seq_refl _))) m dvar).
Qed.

End Glue.

(** * Examples *)

(** The predecessor of the constant numeral one reads zero. *)
Example cnf_cpred_one sigma :
  cnf (cpred (comp_shift sigma (fun _ _ => RNf (tsucc tzero)))) dvar tzero.
Proof. exists 0; intros m _; reflexivity. Qed.
