(** The [s1ind] whose branch at [loop] is the path abstraction of a
    branch applied at the bound dimension, as C4's NbeS1indVar.v's
    [s1var] reads it under a substitution, related on either side of a
    relation to the [s1ind] of the branch itself ([cper_l_s1ind_beta],
    [cper_r_s1ind_beta]). The two evaluations differ only in the value
    of the branch at [loop]: the redex reads the branch shifted past a
    second copy of the bound dimension, at a lower fuel. Neither is
    cofinal with the other, since their closures hold different terms,
    so they meet at a computation ([cs1w] at [s1wl]) that reads the
    shifted branch at the doubled stage directly: cofinal with the
    redex, and similar to the [s1ind] of the branch by EvalSimilar.v's
    [eval_sim]. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeS1indBeta.v
    (CartesianUniverses), whose header gives the source and departures.
    Departure: C5's evaluation has six more mutual functions before
    [vs1ind], so the projections of [fuel_mono], [eval_sim] and
    [eval_vrel] are six deeper.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Export NbeSubst.
From Loquat.CartesianTarget Require Import NbeSubstWk NbeSimClo EvalStageExt ContextLaws.

(** * The [s1ind] at a value of its branch at [loop] *)

(** The evaluation of [s1ind] with the value of its branch at [loop],
    at each fuel, replaced by [wl]; the [s1ind] itself at the values
    of its branch's path abstraction. *)
Definition cs1w (C : ty) (b x : tm) (rho : cenv) (delta : stage) (wl : nat -> val) : comp :=
  fun m sigma => match m with
    | 0 => RBot
    | S n => vs1ind n C (venv sigma (cat rho (S n))) (dcomp sigma delta)
               (vshift sigma (eval n b (cat rho (S n)) delta)) (vshift sigma (wl n))
               (vshift sigma (eval n x (cat rho (S n)) delta))
    end.

Lemma ceval_cs1w C b l x rho delta m sigma :
  ceval (s1ind C b l x) rho delta m sigma =
  cs1w C b x rho delta (fun n => eval n (plam l) (cat rho (S n)) delta) m sigma.
Proof. destruct m; reflexivity. Qed.

(** Cofinal values give cofinal [s1ind]s, and similar values similar
    ones. *)
Lemma cs1w_le C b x rho delta wl wl' : cereg rho ->
  (forall n, exists n', n <= n' /\ vle (wl n) (wl' n')) ->
  cle (cs1w C b x rho delta wl) (cs1w C b x rho delta wl').
Proof.
  intros G H [| n]; [exists 0; intros s; exact I |].
  destruct (H n) as (n' & Hn & Hw); exists (S n'); intros sigma; cbn [cs1w].
  pose proof (cat_le rho (S n) (S n') G ltac:(lia)) as L.
  apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono n n' Hn)))))))))))))).
  - apply env_le_venv, L.
  - apply seq_refl.
  - apply vle_shift; intros s; apply eval_le; [exact Hn | exact L].
  - apply vle_shift, Hw.
  - apply vle_shift; intros s; apply eval_le; [exact Hn | exact L].
Qed.

Lemma cs1w_sim C b x rho delta wl wl' : (forall n, vsim (wl n) (wl' n)) ->
  csim (cs1w C b x rho delta wl) (cs1w C b x rho delta wl').
Proof.
  intros H [| n] sigma; [reflexivity |]; cbn [cs1w].
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sim n)))))))))))))) as Hs.
  specialize (Hs C (fun k => k) dvar); rewrite ty_dsubst_id, ty_ren_up_id in Hs.
  apply Hs; [apply env_sim_refl | intros i; reflexivity | intros s; apply vsim_refl
    | intros s; apply H | intros s; apply vsim_refl].
Qed.

Lemma creg_cs1w C b x rho delta wl : cereg rho ->
  (forall n n', n <= n' -> vle (wl n) (wl n')) -> (forall n, vrel (wl n) (wl n)) ->
  creg (cs1w C b x rho delta wl).
Proof.
  intros G M V; split.
  - intros [| n] [| n'] Hn s; [exact I | exact I | lia |]; cbn [cs1w].
    pose proof (cat_le rho (S n) (S n') G ltac:(lia)) as L.
    apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono n n' ltac:(lia))))))))))))))).
    + apply env_le_venv, L.
    + apply seq_refl.
    + apply vle_shift; intros s'; apply eval_le; [lia | exact L].
    + apply vle_shift, M; lia.
    + apply vle_shift; intros s'; apply eval_le; [lia | exact L].
  - intros [| n] s s' Hs; [reflexivity |]; cbn [cs1w].
    assert (R : erel (cat rho (S n)) (cat rho (S n))) by (intros k; exact (proj2 (G k) (S n))).
    assert (Ve : forall t, vrel (eval n t (cat rho (S n)) delta) (eval n t (cat rho (S n)) delta))
      by (intros t; apply (proj1 (eval_vrel n)); [exact R | apply seq_refl]).
    apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_vrel n)))))))))))))).
    + apply erel_venv; [exact R | exact Hs].
    + apply dcomp_seq; [exact Hs | apply seq_refl].
    + apply vrel_shift; [apply Ve | exact Hs].
    + apply vrel_shift; [apply V | exact Hs].
    + apply vrel_shift; [apply Ve | exact Hs].
Qed.

(** * The redex and the branch *)

(** The branch shifted past a second copy of the bound dimension, read
    at the doubled stage, at the fuel of the branch's own reading. *)
Definition s1wl (l : tm) (rho : cenv) (delta : stage) (n : nat) : val :=
  match n with
  | 0 => fun _ => RBot
  | S k => fun sigma => RPath (fun r => eval k (tm_dsubst (dup dshift) l) (venv sigma (cat rho (S (S k))))
                                         (dscons r (dscons r (dcomp sigma delta))) dvar)
  end.

Lemma s1wl_sim l rho delta n : vsim (s1wl l rho delta n) (eval n (plam l) (cat rho (S n)) delta).
Proof.
  destruct n as [| k]; intros sigma; [reflexivity |]; intros r; cbn [s1wl eval].
  pose proof (proj1 (eval_sim k) l (fun j => j) (dup dshift)) as H; rewrite tm_ren_id in H.
  apply H; [apply env_sim_refl | intros [| j]; reflexivity].
Qed.

Lemma creg_s1wl l rho delta : cereg rho -> creg (s1wl l rho delta).
Proof.
  intros G; split.
  - intros [| n] [| n'] Hn s; [exact I | exact I | lia |]; intros r; cbn [s1wl].
    apply eval_le; [lia | apply env_le_venv, cat_le; [exact G | lia]].
  - intros [| n] s s' Hs; [reflexivity |]; intros r; cbn [s1wl].
    assert (R : erel (cat rho (S (S n))) (cat rho (S (S n)))) by (intros k; exact (proj2 (G k) _)).
    apply (proj1 (eval_vrel n)); [apply erel_venv; [exact R | exact Hs] | | apply seq_refl].
    intros [| [| i]]; [reflexivity | reflexivity | apply dcomp_seq; [exact Hs | apply seq_refl]].
Qed.

Lemma creg_s1w C b x l rho delta : cereg rho -> creg (cs1w C b x rho delta (s1wl l rho delta)).
Proof.
  intros G; destruct (creg_s1wl l rho delta G) as (M & V); exact (creg_cs1w C b x rho delta _ G M V).
Qed.

(** It is cofinal with the value of the redex's path abstraction. *)
Lemma beta_le_s1wl l rho delta n :
  vle (eval n (plam (papp (tm_dshift (plam l)) (dvar 0))) (cat rho (S n)) delta) (s1wl l rho delta n).
Proof.
  intros sigma; destruct n as [| [| [| i]]]; try exact I; intros r; try exact I.
  cbn [s1wl]; match goal with |- rle _ ?b => set (B := b) end.
  cbn [eval tm_dshift tm_dsubst vpapp]; subst B.
  apply (proj1 (fuel_mono i (S (S i)) ltac:(lia))); [apply env_le_refl |].
  intros [| j]; apply dsubst_id.
Qed.

Lemma s1wl_le_beta l rho delta n : cereg rho ->
  vle (s1wl l rho delta n) (eval (S (S n)) (plam (papp (tm_dshift (plam l)) (dvar 0))) (cat rho (S (S (S n)))) delta).
Proof.
  intros G sigma; destruct n as [| i]; [exact I |]; intros r.
  cbn [s1wl]; match goal with |- rle ?a _ => set (B := a) end.
  cbn [eval tm_dshift tm_dsubst vpapp]; subst B.
  apply (proj1 (fuel_mono i i (le_n i)));
    [intros k s; exact (cat_le rho (S (S i)) (S (S (S (S i)))) G ltac:(lia) k (dcomp s sigma)) |].
  intros [| j]; symmetry; apply dsubst_id.
Qed.

Lemma ccof_s1ind_beta C b l x rho delta : cereg rho ->
  ccof (ceval (s1ind C b (papp (tm_dshift (plam l)) (dvar 0)) x) rho delta) (cs1w C b x rho delta (s1wl l rho delta)).
Proof.
  intros G; split; intros m.
  - destruct (cs1w_le C b x rho delta _ (s1wl l rho delta) G
      (fun n => ex_intro _ n (Logic.conj (le_n n) (beta_le_s1wl l rho delta n))) m) as (m' & H).
    exists m'; intros sigma; rewrite ceval_cs1w; apply H.
  - destruct (cs1w_le C b x rho delta (s1wl l rho delta)
      (fun n => eval n (plam (papp (tm_dshift (plam l)) (dvar 0))) (cat rho (S n)) delta) G
      (fun n => ex_intro _ (S (S n)) (Logic.conj (le_S _ _ (le_S _ _ (le_n n))) (s1wl_le_beta l rho delta n G))) m)
      as (m' & H).
    exists m'; intros sigma; rewrite ceval_cs1w; apply H.
Qed.

Lemma csim_s1w_s1ind C b l x rho delta :
  csim (cs1w C b x rho delta (s1wl l rho delta)) (ceval (s1ind C b l x) rho delta).
Proof. intros m sigma; rewrite ceval_cs1w; apply cs1w_sim, s1wl_sim. Qed.

(** * Moving a side of a relation *)

Lemma cper_r_s1ind_beta X rho0 delta0 c C b l x rho delta : cereg rho0 -> cereg rho ->
  cper X rho0 delta0 c (ceval (s1ind C b (papp (tm_dshift (plam l)) (dvar 0)) x) rho delta) ->
  cper X rho0 delta0 c (ceval (s1ind C b l x) rho delta).
Proof.
  intros G0 G P.
  apply (cper_r_ccof _ _ _ _ _ _ G0 (creg_s1w C b x l rho delta G) (ccof_s1ind_beta C b l x rho delta G)) in P.
  destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_csim_r _ _ _ _ _ _ _ G0 Rc (creg_eval _ _ _ G) (csim_refl c) (csim_s1w_s1ind C b l x rho delta) P).
Qed.

Lemma cper_l_s1ind_beta X rho0 delta0 d C b l x rho delta : cereg rho0 -> cereg rho ->
  cper X rho0 delta0 (ceval (s1ind C b (papp (tm_dshift (plam l)) (dvar 0)) x) rho delta) d ->
  cper X rho0 delta0 (ceval (s1ind C b l x) rho delta) d.
Proof.
  intros G0 G P.
  apply (cper_l_ccof _ _ _ _ _ _ G0 (creg_s1w C b x l rho delta G) (ccof_s1ind_beta C b l x rho delta G)) in P.
  destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_csim_r _ _ _ _ _ _ _ G0 (creg_eval _ _ _ G) Rd (csim_s1w_s1ind C b l x rho delta) (csim_refl d) P).
Qed.
