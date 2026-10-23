(** Similarity of C3's computations and of closures of types, toward
    the invariance of NbeSim.v: a closure is similar to another when its
    type is the other's renamed and substituted in its dimensions, and
    its environment and stage undo both, with witnesses chosen fuel by
    fuel; the closures of the parts of similar types are similar, and so
    are their heads; similar Glue closures have cofibrations that hold
    at the same later stages, and similar [unglue]s. NbeSimNe.v has the
    closures of neutral readings.

    Source: Written here, following C2's NbeSimClo.v (CartesianGlue),
    with the circle among the heads, and through it C1c's NbeSimClo.v
    (CartesianPiSigma), with the lemmas of Glue types and of heads
    (NbePer.v's [ty_head]). C1c's file follows its Similarity.v, whose
    similarity of readings it lifts to computations and closures. Why fuel by
    fuel: a neutral reading of a computation and the similar reading of
    a similar computation are similar by a renaming chosen per reading,
    and only the variables of the neutral's type fix it, so the renaming
    may differ from fuel to fuel (backlog, 2026-10-21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeBoolLaws, CartesianCircle.EvalSimilar,
    CartesianInterval.Decision, CartesianInterval.Stages, LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Import Stages Decision.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianCircle Require Export NbeBoolLaws EvalSimilar.

Import ListNotations.

(** * Similarity of computations and of closures *)

Definition csim (c d : comp) : Prop := forall m, vsim (c m) (d m).

(** [cclo_sim A ρ δ A' ρ' δ']: at each fuel, [A] is [A'] renamed by
    some [ξ] and substituted by some [τ], [ρ] read through [ξ] is
    similar to [ρ'], and [δ ∘ τ] is [δ']. *)
Definition cclo_sim (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  forall m, exists xi tau, A = ty_ren xi (ty_dsubst tau A') /\ seq (dcomp delta tau) delta' /\
    env_sim xi (cat rho m) (cat rho' m).

Lemma csim_refl c : csim c c.
Proof. intros m; apply vsim_refl. Qed.

Lemma csim_shift sigma c d : csim c d -> csim (comp_shift sigma c) (comp_shift sigma d).
Proof. intros H m s; apply H. Qed.

Lemma csim_capp f f' x x' : csim f f' -> csim x x' -> csim (capp f x) (capp f' x').
Proof.
  intros Hf Hx m s. apply (proj1 (proj2 (proj2 (eval_sim m)))); [apply Hf | intros s'; apply Hx].
Qed.

Lemma csim_app xi sigma c d a : csim c d ->
  csim (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma d)) a).
Proof.
  intros H m s. apply (proj1 (proj2 (proj2 (eval_sim m)))); [apply rsim_ren, H | apply vsim_refl].
Qed.

Lemma csim_fst c d : csim c d -> csim (cfst c) (cfst d).
Proof. intros H m s; apply rsim_fst, H. Qed.

Lemma csim_snd c d : csim c d -> csim (csnd c) (csnd d).
Proof. intros H m s; apply rsim_snd; [apply H | intros s'; apply rsim_fst, H]. Qed.

Lemma csim_papp c d r : csim c d -> csim (cpapp c r) (cpapp d r).
Proof. intros H m s; apply (proj1 (proj2 (proj2 (proj2 (eval_sim m))))), H. Qed.

Lemma csim_papp_shift sigma c d r : csim c d ->
  csim (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma d) r).
Proof. intros H; apply csim_papp; intros m s; apply H. Qed.

(** ** Closures *)

Lemma cclo_sim_kripke A rho delta A' rho' delta' xi sigma :
  cclo_sim A rho delta A' rho' delta' ->
  cclo_sim A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta').
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R).
  exists z, tau; split; [exact E | split; [apply seq_sim_comp, S |]].
  intros k s; apply rsim_ren, R.
Qed.

Lemma cclo_sim_shift A rho delta A' rho' delta' sigma :
  cclo_sim A rho delta A' rho' delta' ->
  cclo_sim A (cenv_shift sigma rho) (dcomp sigma delta) A' (cenv_shift sigma rho')
    (dcomp sigma delta').
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R).
  exists z, tau; split; [exact E | split; [apply seq_sim_comp, S |]].
  intros k s; apply R.
Qed.

Lemma cclo_sim_ren A rho delta A' rho' delta' xi :
  cclo_sim A rho delta A' rho' delta' ->
  cclo_sim A (cenv_ren xi rho) delta A' (cenv_ren xi rho') delta'.
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R).
  exists z, tau; split; [exact E | split; [exact S |]].
  intros k s; apply rsim_ren, R.
Qed.

(** The two closures have types of one shape. *)
Definition ty_same_head (A A' : ty) : Prop :=
  match A, A' with
  | TBool, TBool | TS1, TS1 | TPi _ _, TPi _ _ | TSigma _ _, TSigma _ _ | TPath _ _ _, TPath _ _ _
  | TGlue _ _ _ _, TGlue _ _ _ _ => True
  | _, _ => False
  end.

Lemma cclo_sim_head A rho delta A' rho' delta' :
  cclo_sim A rho delta A' rho' delta' -> ty_same_head A A'.
Proof. intros H; destruct (H 0) as (z & tau & -> & _); destruct A'; exact I. Qed.

Lemma cclo_sim_pi_dom A B rho delta A' B' rho' delta' :
  cclo_sim (TPi A B) rho delta (TPi A' B') rho' delta' -> cclo_sim A rho delta A' rho' delta'.
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R); injection E as EA _.
  exists z, tau; auto.
Qed.

Lemma cclo_sim_pi_cod A B rho delta A' B' rho' delta' a a' :
  cclo_sim (TPi A B) rho delta (TPi A' B') rho' delta' -> csim a a' ->
  cclo_sim B (ccons a rho) delta B' (ccons a' rho') delta'.
Proof.
  intros H Ha m; destruct (H m) as (z & tau & E & S & R); injection E as _ EB.
  exists (up_ren z), tau; split; [exact EB | split; [exact S |]].
  intros [| k]; [apply Ha | apply R].
Qed.

Lemma cclo_sim_sigma_fst A B rho delta A' B' rho' delta' :
  cclo_sim (TSigma A B) rho delta (TSigma A' B') rho' delta' ->
  cclo_sim A rho delta A' rho' delta'.
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R); injection E as EA _.
  exists z, tau; auto.
Qed.

Lemma cclo_sim_sigma_snd A B rho delta A' B' rho' delta' a a' :
  cclo_sim (TSigma A B) rho delta (TSigma A' B') rho' delta' -> csim a a' ->
  cclo_sim B (ccons a rho) delta B' (ccons a' rho') delta'.
Proof.
  intros H Ha m; destruct (H m) as (z & tau & E & S & R); injection E as _ EB.
  exists (up_ren z), tau; split; [exact EB | split; [exact S |]].
  intros [| k]; [apply Ha | apply R].
Qed.

Lemma cclo_sim_path_line A a0 a1 rho delta A' a0' a1' rho' delta' r :
  cclo_sim (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  cclo_sim A rho (dscons r delta) A' rho' (dscons r delta').
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R); injection E as EA _ _.
  exists z, (dup tau); split; [exact EA | split; [apply seq_sim_cons, S | exact R]].
Qed.

Lemma cclo_sim_glue_T a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sim (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  cclo_sim T rho delta T' rho' delta'.
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R); injection E as _ ET _ _.
  exists z, tau; auto.
Qed.

Lemma cclo_sim_glue_B a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sim (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  cclo_sim B rho delta B' rho' delta'.
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R); injection E as _ _ _ EB.
  exists z, tau; auto.
Qed.

(** A cofibration and its substitution hold at stages that the
    substitution relates. *)
Lemma decide_sim a tau delta delta' :
  seq (dcomp delta tau) delta' -> decide [] (csubst delta (csubst tau a)) = decide [] (csubst delta' a).
Proof. intros S; rewrite csubst_comp; f_equal; apply csubst_seq, S. Qed.

Lemma cclo_sim_glue_dec a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sim (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  decide [] (csubst delta a) = decide [] (csubst delta' a') /\
  forall sigma, decide [] (csubst (dcomp sigma delta) a) = decide [] (csubst (dcomp sigma delta') a').
Proof.
  intros H; destruct (H 0) as (z & tau & E & S & _); injection E as -> _ _ _.
  split; [| intros sigma]; apply decide_sim; [exact S | apply seq_sim_comp, S].
Qed.

Lemma ty_head_sim A' xi tau delta delta' : seq (dcomp delta tau) delta' ->
  ty_head (ty_ren xi (ty_dsubst tau A')) delta = ty_ren xi (ty_dsubst tau (ty_head A' delta')).
Proof.
  intros S; induction A'; try reflexivity; cbn [ty_dsubst ty_ren ty_head].
  rewrite (decide_sim _ _ _ _ S); destruct (decide [] (csubst delta' c)); [exact IHA'1 | reflexivity].
Qed.

Lemma cclo_sim_ty_head A rho delta A' rho' delta' :
  cclo_sim A rho delta A' rho' delta' ->
  cclo_sim (ty_head A delta) rho delta (ty_head A' delta') rho' delta'.
Proof.
  intros H m; destruct (H m) as (z & tau & -> & S & R).
  exists z, tau; split; [apply ty_head_sim, S | auto].
Qed.

(** Evaluation of similar terms in similar environments. *)
Lemma csim_eval t rho delta t' rho' delta' :
  (forall m, exists xi tau, t = tm_ren xi (tm_dsubst tau t') /\ seq (dcomp delta tau) delta' /\
     env_sim xi (cat rho m) (cat rho' m)) ->
  csim (ceval t rho delta) (ceval t' rho' delta').
Proof.
  intros H m; destruct (H m) as (z & tau & -> & S & R).
  apply (proj1 (eval_sim m)); assumption.
Qed.

Lemma cclo_sim_path_ends A a0 a1 rho delta A' a0' a1' rho' delta' :
  cclo_sim (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  csim (ceval a0 rho delta) (ceval a0' rho' delta') /\
  csim (ceval a1 rho delta) (ceval a1' rho' delta').
Proof.
  intros H; split; apply csim_eval; intros m; destruct (H m) as (z & tau & E & S & R);
    injection E as _ E0 E1; exists z, tau; auto.
Qed.

Lemma cclo_sim_glue_f a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sim (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  csim (ceval f rho delta) (ceval f' rho' delta').
Proof.
  intros H; apply csim_eval; intros m; destruct (H m) as (z & tau & E & S & R);
    injection E as _ _ Ef _; exists z, tau; auto.
Qed.

Lemma cclo_sim_unglue a T f B rho delta a' T' f' B' rho' delta' c c' :
  cclo_sim (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> csim c c' ->
  csim (cunglue a rho delta (ceval f rho delta) c) (cunglue a' rho' delta' (ceval f' rho' delta') c').
Proof.
  intros H Hc m; destruct (H m) as (z & tau & E & S & R); injection E as -> _ -> _.
  apply (proj1 (proj2 (eval_sim m))) with z; [exact R | exact S | | apply Hc].
  apply (proj1 (eval_sim m)); assumption.
Qed.
