(** Similarity of C5's computations and of closures of types: a closure
    is similar to another when its type is the other's renamed and
    substituted in its dimensions, and its environment and stage undo
    both, with witnesses chosen fuel by fuel; the closures of the parts
    of similar types are similar, and similar Glue closures have
    cofibrations that hold at the same later stages, and similar
    [unglue]s. [csim] and [cclo_sim] are defined in NbeKanClause.v,
    before the relations. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeSimClo.v
    (CartesianUniverses), with the parts of sums and identity types.


    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianTarget Require Export EvalSimilar NbePer NbeRegular.
From Loquat.CartesianTarget Require Import SyntaxLaws ContextLaws.
Import ListNotations.

(** * Similarity of computations and of closures *)

Lemma csim_refl c : csim c c.
Proof. intros m; apply vsim_refl. Qed.

Lemma csim_shift sigma c d : csim c d -> csim (comp_shift sigma c) (comp_shift sigma d).
Proof. intros H m s; apply H. Qed.

Lemma csim_ren xi c d : csim c d -> csim (cren xi c) (cren xi d).
Proof. intros H m s; apply rsim_ren, H. Qed.

Lemma csim_capp f f' x x' : csim f f' -> csim x x' -> csim (capp f x) (capp f' x').
Proof.
  intros Hf Hx m s; destruct (eval_sim m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Happ & _).
  apply Happ; [apply Hf | intros s'; apply Hx].
Qed.

Lemma csim_fst c d : csim c d -> csim (cfst c) (cfst d).
Proof. intros H m s; apply rsim_fst, H. Qed.

Lemma csim_snd c d : csim c d -> csim (csnd c) (csnd d).
Proof. intros H m s; apply rsim_snd; [apply H | intros s'; apply rsim_fst, H]. Qed.

Lemma csim_snd_at c d a b : csim c d -> csim a b -> csim (csnd_at c a) (csnd_at d b).
Proof. intros H Ha m s; apply rsim_snd; [apply H | intros s'; apply Ha]. Qed.

Lemma csim_papp c d r : csim c d -> csim (cpapp c r) (cpapp d r).
Proof. intros H m s; destruct (eval_sim m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp & _); apply Hp, H. Qed.

(** Evaluation of similar terms in similar environments. *)
Lemma csim_eval t rho delta t' rho' delta' :
  (forall m, exists xi tau, t = tm_ren xi (tm_dsubst tau t') /\ seq (dcomp delta tau) delta' /\
     env_sim xi (cat rho m) (cat rho' m)) ->
  csim (ceval t rho delta) (ceval t' rho' delta').
Proof.
  intros H m; destruct (H m) as (z & tau & -> & S & R).
  apply (proj1 (eval_sim m)); assumption.
Qed.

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

(** The two closures have types of one shape, at one level for the
    universes. *)
Definition ty_same_head (A A' : ty) : Prop :=
  match A, A' with
  | TBool, TBool | TS1, TS1 | TNat, TNat | TEmpty, TEmpty | TUnit, TUnit
  | TPi _ _, TPi _ _ | TSigma _ _, TSigma _ _ | TPath _ _ _, TPath _ _ _
  | TSum _ _, TSum _ _ | TId _ _ _, TId _ _ _
  | TGlue _ _ _ _, TGlue _ _ _ _ | TEl _, TEl _ => True
  | TU j, TU j' => j = j'
  | _, _ => False
  end.

Lemma ty_same_head_sym A A' : ty_same_head A A' -> ty_same_head A' A.
Proof. destruct A, A'; simpl; auto. Qed.

Lemma cclo_sim_head A rho delta A' rho' delta' :
  cclo_sim A rho delta A' rho' delta' -> ty_same_head A A'.
Proof. intros H; destruct (H 0) as (z & tau & -> & _); destruct A'; simpl; reflexivity. Qed.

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

Lemma cclo_sim_path_ends A a0 a1 rho delta A' a0' a1' rho' delta' :
  cclo_sim (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  csim (ceval a0 rho delta) (ceval a0' rho' delta') /\
  csim (ceval a1 rho delta) (ceval a1' rho' delta').
Proof.
  intros H; split; apply csim_eval; intros m; destruct (H m) as (z & tau & E & S & R);
    injection E as _ E0 E1; exists z, tau; auto.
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

Lemma cclo_sim_glue_dec a T f B rho delta a' T' f' B' rho' delta' :
  cclo_sim (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  decide [] (csubst delta a) = decide [] (csubst delta' a') /\
  forall sigma, decide [] (csubst (dcomp sigma delta) a) = decide [] (csubst (dcomp sigma delta') a').
Proof.
  intros H; destruct (H 0) as (z & tau & E & S & _); injection E as -> _ _ _.
  split; [| intros sigma]; rewrite csubst_comp; f_equal; apply csubst_ext;
    [exact S | apply seq_sim_comp, S].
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
  destruct (eval_sim m) as (Hev & _ & _ & _ & _ & _ & _ & _ & Hu & _).
  apply Hu with z; [exact R | exact S | apply Hev; assumption | apply Hc].
Qed.

Lemma cclo_sim_sum_l A B rho delta A' B' rho' delta' :
  cclo_sim (TSum A B) rho delta (TSum A' B') rho' delta' -> cclo_sim A rho delta A' rho' delta'.
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R); injection E as EA _.
  exists z, tau; auto.
Qed.

Lemma cclo_sim_sum_r A B rho delta A' B' rho' delta' :
  cclo_sim (TSum A B) rho delta (TSum A' B') rho' delta' -> cclo_sim B rho delta B' rho' delta'.
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R); injection E as _ EB.
  exists z, tau; auto.
Qed.

Lemma cclo_sim_id_ty A a0 a1 rho delta A' a0' a1' rho' delta' :
  cclo_sim (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' ->
  cclo_sim A rho delta A' rho' delta'.
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R); injection E as EA _ _.
  exists z, tau; auto.
Qed.

Lemma cclo_sim_id_ends A a0 a1 rho delta A' a0' a1' rho' delta' :
  cclo_sim (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' ->
  csim (ceval a0 rho delta) (ceval a0' rho' delta') /\
  csim (ceval a1 rho delta) (ceval a1' rho' delta').
Proof.
  intros H; split; apply csim_eval; intros m; destruct (H m) as (z & tau & E & S & R);
    injection E as _ E0 E1; exists z, tau; auto.
Qed.

(** The decodings' terms evaluate to similar computations. *)
Lemma cclo_sim_el t rho delta t' rho' delta' :
  cclo_sim (TEl t) rho delta (TEl t') rho' delta' ->
  csim (ceval t rho delta) (ceval t' rho' delta').
Proof.
  intros H; apply csim_eval; intros m; destruct (H m) as (z & tau & E & S & R);
    injection E as Et; exists z, tau; auto.
Qed.

(** * Examples *)

(** A closure is similar to itself. *)
Example cclo_sim_refl A rho delta : cclo_sim A rho delta A rho delta.
Proof.
  intros m; exists (fun k => k), dvar; split; [rewrite ty_dsubst_id, ty_ren_id; reflexivity |].
  split; [intros i; reflexivity | intros k; apply vsim_refl].
Qed.
