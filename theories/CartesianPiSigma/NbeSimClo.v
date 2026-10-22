(** Similarity of C1c's computations and of closures of types, toward
    the invariance of NbeSim.v: a closure is similar to another when its
    type is the other's renamed and substituted in its dimensions, and
    its environment and stage undo both, with witnesses chosen fuel by
    fuel; the closures of the parts of similar types are similar, and
    neutral readings of similar regular computations give similar
    closures.

    Source: Written here, following C1c's Similarity.v, whose similarity
    of readings this lifts to computations and closures. Why fuel by
    fuel: a neutral reading of a computation and the similar reading of
    a similar computation are similar by a renaming chosen per reading,
    and only the variables of the neutral's type fix it, so the renaming
    may differ from fuel to fuel (backlog, 2026-10-21).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeBoolLaws, CartesianPiSigma.EvalSimilar,
    LibRen.Renamings, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianPiSigma Require Export NbeBoolLaws EvalSimilar.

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

Lemma csim_app xi sigma c d a : csim c d ->
  csim (capp (cren xi (comp_shift sigma c)) a) (capp (cren xi (comp_shift sigma d)) a).
Proof.
  intros H m s. apply (proj1 (proj2 (eval_sim m))); [apply rsim_ren, H | apply vsim_refl].
Qed.

Lemma csim_fst c d : csim c d -> csim (cfst c) (cfst d).
Proof. intros H m s; apply rsim_fst, H. Qed.

Lemma csim_snd c d : csim c d -> csim (csnd c) (csnd d).
Proof. intros H m s; apply rsim_snd; [apply H | intros s'; apply rsim_fst, H]. Qed.

Lemma csim_papp c d r : csim c d -> csim (cpapp c r) (cpapp d r).
Proof. intros H m s; apply (proj1 (proj2 (proj2 (eval_sim m)))), H. Qed.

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
  | TBool, TBool | TPi _ _, TPi _ _ | TSigma _ _, TSigma _ _ | TPath _ _ _, TPath _ _ _ => True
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

(** ** Neutral readings of similar computations *)

Lemma rsim_ne_inv_r a A' rho' delta' e :
  rsim a (RNe A' rho' delta' e) ->
  exists A rho delta xi tau, a = RNe A rho delta e /\
    A = ty_ren xi (ty_dsubst tau A') /\ env_sim xi rho rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct a as [| A rho delta e0 | | | |]; simpl; try discriminate; try contradiction.
  intros (-> & xi & tau & HA & Hd & Hr); exists A, rho, delta, xi, tau; auto.
Qed.

Lemma rsim_bot_inv a : rsim a RBot -> a = RBot.
Proof. destruct a; simpl; try discriminate; try contradiction; reflexivity. Qed.

(** A neutral reading of a regular computation and the similar reading
    of a similar regular computation give similar closures, with the
    neutrals' environments. *)
Lemma cclo_sim_cne c d sigma m A rho delta e A' rho' delta' e' :
  creg c -> creg d -> csim c d ->
  c m sigma = RNe A rho delta e -> d m sigma = RNe A' rho' delta' e' ->
  cclo_sim A (cne_env c sigma) delta A' (cne_env d sigma) delta'.
Proof.
  intros (Mc & _) (Md & _) H Hc Hd.
  pose proof (H m sigma) as T; rewrite Hc, Hd in T.
  destruct (rsim_ne_inv _ _ _ _ _ T) as (A1 & rho1 & delta1 & xi & tau & E1 & EA & _ & Sd).
  injection E1 as <- _ <- _.
  intros m'; destruct (le_ge_dec m m') as [L | L].
  - pose proof (Mc _ _ L sigma) as Lc; pose proof (Md _ _ L sigma) as Ld.
    rewrite Hc in Lc; rewrite Hd in Ld.
    destruct (c m' sigma) as [| A2 rho2 delta2 e2 | | | |] eqn:Ec; try contradiction.
    destruct (d m' sigma) as [| A3 rho3 delta3 e3 | | | |] eqn:Ed; try contradiction.
    destruct Lc as (<- & Dc & _ & _); destruct Ld as (<- & Dd & _ & _).
    pose proof (H m' sigma) as T'; rewrite Ec, Ed in T'.
    destruct T' as (_ & z & tau' & EA' & Sd' & R').
    exists z, tau'; split; [exact EA' | split].
    + intros i; rewrite (Dd i); rewrite <- (Sd' i); unfold dcomp.
      apply dsubst_ext; intros n; apply Dc.
    + intros k s; unfold cat, cne_env; rewrite Ec, Ed; apply R'.
  - pose proof (Md _ _ L sigma) as Ld; rewrite Hd in Ld.
    destruct (d m' sigma) as [t | A3 rho3 delta3 e3 | | | |] eqn:Ed; simpl in Ld;
      try discriminate; try contradiction.
    + destruct Ld as (<- & Dd & _ & _).
      pose proof (H m' sigma) as T'; rewrite Ed in T'.
      destruct (rsim_ne_inv_r _ _ _ _ _ T') as (A2 & rho2 & delta2 & z & tau' & Ec & EA' & R' & Sd').
      pose proof (Mc _ _ L sigma) as Lc; rewrite Ec, Hc in Lc.
      destruct Lc as (-> & Dc & _ & _).
      exists z, tau'; split; [exact EA' | split].
      * intros i; rewrite <- (Dd i); rewrite <- (Sd' i); unfold dcomp.
        apply dsubst_ext; intros n; symmetry; apply Dc.
      * intros k s; unfold cat, cne_env; rewrite Ec, Ed; apply R'.
    + pose proof (H m' sigma) as T'; rewrite Ed in T'; apply rsim_bot_inv in T'.
      exists xi, tau; split; [exact EA | split; [exact Sd |]].
      intros k s; unfold cat, cne_env; rewrite T', Ed; reflexivity.
Qed.
