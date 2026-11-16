(** Variables in C5's gluing (Gluing.v), for the rule of [natrec]: a
    variable reflected at a type a derivation glues at every stage is
    glued to its reflection ([gl_var]); a variable of the natural
    numbers, and its successor, is glued as its own normal form; and
    glued substitutions extend under the binder of a motive over the
    natural numbers ([genv_motive_nat]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, in the form of C5's GluingEmptyrec.v
    ([gl_var0_empty], [genv_motive_empty]) and GluingReflectVar.v
    ([gout_var]), whose headers give the sources. C4 has no natural
    numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingBranch GluingBaseRules GluingReflect NbeSemNatrecNe NbeSumHead.
Import ListNotations.

(** * A reflected variable *)

(** A variable reflected at a type a derivation glues at every stage is glued to
    its reflection. *)
Lemma gl_var l A rho delta Gamma n T : cereg rho -> wf_ctx [] Gamma -> in_ctx Gamma n T ->
  gty l A rho delta Gamma T -> cper A rho delta (creflect A rho delta (var n)) (creflect A rho delta (var n)) ->
  gl l A rho delta Gamma T (var n) (creflect A rho delta (var n)).
Proof.
  intros Gr Wc Hn Ht Px sigma.
  destruct (Ht sigma) as (P & E & D & Hp).
  exists P, E; split; [exact D |]; cbn [tm_dsubst].
  pose proof (cereg_shift sigma _ Gr) as Gs.
  refine (glu_reflect _ _ _ _ _ _ _ _ _ (var n) _ D Gs Hp _ (cper_shift _ _ _ _ _ sigma Gr Px) _).
  - exact (no_var _ _ _ (T_var _ _ _ _ (wf_ctx_dsubst sigma _ Wc) (in_ctx_dsubst sigma _ _ _ Hn))).
  - refine (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id _ sigma (creg_reflect _ _ _ _ Gr))) _).
    apply rcof_req; intros m; apply req_reflect; [intros k s; apply req_refl | apply seq_refl].
Qed.

(** * Under the predecessor's variable *)

(** The natural numbers' variable, at any closure. *)
Lemma gl_var_nat l rho delta Delta n : cereg rho -> wf_ctx [] Delta -> in_ctx Delta n TNat ->
  gl l TNat rho delta Delta TNat (var n) (fun _ _ => RNf (var n)).
Proof.
  intros Gr Wc Hn s.
  eexists; eexists; split; [apply glu_nat; [apply gty_same_refl | apply gtm_same_refl] |].
  assert (Hv : has_ty [] (dctx s Delta) (var n) TNat).
  { exact (T_var _ _ _ _ (wf_ctx_dsubst s _ Wc) (in_ctx_dsubst s _ _ _ Hn)). }
  split.
  - refine (Logic.conj (proj1 (cper_reg _ _ _ _ _ (cper_nat_rnf (var n) rho delta Gr))) (Logic.conj Hv _)).
    exact (tyof_nat_self _ _ _ (wf_ctx_dsubst s _ Wc)).
  - intros m; split; [exact I |]; intros t Ht; injection Ht as <-.
    apply nf_ne_nat, no_var, Hv.
Qed.

(** The successor of the natural numbers' variable, at any closure. *)
Lemma gl_succ_var_nat l rho delta Delta n : cereg rho -> wf_ctx [] Delta -> in_ctx Delta n TNat ->
  gl l TNat rho delta Delta TNat (tsucc (var n)) (fun _ _ => RNf (tsucc (var n))).
Proof.
  intros Gr Wc Hn s.
  eexists; eexists; split; [apply glu_nat; [apply gty_same_refl | apply gtm_same_refl] |].
  assert (Hv : has_ty [] (dctx s Delta) (var n) TNat).
  { exact (T_var _ _ _ _ (wf_ctx_dsubst s _ Wc) (in_ctx_dsubst s _ _ _ Hn)). }
  split.
  - refine (Logic.conj (proj1 (cper_reg _ _ _ _ _ (cper_nat_rnf (tsucc (var n)) rho delta Gr)))
      (Logic.conj (T_succ _ _ _ Hv) _)).
    exact (tyof_nat_self _ _ _ (wf_ctx_dsubst s _ Wc)).
  - intros m; split; [exact I |]; intros t Ht; injection Ht as <-.
    exact (nf_succ _ _ (var n) _ (Typing.E_refl _ _ _ _ (T_succ _ _ _ Hv)) (nf_ne_nat _ _ _ (no_var _ _ _ Hv))).
Qed.

Lemma genv_motive_nat phi Gamma Delta tau rho delta : genv phi Gamma Delta tau rho delta ->
  genv phi (TNat :: Gamma) (TNat :: Delta) (scons (var 0) (fun n => tm_ren S (tm_dsubst dvar (tau n))))
    (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta).
Proof.
  apply genv_motive_at; [reflexivity | reflexivity | exact W_nat | exact (fun r d Gr => cper_nat_rnf (var 0) r d Gr) | |
    intros G r d tau' xi D _ _; exists 0, nat_rel; apply teq_nat, releq_refl |].
  - split; intros m; exists 1; intros s; [destruct m; cbn; reflexivity || exact I | cbn; reflexivity].
  - intros l r d D Gr Wc; exact (gl_var_nat l r d (TNat :: D) 0 Gr Wc (in_here _ _)).
Qed.

(** * Examples *)

(** The variable of the context [nat] is glued as itself. *)
Example gl_var_nat_one rho : cereg rho -> gl 0 TNat rho dvar [TNat] TNat (var 0) (fun _ _ => RNf (var 0)).
Proof.
  intros Gr; pose proof (C_nil []) as Hc.
  exact (gl_var_nat 0 rho dvar [TNat] 0 Gr (C_cons _ _ _ Hc (W_nat _ _ Hc)) (in_here [] TNat)).
Qed.
