(** The semantic rule of variables in C1c's completeness model: a
    variable of a valid context is semantically typed at its weakened
    type. On the way, [cper] and [cteq] at a renamed type are the
    relations at the type under the environment read through the
    renaming.

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46), whose semantic judgments justify the typing
    rules of its Fig. 4.2; here, the rule of variables. Abel interprets
    a type by its value in a domain; here closures hold syntax, and the
    relations at a renamed type are those at the type by NbeSim.v's
    invariance under similarity.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeSim, CartesianPiSigma.NbeSemForm,
    CartesianPiSigma.SyntaxLaws.

    License: MIT. *)

From Loquat.CartesianPiSigma Require Export NbeSim NbeSemForm.
From Loquat.CartesianPiSigma Require Import SyntaxLaws.

(** * The relations at a renamed type *)

(** A renamed type is similar to the type under the environment read
    through the renaming. *)
Lemma cclo_sim_ren_r A xi rho delta :
  cclo_sim (ty_ren xi A) rho delta A (fun k => rho (xi k)) delta.
Proof.
  intros m; exists xi, dvar; rewrite ty_dsubst_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k s; apply rsim_refl]].
Qed.

Corollary cper_ty_ren A xi rho delta c c' : cereg rho ->
  cper (ty_ren xi A) rho delta c c' <-> cper A (fun k => rho (xi k)) delta c c'.
Proof.
  intros G.
  pose proof (fun R R' => proj1 (cper_cteq_sim A) _ _ _ _ _ c c' c c' G (fun k => G (xi k))
    (cclo_sim_ren_r A xi rho delta) R R' R R' (csim_refl c) (csim_refl c')) as E.
  split; intros H; destruct (cper_reg _ _ _ _ _ H) as (R & R'); apply (E R R'), H.
Qed.

Corollary cteq_ty_ren A B xi xi' rho delta rho' delta' : cereg rho -> cereg rho' ->
  cteq (ty_ren xi A) rho delta (ty_ren xi' B) rho' delta' <->
  cteq A (fun k => rho (xi k)) delta B (fun k => rho' (xi' k)) delta'.
Proof.
  intros G G'.
  exact (proj2 (cper_cteq_sim A) _ _ _ _ _ _ _ _ _ _ _ G (fun k => G (xi k)) G'
    (fun k => G' (xi' k)) (cclo_sim_ren_r A xi rho delta) (cclo_sim_ren_r B xi' rho' delta')).
Qed.

(** * Variables *)

(** The variable [n] of [Γ] relates the related environments' entries
    at its type, and the type is equal to itself under them. *)
Lemma cenv_per_var Gamma n A delta : in_ctx Gamma n A ->
  forall rho rho', cereg rho -> cereg rho' -> cenv_per Gamma delta rho rho' ->
    cper A rho delta (rho n) (rho' n).
Proof.
  induction 1 as [Gamma A | Gamma A B n _ IH]; intros rho rho' G G' (H & HA);
    apply cper_ty_ren; try exact G.
  - exact HA.
  - exact (IH _ _ (cereg_ctl _ G) (cereg_ctl _ G') H).
Qed.

Lemma cctx_var Gamma n A delta : in_ctx Gamma n A -> cctx Gamma delta ->
  forall rho rho', cereg rho -> cereg rho' -> cenv_per Gamma delta rho rho' ->
    cteq A rho delta A rho' delta.
Proof.
  induction 1 as [Gamma A | Gamma A B n _ IH]; intros (HG & HA) rho rho' G G' (H & _);
    apply cteq_ty_ren; try assumption.
  - exact (HA _ _ (cereg_ctl _ G) (cereg_ctl _ G') H).
  - exact (IH HG _ _ (cereg_ctl _ G) (cereg_ctl _ G') H).
Qed.

(** Evaluation of a variable reads the environment, from fuel [1] on. *)
Lemma ccof_var n rho delta : cereg rho -> ccof (ceval (var n) rho delta) (rho n).
Proof.
  intros G; split; intros m.
  - exists m; destruct m as [| m]; intros s; [exact I | apply rle_refl].
  - exists (S m); apply (proj1 (G n)); auto.
Qed.

Theorem csem_var phi Gamma n A : csem_ctx phi Gamma -> in_ctx Gamma n A ->
  csem_has_ty phi Gamma (var n) A.
Proof.
  intros HG Hn.
  split; [split; [exact HG |] |];
    intros delta rho rho' Hs G G' H; [exact (cctx_var _ _ _ _ Hn (HG _ Hs) _ _ G G' H) |].
  apply (cper_cle A rho rho delta (rho n) (rho' n)); auto using creg_eval.
  - split; apply cenv_le_refl.
  - apply ccof_sym, ccof_var, G.
  - apply ccof_sym, ccof_var, G'.
  - exact (cenv_per_var _ _ _ _ Hn _ _ G G' H).
Qed.

(** * Examples *)

(** The variable of a boolean context is a boolean. *)
Example csem_var_bool : csem_has_ty nil (TBool :: nil) (var 0) TBool.
Proof.
  apply (csem_var _ _ _ _ (csem_ctx_cons _ _ _ (csem_ctx_nil _) (csem_bool _ _ (csem_ctx_nil _)))
    (in_here nil TBool)).
Qed.
