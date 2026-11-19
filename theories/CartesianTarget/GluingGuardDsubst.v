(** The guarded gluing judgments of C5 (GluingGuard.v) along a
    substitution of dimensions [ζ]: a guarded glued substitution at
    [ζ]'s instance of the guard and its context is one at the guard, at
    its stage composed with [ζ] ([ggenv_dsubst]), as GluingWeaken.v's
    [genv_dshift] has it at [dshift] for every glued substitution; so a
    type's and a term's guarded gluing judgments, and an equation of
    terms at every guarded glued substitution, hold at [ζ]'s instances
    ([ggsem_ty_dsubst], [ggsem_tm_dsubst], [ggtm_eq_dsubst]), and under
    a dimension binder ([ggsem_tm_dshift]), given the model's guarded
    judgments at the guard. [scontr_path]'s line and tube sit under
    dimension binders, where its guarded path is judged through its
    shifts. Part (n5d5e4c3g1) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingWeaken.v ([genv_dshift],
    [gsem_tm_dshift]) and GluingGuardEnv.v ([csub_per_dctx]), restated
    over guarded substitutions and every substitution of dimensions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingGuardPathParts.
From Loquat.CartesianTarget Require Import NbeKanLeftSubst NbeSimClo.
Import ListNotations.

(** * Substitutions of dimensions under the guard *)

(** The converse of GluingGuardEnv.v's [csub_per_dctx]. *)
Lemma csub_per_dctx_inv zeta s rho rho2 : cereg rho -> cereg rho2 -> forall Gamma tau1 tau2,
  csub_per (dctx zeta Gamma) s (fun n => tm_dsubst zeta (tau1 n)) rho (fun n => tm_dsubst zeta (tau2 n)) rho2 ->
  csub_per Gamma (dcomp s zeta) tau1 rho tau2 rho2.
Proof.
  intros G G2 Gamma; induction Gamma as [| A Gamma IH]; intros tau1 tau2 H; [exact I |].
  destruct H as (H1 & H2); split; [exact (IH _ _ H1) |].
  change (stl (fun n => tm_dsubst zeta (tau1 n))) with (fun n => tm_dsubst zeta (stl tau1 n)) in H2.
  rewrite <- ty_dsubst_subst in H2.
  apply (proj1 (cper_ty_dsubst _ _ _ _ _ _ G)) in H2.
  exact (proj1 (cper_csim_iff _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G2)
    (creg_eval _ _ _ G) (creg_eval _ _ _ G2) (csim_dsubst_at _ _ _ _) (csim_dsubst_at _ _ _ _)) H2).
Qed.

(** A glued substitution at [ζ]'s instance of a context, at the stage
    composed with [ζ], as GluingWeaken.v's [genv_dshift] at [dshift]. *)
Theorem genv_dsubst zeta phi Gamma Delta tau rho delta : wf_ctx phi Gamma ->
  genv (map (csubst zeta) phi) (dctx zeta Gamma) Delta tau rho delta ->
  genv phi Gamma Delta tau rho (dcomp delta zeta).
Proof.
  intros HG Hg; pose proof Hg as (Hs & HG1 & HD & Gr & Hp & H).
  split.
  { intros c Hc; pose proof (Hs (csubst zeta c) (in_map _ _ _ Hc)) as E.
    exact (proj1 (CartesianInterval_Conj.Semantics.sat_csubst _ _ _) E). }
  split; [exact HG | split; [exact HD | split; [exact Gr | split]]].
  - refine (csub_per_dctx_inv zeta _ _ _ Gr Gr Gamma var var _).
    exact (csub_per_sext _ _ _ _ _ _ _ _ (fun n => eq_refl) (fun n => eq_refl) Hp).
  - intros n B Hn.
    pose proof (in_ctx_dsubst zeta _ _ _ Hn) as Hn'.
    destruct (H _ _ Hn') as (Hy & l & Hl).
    rewrite ty_dsubst_comp in Hy.
    split; [exact Hy |].
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (in_ctx_wf _ _ _ _ HG1 Hn')) Hg) as (k & C).
    exists (max l k).
    rewrite ty_dsubst_comp in Hl.
    refine (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr _ _ Hl).
    + exact (cteq_sym _ _ _ _ _ _ _ Gr Gr (cteq_dsubst_r _ _ _ _ _ zeta _ _ Gr Gr
        (proj1 (cteq_ty_dsubst _ _ _ zeta zeta _ _ _ _ Gr Gr) C))).
    + exact (proj1 (cper_ty_dsubst _ _ _ _ _ _ Gr) (genv_cper _ _ _ _ _ _ _ _ Hn' Hg)).
Qed.

(** The guard at [ζ]'s instance, at the stage composed with [ζ]. *)
Lemma cguard_dsubst zeta Gamma P a k delta rho : cereg rho ->
  cguard (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a) (tm_dsubst zeta k) delta var rho ->
  cguard Gamma P a k (dcomp delta zeta) var rho.
Proof.
  intros G K s Hs.
  assert (Ha : csat (dcomp s delta) [csubst zeta a]).
  { pose proof (csat_seq _ _ _ (seq_sym _ _ (dcomp_assoc s delta zeta)) Hs) as Hs'.
    intros c [<- | []]; apply (proj2 (CartesianInterval_Conj.Semantics.sat_csubst _ _ _)), Hs'; left; reflexivity. }
  pose proof (cereg_shift s _ G) as Gs.
  pose proof (K s Ha) as H.
  refine (csub_per_ext _ _ _ _ _ _ _ _ _ Gs Gs Gs Gs (ceenv_refl _) (ceenv_refl _) (dcomp_assoc s delta zeta) _).
  apply (csub_per_dctx_inv zeta _ _ _ Gs Gs (P :: Gamma)).
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ H); intros [| n]; try reflexivity.
  cbn [scons]; rewrite tm_dsubst_subst; reflexivity.
Qed.

Lemma ghead_dsubst zeta P a k Delta tau delta :
  ghead (ty_dsubst zeta P) (csubst zeta a) (tm_dsubst zeta k) Delta tau delta ->
  ghead P a k Delta tau (dcomp delta zeta).
Proof.
  unfold ghead; rewrite csubst_comp, <- tm_dsubst_ren, <- ty_dsubst_ren, !tm_dsubst_comp, ty_dsubst_comp.
  cbn [tm_dsubst]; exact (fun H => H).
Qed.

(** A guarded glued substitution at [ζ]'s instance of the guard is one
    at the guard, at the stage composed with [ζ]. *)
Theorem ggenv_dsubst zeta phi Gamma P a k Delta tau rho delta : wf_ctx phi (P :: Gamma) ->
  ggenv (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a) (tm_dsubst zeta k)
    Delta tau rho delta ->
  ggenv phi Gamma P a k Delta tau rho (dcomp delta zeta).
Proof.
  intros HG (Hg & K & Hh); pose proof Hg as (_ & _ & _ & Gr & _).
  exact (Logic.conj (genv_dsubst zeta _ (P :: Gamma) _ _ _ _ HG Hg)
    (Logic.conj (cguard_dsubst _ _ _ _ _ _ _ Gr K) (ghead_dsubst _ _ _ _ _ _ _ Hh))).
Qed.

(** * The guarded judgments along a substitution of dimensions *)

Theorem ggsem_ty_dsubst zeta phi Gamma P a k A : wf_ctx phi (P :: Gamma) ->
  cgsem_ty_eq phi Gamma P a k A A -> ggsem_ty phi Gamma P a k A ->
  ggsem_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a) (tm_dsubst zeta k)
    (ty_dsubst zeta A).
Proof.
  intros HG CA (l & IA); destruct (ggenv_cteq_lvl _ _ _ _ _ _ _ CA) as (m & HC).
  exists (max l m); intros Delta tau rho delta Hg.
  pose proof (ggenv_dsubst zeta _ _ _ _ _ _ _ _ _ HG Hg) as Hg'.
  pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  rewrite ty_dsubst_comp.
  exact (gty_model _ _ _ _ _ _ _ _ _ _ Gr Gr (cteq_dsubst_r _ _ _ _ _ zeta _ _ Gr Gr (HC _ _ _ _ Hg')) (IA _ _ _ _ Hg')).
Qed.

Theorem ggsem_tm_dsubst zeta phi Gamma P a k t A : wf_ctx phi (P :: Gamma) ->
  cgsem_tm_eq phi Gamma P a k t t A -> ggsem_tm phi Gamma P a k t A ->
  ggsem_tm (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a) (tm_dsubst zeta k)
    (tm_dsubst zeta t) (ty_dsubst zeta A).
Proof.
  intros HG Ct It Delta tau rho delta Hg.
  pose proof (ggenv_dsubst zeta _ _ _ _ _ _ _ _ _ HG Hg) as Hg'.
  pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  destruct (ggenv_cteq_lvl _ _ _ _ _ _ _ (proj1 Ct)) as (m & HC).
  destruct (It _ _ _ _ Hg') as (l & T & G).
  pose proof (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Ct Hg') as Pc.
  apply (proj2 (cper_ty_dsubst A zeta _ _ _ _ Gr)) in Pc.
  exists (max l m), T; rewrite tm_dsubst_comp.
  refine (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr (cteq_dsubst_r _ _ _ _ _ zeta _ _ Gr Gr (HC _ _ _ _ Hg')) _ G).
  exact (proj2 (cper_csim_iff _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (creg_eval _ _ _ Gr)
    (creg_eval _ _ _ Gr) (creg_eval _ _ _ Gr) (csim_refl _) (csim_dsubst_at _ _ _ _)) Pc).
Qed.

Lemma ggtm_eq_dsubst zeta phi Gamma P a k t u A : wf_ctx phi (P :: Gamma) ->
  ggtm_eq phi Gamma P a k t u A ->
  ggtm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta a) (tm_dsubst zeta k)
    (tm_dsubst zeta t) (tm_dsubst zeta u) (ty_dsubst zeta A).
Proof.
  intros HG E Delta tau rho delta Hg.
  rewrite !tm_dsubst_comp, ty_dsubst_comp; exact (E _ _ _ _ (ggenv_dsubst zeta _ _ _ _ _ _ _ _ _ HG Hg)).
Qed.

(** * Under a dimension binder *)

Corollary ggsem_ty_dshift phi Gamma P a k A : wf_ctx phi (P :: Gamma) ->
  cgsem_ty_eq phi Gamma P a k A A -> ggsem_ty phi Gamma P a k A ->
  ggsem_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) (ty_dshift A).
Proof. exact (ggsem_ty_dsubst dshift phi Gamma P a k A). Qed.

Corollary ggsem_tm_dshift phi Gamma P a k t A : wf_ctx phi (P :: Gamma) ->
  cgsem_tm_eq phi Gamma P a k t t A -> ggsem_tm phi Gamma P a k t A ->
  ggsem_tm (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) (tm_dshift t) (ty_dshift A).
Proof. exact (ggsem_tm_dsubst dshift phi Gamma P a k t A). Qed.

Corollary ggtm_eq_dshift phi Gamma P a k t u A : wf_ctx phi (P :: Gamma) ->
  ggtm_eq phi Gamma P a k t u A ->
  ggtm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k)
    (tm_dshift t) (tm_dshift u) (ty_dshift A).
Proof. exact (ggtm_eq_dsubst dshift phi Gamma P a k t u A). Qed.

(** * Examples *)

(** At [bool] guarded by [true] where [⊤] holds, [true] stays judged
    under a dimension binder. *)
Example ggsem_true_dshift :
  ggsem_tm (cshift_ctx []) (dshift_ctx []) (ty_dshift TBool) (cshift ctop) (tm_dshift ttrue)
    (tm_dshift ttrue) (ty_dshift TBool).
Proof.
  pose proof (C_cons _ _ _ (C_nil []) (W_bool [] [] (C_nil []))) as W1.
  pose proof (cgsem_tm_of [] [] TBool ctop ttrue _ _ _ (csem_true _ _ (csem_ctx_of _ _ W1))) as Ct.
  exact (ggsem_tm_dshift _ _ _ _ _ _ _ W1 Ct (ggsem_tm_of [] [] TBool ctop ttrue _ _ (gsem_T_true _ _))).
Qed.
