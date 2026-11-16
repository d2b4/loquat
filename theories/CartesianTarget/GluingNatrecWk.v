(** The rule of [natrec] in C5's semantic judgments (GluingSemantic.v),
    read at the context extended by the scrutinee, as GluingS1indIh.v
    reads [s1ind]: a glued substitution at two natural numbers drops its
    second entry ([genv_drop1_nat]), so the motive weakened under its
    binder is a semantic type ([gsem_ty_up_wk_nat]); and one at the
    step's context extended by the scrutinee drops its third entry
    ([genv_step_drop]), so the step weakened under its two binders is a
    semantic term ([gsem_step_wk]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingS1indIh.v ([genv_drop1],
    [gsem_ty_up_wk]) and GluingWeaken.v ([gsem_tm_wk]), whose headers
    give the sources. C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingWeaken GluingBaseRules Presupposition.
Import ListNotations.

(** A glued substitution at two natural numbers drops its second entry. *)
Lemma genv_drop1_nat phi Gamma Delta tau rho delta : genv phi (TNat :: TNat :: Gamma) Delta tau rho delta ->
  genv phi (TNat :: Gamma) Delta (scons (tau 0) (fun k => tau (S (S k)))) (ccons (rho 0) (fun k => rho (S (S k)))) delta.
Proof.
  intros Hg; pose proof Hg as (_ & HG & _ & Gr & _ & H).
  pose proof (genv_tail _ _ _ _ _ _ _ (genv_tail _ _ _ _ _ _ _ Hg)) as Ht; pose proof Ht as (_ & _ & _ & Gt & _).
  inversion HG as [| ? ? ? HG1 _]; subst; inversion HG1 as [| ? ? ? HG2 _]; subst.
  destruct (H 0 TNat (in_here _ _)) as (Y & k & Gk); cbn in Y, Gk.
  assert (Q : cteq 0 TNat rho delta TNat (fun k => rho (S (S k))) delta)
    by (exists nat_rel; exact (teq_nat _ _ _ _ _ _ _ (releq_refl _))).
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gt Q) (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg)) as P.
  exact (genv_cons _ _ _ _ _ _ _ _ _ _ Ht (W_nat _ _ HG2) P Y (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gt Q P Gk)).
Qed.

(** The motive weakened under its binder. *)
Theorem gsem_ty_up_wk_nat phi Gamma C : wf_ty phi (TNat :: Gamma) C -> gsem_ty phi (TNat :: Gamma) C ->
  gsem_ty phi (TNat :: TNat :: Gamma) (ty_ren (up_ren S) C).
Proof.
  intros WC (la & IC).
  destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ WC)) as (k & Hk).
  exists (max la k); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_drop1_nat _ _ _ _ _ _ Hg) as Ht; pose proof Ht as (_ & _ & _ & Gt & _).
  assert (Gu : cereg (fun k => rho (up_ren S k))) by (intros n; apply Gr).
  assert (Eu : ceenv (ccons (rho 0) (fun k => rho (S (S k)))) (fun k => rho (up_ren S k)))
    by (intros [| n]; apply comp_eq_refl).
  rewrite ty_dsubst_ren, ty_subst_ren.
  rewrite (ty_subst_ext _ _ (scons (tau 0) (fun k => tau (S (S k))))) by (intros [| n]; reflexivity).
  refine (gty_model _ _ _ _ _ _ _ _ _ _ Gt Gr (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gt Gr) _) (IC _ _ _ _ Ht)).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gt Gt Gt Gu (ceenv_refl _) (seq_refl _) Eu (seq_refl _) (Hk _ _ _ _ Ht)).
Qed.

(** The step's substitution and closure at the context extended by the
    scrutinee, its third entry dropped. *)
Local Notation xi2 := (up_ren (up_ren S)).
Local Notation drop2 f := (scons (f 0) (scons (f 1) (fun k => f (S (S (S k)))))).
Local Notation cdrop2 f := (ccons (f 0) (ccons (f 1) (fun k => f (S (S (S k)))))).

(** A glued substitution at the step's context extended by the scrutinee
    drops its third entry. *)
Lemma genv_step_drop phi Gamma Delta C tau rho delta : wf_ty phi (TNat :: Gamma) C ->
  genv phi (ty_ren (up_ren S) C :: TNat :: TNat :: Gamma) Delta tau rho delta ->
  genv phi (C :: TNat :: Gamma) Delta (drop2 tau) (cdrop2 rho) delta.
Proof.
  intros WC Hg; pose proof Hg as (_ & HG & _ & Gr & _ & H).
  pose proof (genv_drop1_nat _ _ _ _ _ _ (genv_tail _ _ _ _ _ _ _ Hg)) as Ht.
  pose proof Ht as (_ & _ & _ & Gt & _).
  assert (Gu : cereg (fun k => rho (S (up_ren S k)))) by (intros n; apply Gr).
  assert (Eu : ceenv (fun k => rho (S (up_ren S k))) (ccons (rho 1) (fun k => rho (S (S (S k))))))
    by (intros [| n]; apply comp_eq_refl).
  pose proof (in_here (TNat :: TNat :: Gamma) (ty_ren (up_ren S) C)) as Hn.
  destruct (H 0 _ Hn) as (Y & l & Gl).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (in_ctx_wf _ _ _ _ HG Hn)) Hg) as (k & Ck).
  pose proof (proj1 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gr Gr) Ck) as Ck1.
  pose proof (proj1 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gr (fun n => Gr (S n))) Ck1) as Ck2.
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gr Gu Gr Gt (ceenv_refl _) (seq_refl _) Eu (seq_refl _) Ck2) as Q.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gt Q) (genv_cper _ _ _ _ _ _ _ _ Hn Hg)) as P.
  assert (EC : ty_subst tau (ty_dsubst delta (ty_ren S (ty_ren (up_ren S) C)))
               = ty_subst (scons (tau 1) (fun k => tau (S (S (S k))))) (ty_dsubst delta C))
    by (rewrite !ty_dsubst_ren, !ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity).
  rewrite EC in Y, Gl.
  exact (genv_cons _ _ _ _ _ _ _ _ _ _ Ht WC P Y (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gt Q P Gl)).
Qed.

(** The step weakened under its two binders. *)
Theorem gsem_step_wk phi Gamma C s : wf_ty phi (TNat :: Gamma) C ->
  has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C) ->
  gsem_tm phi (C :: TNat :: Gamma) s (natrec_step_ty C) ->
  gsem_tm phi (ty_ren (up_ren S) C :: TNat :: TNat :: Gamma) (tm_ren xi2 s)
    (natrec_step_ty (ty_ren (up_ren S) C)).
Proof.
  intros WC Ts Is Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_step_drop _ _ _ _ _ _ _ WC Hg) as Ht; pose proof Ht as (_ & _ & _ & Gt & _).
  destruct (Is _ _ _ _ Ht) as (l & T & G).
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Ts)) Ht) as (k & Ck).
  assert (Gx : cereg (fun k => rho (xi2 k))) by (intros n; apply Gr).
  assert (Ex : ceenv (cdrop2 rho) (fun k => rho (xi2 k))) by (intros [| [| n]]; apply comp_eq_refl).
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gt Gt Gt Gx (ceenv_refl _) (seq_refl _) Ex (seq_refl _) Ck) as Ck'.
  pose proof (cper_eenv _ _ _ _ _ _ _ Gt Gx Ex (seq_refl _) (genv_tm_cper _ _ _ _ _ _ _ _ Ts Ht)) as P0.
  pose proof (cper_r_ccof _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx)
    (ccof_comp_eq _ _ (comp_eq_eval s _ _ _ _ Ex (seq_refl _))) P0) as P1.
  pose proof (proj2 (cper_ty_ren _ _ _ _ _ _ Gr) P1) as P.
  rewrite <- ty_ren_natrec_step.
  exists (max l k), T; rewrite tm_dsubst_ren, tm_subst_ren.
  rewrite (tm_subst_ext _ _ (drop2 tau)) by (intros [| [| n]]; reflexivity).
  exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gt Gr (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gt Gr) Ck')
    (cper_r_sim _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (csim_ren_eval _ _ _ _) P) G).
Qed.

(** * Examples *)

(** The natural numbers as a motive, weakened under its binder. *)
Example gsem_ty_up_wk_nat_nat : gsem_ty [] [TNat; TNat] (ty_ren (up_ren S) TNat).
Proof.
  pose proof (C_nil []) as Hc.
  assert (HC : wf_ty [] [TNat] TNat) by (apply W_nat; constructor; [exact Hc | apply W_nat, Hc]).
  exact (gsem_ty_up_wk_nat [] [] TNat HC (gsem_W_nat _ _)).
Qed.
