(** The step of a [natrec] in C5's semantic judgments (GluingSemantic.v),
    at the closure a neutral [natrec] reads it in: under the
    predecessor's variable and the recursive call reflected at the
    motive, glued substitutions extend by the two variables
    (GluingNatVar.v), and so the step has a readback, which is a normal
    form it is related to. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, in the form of C5's GluingS1indBranch.v
    ([gl_loop_branch]), and of the step's readback in C5's
    NbeSemNatrecNe.v ([natrec_step_rb]), whose headers give the
    sources. C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingNatVar GluingBranch GluingBaseRules GluingComNat GluingReflect
  NbeSemNatrecNe NbeSemNat NbeRenLaws.
Import ListNotations.

Section NatrecStep.
  Variables (phi : list cof) (Gamma : list ty) (C : ty) (s : tm).
  Hypotheses (HC : wf_ty phi (TNat :: Gamma) C)
    (Ts : has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C))
    (IC : gsem_ty phi (TNat :: Gamma) C) (Is : gsem_tm phi (C :: TNat :: Gamma) s (natrec_step_ty C)).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
  Local Notation s' := (tm_subst (up (up tau)) (tm_dsubst delta s)).
  Local Notation dS := (dcomp dvar delta).
  Local Notation rS2 := (cenv_ren S (cenv_ren S (cenv_shift dvar rho))).
  Local Notation rSS := (cenv_ren (fun k => S (S k)) (cenv_shift dvar rho)).
  Local Notation tSS := (fun n => tm_ren (fun k => S (S k)) (tm_dsubst dvar (tau n))).
  Local Notation cvn := (fun (_ : nat) (_ : stage) => RNf (var 1)).
  Local Notation csv := (fun (_ : nat) (_ : stage) => RNf (tsucc (var 1))).
  Local Notation D2 := (C0 :: TNat :: Delta).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 Hg)).
  Let HG : wf_ctx phi Gamma := proj1 (proj2 Hg).
  Let GSS : cereg rSS := cereg_ren _ _ (cereg_shift dvar _ Gr).

  Lemma gstep_wf_motive : wf_ty [] (TNat :: Delta) C0.
  Proof.
    pose proof (genv_wf_ty _ _ _ _ _ _ (genv_motive_nat _ _ _ _ _ _ Hg) _ HC) as H.
    rewrite ty_motive_eq in H; exact H.
  Qed.

  Lemma gstep_wf : wf_ctx [] D2.
  Proof. exact (C_cons _ _ _ (C_cons _ _ _ HD (W_nat _ _ HD)) gstep_wf_motive). Qed.

  (** The substitution weakened past the two variables. *)
  Lemma genv_step_ss : genv phi Gamma D2 tSS rSS dS.
  Proof.
    refine (genv_later dvar (fun k => S (S k)) _ _ _ _ _ _ _ Hg _ gstep_wf).
    rewrite dctx_id; exact (ren_ok_comp _ _ _ _ _ (ren_ok_shift _ _) (ren_ok_shift _ _)).
  Qed.

  (** Under the predecessor's variable. *)
  Lemma genv_step_nat : genv phi (TNat :: Gamma) D2 (scons (var 1) tSS) (ccons cvn rSS) dS.
  Proof.
    pose proof (in_there _ _ C0 _ (in_here Delta TNat)) as H1'; cbn [ty_ren] in H1'.
    apply (genv_cons _ _ _ _ _ _ _ _ _ 0 genv_step_ss (W_nat _ _ HG) (cper_nat_rnf (var 1) _ _ GSS)).
    - refine (gtie_ccof _ _ _ _ _ (proj1 (cper_reg _ _ _ _ _ (cper_nat_rnf (var 1) _ dS GSS))) _
        (gtie_var _ _ _ TNat _ dS GSS H1' _)).
      + split; intros m; exists 1; intros s0; [destruct m; cbn; reflexivity || exact I | cbn; reflexivity].
      + intros tau' xi D' _ _; exists 0, nat_rel; apply teq_nat, releq_refl.
    - exact (gl_var_nat 0 _ _ _ 1 GSS gstep_wf H1').
  Qed.

  Let GN : cereg (ccons cvn rSS) := proj1 (proj2 (proj2 (proj2 genv_step_nat))).

  (** The motive at the step's binders is the motive weakened. *)
  Lemma gstep_motive_eq : ty_subst (scons (var 1) tSS) (ty_dsubst dS C) = ty_ren S C0.
  Proof.
    assert (E : ty_dsubst dS C = ty_dsubst delta C).
    { transitivity (ty_dsubst dvar (ty_dsubst delta C)); [rewrite ty_dsubst_comp; reflexivity | apply ty_dsubst_id]. }
    rewrite E, ty_ren_subst; apply ty_subst_ext; intros [| n]; [reflexivity |]; cbn.
    rewrite tm_dsubst_id, tm_ren_comp; reflexivity.
  Qed.

  (** The recursive call, reflected at the motive. *)
  Local Notation R := (creflect C (ccons cvn rSS) dS (var 0)).

  Lemma genv_step : genv phi (C :: TNat :: Gamma) D2 (scons (var 0) (scons (var 1) tSS)) (ccons R (ccons cvn rSS)) dS.
  Proof.
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ HC) genv_step_nat) as (k & CT).
    pose proof (cper_creflect _ _ _ _ _ GN (nterm_var 0) CT) as PR.
    pose proof (in_here (TNat :: Delta) C0) as H0; rewrite <- gstep_motive_eq in H0.
    destruct IC as (lC & ICl).
    apply (genv_cons _ _ _ _ _ _ _ _ _ lC genv_step_nat HC PR).
    - exact (gtie_var _ _ _ C _ dS GN H0 (genv_ty_rel _ _ _ _ _ _ _ HC genv_step_nat)).
    - exact (gl_var _ _ _ _ _ _ _ GN gstep_wf H0 (ICl _ _ _ _ genv_step_nat) PR).
  Qed.

  Let HgS := genv_step.
  Let GS : cereg (ccons R (ccons cvn rSS)) := proj1 (proj2 (proj2 (proj2 HgS))).
  Local Notation tS := (scons (var 0) (scons (var 1) tSS)).

  Lemma gstep_dsubst_eq : ty_dsubst dS C = ty_dsubst delta C.
  Proof. transitivity (ty_dsubst dvar (ty_dsubst delta C)); [rewrite ty_dsubst_comp; reflexivity | apply ty_dsubst_id]. Qed.

  (** The motive at the successor of the predecessor's variable is the step's type. *)
  Lemma gstep_ty_eq : ty_subst (scons (tsucc (var 1)) tSS) (ty_dsubst dS C) = natrec_step_ty C0.
  Proof.
    unfold natrec_step_ty; rewrite gstep_dsubst_eq, ty_subst_comp; apply ty_subst_ext; intros [| n]; [reflexivity |]; cbn.
    rewrite tm_subst_ren, tm_dsubst_id, <- (tm_subst_id (tau n)) at 1; rewrite tm_ren_subst.
    apply tm_subst_ext; reflexivity.
  Qed.

  Lemma gstep_ty_eq2 : ty_subst tS (ty_dsubst dS (natrec_step_ty C)) = natrec_step_ty C0.
  Proof.
    rewrite <- gstep_ty_eq, ty_dsubst_natrec_step; unfold natrec_step_ty; rewrite ty_subst_comp.
    apply ty_subst_ext; intros [| n]; reflexivity.
  Qed.

  Lemma gstep_tm_eq : tm_subst tS (tm_dsubst dS s) = s'.
  Proof.
    assert (E : tm_dsubst dS s = tm_dsubst delta s).
    { transitivity (tm_dsubst dvar (tm_dsubst delta s)); [rewrite tm_dsubst_comp; reflexivity | apply tm_dsubst_id]. }
    rewrite E; apply tm_subst_ext; intros [| [| n]]; [reflexivity | reflexivity |]; cbn.
    rewrite tm_dsubst_id, tm_ren_comp; reflexivity.
  Qed.

  (** The step, at the closure a neutral [natrec] reads it in: its readback, and the
      normal form it is related to. *)
  Theorem gl_natrec_step : exists ts,
    crb C (ccons csv rS2) dS (ceval s (ccons (creflect C (ccons cvn rS2) dS (var 0)) (ccons cvn rS2)) dS) ts /\
    nf_of D2 (natrec_step_ty C0) s' ts.
  Proof.
    pose proof genv_step_ss as Hss; pose proof Hss as (Hs & _ & _ & _ & Hp & _).
    pose proof (cper_nat_rnf (var 1) _ dS GSS) as PN; destruct (cper_reg _ _ _ _ _ PN) as (Rn & _).
    pose proof (cper_nat_rnf (tsucc (var 1)) _ dS GSS) as PS; destruct (cper_reg _ _ _ _ _ PS) as (Rs & _).
    assert (Gv : cereg (ccons csv rSS)) by (apply cereg_ccons; assumption).
    pose proof (creg_reflect C _ dS (var 0) GN) as Rr.
    (* In the model, the step's type at its binders is the motive at the successor. *)
    destruct (proj2 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ HC))) as (lC & HCl).
    assert (Esub : csub_per (TNat :: Gamma) dS (scons (tsucc (var 1)) (fun k => var (S (S k))))
                     (ccons R (ccons cvn rSS)) var (ccons csv rSS)).
    { split.
      - apply (csub_per_wk_l _ _ (fun k => var (S k)) _ _ _ _ GN Gv Rr).
        exact (csub_per_wk _ _ _ _ _ _ _ _ GSS GSS Rn Rs Hp).
      - change (cper TNat (ccons R (ccons cvn rSS)) dS (ceval (tsucc (var 1)) (ccons R (ccons cvn rSS)) dS)
          (ceval (var 0) (ccons csv rSS) dS)).
        pose proof (cper_nat_rnf (tsucc (var 1)) _ dS GS) as PE.
        refine (cper_r_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ Gv) (ccof_sym _ _ (ccof_var 0 _ dS Gv)) _).
        refine (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) _ PE).
        apply (ccof_trans _ (csucc (ceval (var 1) (ccons R (ccons cvn rSS)) dS))).
        + exact (ccof_succ _ _ (ccof_sym _ _ (ccof_var 1 _ dS GS))).
        + exact (ccof_sym _ _ (ccof_eval_succ _ _ _ GS)). }
    pose proof (HCl _ _ _ _ _ Hs GS Gv Esub) as TS; rewrite ty_subst_id in TS.
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Ts HgS) as Pw.
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GS Gv TS) Pw) as Pw'.
    (* The step, glued at the motive at the successor. *)
    destruct (Is _ _ _ _ HgS) as (l1 & T1 & Gs).
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GS Gv TS Pw' Gs) as G1.
    (* The motive at the successor of the predecessor's variable, glued. *)
    pose proof (in_there _ _ C0 _ (in_here Delta TNat)) as H1; cbn [ty_ren] in H1.
    assert (HgV : genv phi (TNat :: Gamma) D2 (scons (tsucc (var 1)) tSS) (ccons csv rSS) dS).
    { apply (genv_cons _ _ _ _ _ _ _ _ _ 0 Hss (W_nat _ _ HG) PS).
      - pose proof (genv_tm_tie _ _ _ _ _ _ (tsucc (var 0)) TNat
          (T_succ _ _ _ (T_var _ _ _ _ (C_cons _ _ _ HG (W_nat _ _ HG)) (in_here _ _))) genv_step_nat) as Y0.
        cbn in Y0.
        refine (gtie_ccof _ _ _ _ _ Rs _ Y0).
        exact (ccof_trans _ _ _ (ccof_eval_succ _ _ _ GN) (ccof_succ _ _ (ccof_var 0 _ dS GN))).
      - exact (gl_succ_var_nat 0 _ _ _ 1 GSS gstep_wf H1). }
    destruct IC as (lC' & ICl).
    pose proof (ICl _ _ _ _ HgV) as Hty; rewrite gstep_ty_eq in Hty.
    pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gv Hty G1) as G2.
    pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Ts HgS) as Y; rewrite gstep_ty_eq2 in Y.
    destruct (cper_crb_self _ _ _ _ Gv Pw') as (ts & Hts).
    pose proof (gl_reify _ _ _ _ _ _ _ _ _ Gv G2 Y Pw' Hts) as N.
    rewrite gstep_tm_eq in N.
    exists ts; split; [| exact N].
    assert (E2 : ceenv rSS rS2) by exact (ceenv_sym _ _ (ceenv_ren_comp _ _ _)).
    assert (EN : ceenv (ccons cvn rSS) (ccons cvn rS2)) by (intros [| k]; [apply comp_eq_refl | apply E2]).
    refine (crb_move _ _ _ _ _ _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_refl _) E2) (seq_refl _) _ Hts).
    apply comp_eq_eval; [| apply seq_refl].
    exact (ceenv_ccons _ _ _ _ (creflect_ext _ _ _ _ _ _ EN (seq_refl _)) EN).
  Qed.
End NatrecStep.

(** * Examples *)

(** The predecessor's step, the predecessor's variable, has a normal form under the
    step's two binders in the empty context. *)
Example gl_natrec_step_pred rho : cereg rho -> exists n, nf_of [TNat; TNat] TNat (var 1) n.
Proof.
  intros Gr; pose proof (C_nil []) as Hc.
  assert (HC : wf_ty [] [TNat] TNat) by (apply W_nat; constructor; [exact Hc | apply W_nat, Hc]).
  destruct (gl_natrec_step [] [] TNat (var 1) HC (tpred_step _ _ Hc) (gsem_W_nat _ _)
    (gsem_var _ _ _ _ (in_there _ _ TNat _ (in_here [] TNat))) [] var rho dvar (genv_nil _ Gr)) as (n & _ & Hn).
  exists n; exact Hn.
Qed.
