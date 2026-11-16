(** The motive of the induction that glues C5's [natrec] (GluingNatrecIh.v's
    [natrec_ih]) at a scrutinee reading a successor at the identity stage,
    from the motive at its predecessor at every later stage
    ([natrec_ih_succ]). The substitution extended by the predecessor and the
    recursive call is glued (GluingNatrecRec.v's [genv_natrec_rec]), and so
    the step is glued there. In the model, the step's type there is the
    motive at the scrutinee, and the step there is related to the evaluated
    [natrec] ([natrec_succ_model]): by NbE's semantic judgments of the
    [natrec] of the variable under the successor of the predecessor, of the
    computation rule at a successor, and of the step under the recursive
    call, chained at one closure. [gl_model] moves the glued step there, and
    [gl_conv] along the computation rule at the successor of the
    predecessor, which the scrutinee equals. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingNatrecZero.v
    ([gnatrec_zero], [gnatrec_sel]) and NbeSemNatrecComp.v
    ([csem_natrec_succ]), whose headers give the sources. C4 has no natural
    numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import GluingNatrecRec GluingNatrecIh GluingNatPred GluingComNat
  GluingBaseRules NbeNeNatrec NbeSemNatrecStage GluingWeaken NbeSemNat NbeSemNatrecNe NbeSemNatrecComp
  GluingReflectPath Presupposition.
Import ListNotations.

Section Succ.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (z s : tm).
Hypotheses (HC : wf_ty phi (TNat :: Gamma) C) (Tz : has_ty phi Gamma z (ty_subst1 tzero C))
  (Ts : has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C))
  (IC : gsem_ty phi (TNat :: Gamma) C) (Iz : gsem_tm phi Gamma z (ty_subst1 tzero C))
  (Is : gsem_tm phi (C :: TNat :: Gamma) s (natrec_step_ty C)).

Local Notation C1 := (ty_ren (up_ren S) C).
Local Notation z1 := (tm_ren S z).
Local Notation s1 := (tm_ren (up_ren (up_ren S)) s).
Local Notation N := (natrec C1 z1 s1 (var 0)).

Section Model.

Variables (Delta : list ty) (u : tm) (X : comp) (t : tm) (tau : nat -> tm) (rho : cenv) (delta : stage).
Hypotheses (Hg : genv phi (TNat :: Gamma) Delta (scons u tau) (ccons X rho) delta) (Ht : cnf X dvar (tsucc t)).

Local Notation Ep := (ccons (cpred X) rho).
Local Notation Es := (ccons (ceval N Ep delta) Ep).

(** In the model: the step's type at the substitution extended by the
    predecessor and the recursive call is the motive at the scrutinee,
    and the step there is related to the evaluated [natrec]. *)
Lemma natrec_succ_model : exists k, cteq k (natrec_step_ty C) Es delta C (ccons X rho) delta /\
  cper C (ccons X rho) delta (ceval s Es delta) (ceval N (ccons X rho) delta).
Proof.
  pose proof (genv_pred _ _ _ _ _ _ _ _ _ Hg Ht) as Hp.
  pose proof Hg as (Hd & HG1 & _ & Gx & _).
  pose proof Hp as (_ & _ & _ & Gp & Epp & _).
  pose proof (genv_tail _ _ _ _ _ _ _ Hg) as (_ & _ & _ & Gr & Er & _).
  change (cereg rho) in Gr; change (csub_per Gamma delta var rho var rho) in Er.
  pose proof (natrec_var0_ty _ _ _ _ _ HC Tz Ts IC Iz Is) as TN.
  pose proof (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ TN)) as HN.
  pose proof (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Ts)) as HS.
  destruct (proj2 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ HC))) as (lC & HCl).
  destruct (proj2 (proj1 HS)) as (lS & HSl).
  pose proof (cper_reg _ _ _ _ _ (genv_tm_cper _ _ _ _ _ _ _ _ TN Hp)) as (RN & _).
  pose proof (proj1 (cper_nat_iff _ _ _ _ Gx) (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg)) as (RX & _ & NX & _).
  cbn in RX, NX; pose proof (creg_cpred _ RX) as Rp.
  assert (GE : cereg Es) by (apply cereg_ccons; assumption).
  (* The successor of the predecessor is related to the scrutinee. *)
  assert (Hs0 : cper TNat Ep delta (ceval (tsucc (var 0)) Ep delta) X).
  { pose proof (proj2 (cper_nat_iff _ delta _ _ Gp) (nat_rel_succ_pred X dvar t RX NX Ht)) as Hsp.
    refine (cper_r_ccof _ _ _ _ _ _ Gp RX (ccof_comp_eq _ _ (comp_eq_shift_dvar _ RX)) _).
    refine (cper_l_ccof _ _ _ _ _ _ Gp (creg_eval _ _ _ Gp) _ (cper_sym _ _ _ _ _ Gp Hsp)).
    apply (ccof_trans _ (csucc (ceval (var 0) Ep delta))); [| exact (ccof_sym _ _ (ccof_eval_succ _ _ _ Gp))].
    apply ccof_succ, (ccof_trans _ (cpred X)); [| exact (ccof_sym _ _ (ccof_var 0 _ delta Gp))].
    exact (ccof_pred _ _ (ccof_comp_eq _ _ (comp_eq_shift_dvar _ RX))). }
  (* The [natrec] at the scrutinee, as the [natrec] at the successor of the predecessor. *)
  assert (E1 : csub_per (TNat :: Gamma) delta (scons (tsucc (var 0)) (fun k => var (S k))) Ep var (ccons X rho)).
  { split; [exact (csub_per_wk _ _ _ _ _ _ _ _ Gr Gr Rp RX Er) |].
    exact (cper_r_ccof _ _ _ _ _ _ Gp (creg_eval _ _ _ Gx) (ccof_sym _ _ (ccof_var 0 _ delta Gx)) Hs0). }
  pose proof (proj2 HN _ _ _ _ _ Hd Gp Gx E1) as A1; rewrite tm_subst_id in A1.
  pose proof (HCl _ _ _ _ _ Hd Gp Gx E1) as T1; rewrite ty_subst_id in T1.
  (* The step at the recursive call, as the step under the substitution. *)
  assert (E3 : csub_per (C :: TNat :: Gamma) delta (scons N (scons (var 0) (fun k => var (S k)))) Ep var Es).
  { pose proof (csem_ctx_csctx _ _ _ (csem_ctx_of _ _ HG1) Hd) as Cs.
    split; [exact (csub_per_sym _ _ Cs _ _ _ _ GE Gp (csub_per_wk_l _ _ _ _ _ _ _ Gp Gp RN Epp)) |].
    cbn -[ceval].
    pose proof (proj2 HN _ _ _ _ _ Hd Gp Gp Epp) as AN; rewrite tm_subst_id, ty_subst_id in AN.
    refine (cper_r_ccof _ _ _ _ _ _ Gp (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_var 0 _ delta GE)) _).
    rewrite (ty_subst_ext C _ var) by (intros [| n]; reflexivity); rewrite ty_subst_id; exact AN. }
  pose proof (proj2 HS _ _ _ _ _ Hd Gp GE E3) as A3; rewrite tm_subst_id in A3.
  pose proof (HSl _ _ _ _ _ Hd Gp GE E3) as T3; rewrite ty_subst_id in T3.
  (* The computation rule at the successor of the variable. *)
  destruct (natrec_ih_parts _ _ _ _ _ HC Tz Ts IC Iz Is) as (HC1 & Tz1 & Ts1 & Tv & _).
  pose proof (T_natrec _ _ _ _ _ _ HC1 Tz1 Ts1 (T_succ _ _ _ Tv)) as TL.
  pose proof (csem_tm_eq_of _ _ _ _ _ (E_natrec_succ _ _ _ _ _ _ TL)) as HE.
  pose proof (proj2 HE _ _ _ _ _ Hd Gp Gp Epp) as A2; rewrite !tm_subst_id, ty_subst_id in A2.
  assert (Qa : tm_subst (scons (tsucc (var 0)) (fun k => var (S k))) N = natrec C1 z1 s1 (tsucc (var 0))).
  { cbn [tm_subst]; f_equal.
    - rewrite ty_subst_ren, <- (ty_subst_id (ty_ren _ C)), ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity.
    - rewrite tm_subst_ren, <- (tm_subst_id (tm_ren _ z)), tm_subst_ren; apply tm_subst_ext; intros [| n]; reflexivity.
    - rewrite tm_subst_ren, <- (tm_subst_id (tm_ren _ s)), tm_subst_ren; apply tm_subst_ext; intros [| [| n]]; reflexivity. }
  assert (Qb : tm_subst (scons N (scons (var 0) (fun k => var (S k)))) s = tm_subst (scons N (scons (var 0) var)) s1)
    by (rewrite tm_subst_ren; apply tm_subst_ext; intros [| [| n]]; reflexivity).
  assert (Qc : ty_subst1 (tsucc (var 0)) C1 = ty_subst (scons (tsucc (var 0)) (fun k => var (S k))) C)
    by (unfold ty_subst1; rewrite ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity).
  assert (Qd : ty_subst (scons N (scons (var 0) (fun k => var (S k)))) (natrec_step_ty C) =
    ty_subst (scons (tsucc (var 0)) (fun k => var (S k))) C)
    by (unfold natrec_step_ty; rewrite ty_subst_comp; apply ty_subst_ext; intros [| n]; reflexivity).
  rewrite Qa in A1; rewrite Qb, Qd in A3; rewrite Qd in T3; rewrite Qc in A2.
  exists (Nat.max lC lS); split.
  - exact (cteq_trans _ _ _ _ _ _ _ _ _ _ GE Gp Gx
      (cteq_cumu lS (Nat.max lC lS) _ _ _ _ _ _ ltac:(lia) (cteq_sym _ _ _ _ _ _ _ Gp GE T3))
      (cteq_cumu lC (Nat.max lC lS) _ _ _ _ _ _ ltac:(lia) T1)).
  - refine (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gp Gx T1) _).
    exact (cper_trans _ _ _ _ _ _ Gp (cper_sym _ _ _ _ _ Gp A3)
      (cper_trans _ _ _ _ _ _ Gp (cper_sym _ _ _ _ _ Gp A2) A1)).
Qed.

End Model.

Theorem natrec_ih_succ Delta u X t : cnf X dvar (tsucc t) -> nf_of Delta TNat u (tsucc t) ->
  (forall sigma, natrec_ih phi Gamma C z s (dctx sigma Delta)
     (tm_ren (fun k => k) (tm_dsubst sigma (tpred u))) (cren (fun k => k) (comp_shift sigma (cpred X)))) ->
  natrec_ih phi Gamma C z s Delta u X.
Proof.
  intros Ht Nu IH tau rho delta Hg L P E D.
  pose proof (genv_natrec_rec _ _ _ _ _ HC Tz Ts IC Iz Is _ _ _ _ _ _ _ Hg Ht IH) as HgS.
  pose proof HgS as (_ & _ & HD & GE & _).
  pose proof Hg as (_ & _ & _ & Gx & _).
  (* The step, glued at the substitution extended by the recursive call, moved
     to the motive at the scrutinee and to the evaluated [natrec]. *)
  destruct (natrec_succ_model Delta u X t tau rho delta Hg Ht) as (k & TS & PS).
  destruct (Is _ _ _ _ HgS) as (l1 & T1 & Gs).
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GE Gx TS PS Gs) as G1.
  destruct IC as (lC & ICl).
  pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gx (ICl _ _ _ _ Hg) G1) as G2.
  (* Syntactically, along the computation rule at the successor of the predecessor. *)
  set (w := tpred u) in *.
  set (C0 := ty_subst (up tau) (ty_dsubst delta C)) in *.
  set (z' := tm_subst tau (tm_dsubst delta z)) in *.
  set (s' := tm_subst (up (up tau)) (tm_dsubst delta s)) in *.
  assert (Hrec : forall v, tm_subst (scons v tau) (tm_dsubst delta N) = natrec C0 z' s' v).
  { intros v; destruct (natrec_ih_inst C z s v tau delta) as (E1 & E2 & E3).
    cbn [tm_dsubst tm_subst]; rewrite E1, E2, E3; reflexivity. }
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ (natrec_var0_ty _ _ _ _ _ HC Tz Ts (ex_intro _ lC ICl) Iz Is)) as TNu.
  rewrite Hrec in TNu, G2.
  destruct (natrec_inv _ _ _ _ _ _ _ TNu) as (WC0 & Tz' & Ts' & Tu).
  assert (Qs : tm_subst (scons (natrec C0 z' s' w) (scons w var)) s' =
    tm_subst (scons (natrec C0 z' s' w) (scons w tau)) (tm_dsubst delta s)).
  { unfold s'; rewrite tm_subst_comp; apply tm_subst_ext; intros [| [| n]]; [reflexivity | reflexivity |].
    cbn; rewrite !tm_subst_ren; apply tm_subst_id. }
  destruct (nf_of_succ_inv _ _ _ Nu) as (v & Ev & _).
  pose proof (tm_eq_succ_pred _ _ _ _ Ev) as Eu.
  pose proof (E_natrec_succ _ _ _ _ _ _ (T_natrec _ _ _ _ _ _ WC0 Tz' Ts' (T_succ _ _ _ (tpred_typed _ _ _ Tu))))
    as Ered.
  fold w in Ered, Eu; rewrite Qs in Ered.
  pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD WC0 Tu Eu) as Ty.
  pose proof (E_natrec _ _ _ _ _ _ _ _ _ _ WC0 (TE_refl _ _ _ WC0) (Typing.E_refl _ _ _ _ Tz')
    (Typing.E_refl _ _ _ _ Ts') Eu) as Ec.
  pose proof (E_trans _ _ _ _ _ _ Ec (E_conv _ _ _ _ _ _ Ered (TE_sym _ _ _ _ Ty))) as Er.
  unfold C0 in Er |- *; rewrite ty_subst1_up in Er |- *.
  exact (gl_self _ _ _ _ _ _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx) D
    (gl_conv _ _ _ _ _ _ _ _ _ _ Gx G2 (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ TNu)) (E_sym _ _ _ _ _ Er))).
Qed.

End Succ.

(** * Examples *)

(** The motive of the predecessor's induction, at a scrutinee reading a
    successor, from its motive at the predecessor. *)
Example natrec_ih_pred_succ Delta u X t : cnf X dvar (tsucc t) -> nf_of Delta TNat u (tsucc t) ->
  (forall sigma, natrec_ih [] [] TNat tzero (var 1) (dctx sigma Delta)
     (tm_ren (fun k => k) (tm_dsubst sigma (tpred u))) (cren (fun k => k) (comp_shift sigma (cpred X)))) ->
  natrec_ih [] [] TNat tzero (var 1) Delta u X.
Proof.
  pose proof (C_nil []) as Hc.
  assert (HC : wf_ty [] [TNat] TNat) by (apply W_nat; constructor; [exact Hc | apply W_nat, Hc]).
  exact (natrec_ih_succ [] [] TNat tzero (var 1) HC (T_zero _ _ Hc) (tpred_step _ _ Hc) (gsem_W_nat _ _)
    (gsem_T_zero _ _) (gsem_var _ _ _ _ (in_there _ _ TNat _ (in_here [] TNat))) Delta u X t).
Qed.
