(** The case [cs1_hcom] of C3's NbeS1indRule.v ([s1vrel_hcom]), so
    the rule of the [s1ind] of a variable without its premise
    ([s1var_rule]). At two stuck compositions related by [cs1], with
    the inductive hypotheses moved to the scrutinees along [c1sim]
    (NbeS1indMove.v's [s1coh_vrel_sim]), each side's [s1ind] is glued
    to its own evaluation of [s1ind_comt] by NbeS1indSide.v's
    [s1v_side], and the
    two evaluations are related by NbeS1indCom.v's [s1v_com] and
    NbeS1indComEnd.v's [s1v_com_end] ([s1v_sides]). The premises of
    [s1v_side] for each side, its evaluation related at the line's end
    to its own instances of [s1var], come from [s1v_com_at] by the PER
    laws there, through the first side's evaluation and the other
    side's instances, so that [s1vrel] is never needed with the sides
    swapped. The other side's substitutions are read in the context of
    [s1var] at its own motive (NbeS1indCtx.v's
    [csub_per_s1vctx]).

    Source: Written here, for the rule of [s1ind] at a stuck
    composition (Typing.v's [s1ind_com], after Sterling and Angiuli,
    arXiv 2101.11479v2, Figs. 10 and 11, p. 21), from C3's
    NbeS1indSide.v, NbeS1indCom.v and NbeS1indComEnd.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indSide, CartesianCircle.S1indReadings,
    CartesianCircle.NbeS1indInst, CartesianCircle.NbeS1indMove,
    CartesianCircle.NbeFillS1, CartesianCircle.NbeSemPath,
    CartesianCircle.NbeSemEquiv, CartesianCircle.NbeSubst,
    CartesianCircle.NbeKanValid, CartesianCircle.NbeKanLineEq,
    CartesianInterval.Instances, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianCircle Require Export NbeS1indSide.
From Loquat.CartesianCircle Require Import S1indReadings NbeS1indInst NbeS1indMove NbeFillS1
  NbeSemPath NbeSemEquiv NbeSubst NbeKanValid NbeKanLineEq.

Section Sides.

(** Two stuck compositions, with the inductive hypotheses of the case
    [cs1_hcom], and two substitutions related in the context of
    [s1var] whose scrutinees at the stage [σ] are reached from them by
    [c1sim]. *)
Variables (c c' : comp) (r r' : dim) (a a' : cof).
Hypotheses (Hc : chcom c r r' a) (Hc' : chcom c' r r' a')
  (IHt : forall sigma x, Semantics.sat sigma a ->
     s1vrel (comp_shift (dscons x sigma) (chtube c)) (comp_shift (dscons x sigma) (chtube c')))
  (IHb : forall sigma, s1vrel (comp_shift sigma (chbase c)) (comp_shift sigma (chbase c')))
  (IHl : forall sigma, Semantics.sat sigma a ->
     s1vrel (comp_shift (dscons (dsubst sigma r) sigma) (chtube c)) (comp_shift sigma (chbase c)))
  (IHr : forall sigma, Semantics.sat sigma a' ->
     s1vrel (comp_shift (dscons (dsubst sigma r) sigma) (chtube c')) (comp_shift sigma (chbase c')))
  (IHk : forall d d', s1coh c r r' a d d' -> s1vrel d d') (IHk' : forall d d', s1coh c' r r' a' d d' -> s1vrel d d').

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv)
  (sigma : stage).
Hypotheses (HK : csv phi (TS1 :: Gamma) C C') (KK : ckanv phi (TS1 :: Gamma) C C') (Hs : Instances.sat delta phi)
  (G : cereg rho) (G' : cereg rho') (E : csub_per (s1vctx C Gamma) delta tau rho tau' rho').

(** As in NbeS1indSide.v, for each side, with the line [L] at a
    substitution, a motive and a cofibration. *)
Local Notation Cr := (ty_ren (up_ren (fun k => 3 + k)) C).
Local Notation Cr' := (ty_ren (up_ren (fun k => 3 + k)) C').
Local Notation Gs := (s1vctx C Gamma).
Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation R := (cenv_shift sigma rho).
Local Notation R' := (cenv_shift sigma rho').
Local Notation X := (comp_shift sigma (ceval (tau 0) rho delta)).
Local Notation X' := (comp_shift sigma (ceval (tau' 0) rho' delta)).
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau (var 2)) rho delta)).
Local Notation wb' := (comp_shift sigma (ceval (tm_subst tau' (var 2)) rho' delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst tau (plam (papp (var 1) (dvar 0)))) rho delta)).
Local Notation wl' := (comp_shift sigma (ceval (tm_subst tau' (plam (papp (var 1) (dvar 0)))) rho' delta)).
Local Notation env := (cs1env X wb wl R).
Local Notation env' := (cs1env X' wb' wl' R').
Local Notation A := (ty_subst (scons (tau 0) tau) Cr).
Local Notation A' := (ty_subst (scons (tau' 0) tau') Cr').
Local Notation c0 := (comp_shift sigma (ceval (tm_subst tau (s1var C)) rho delta)).
Local Notation c0' := (comp_shift sigma (ceval (tm_subst tau' (s1var C')) rho' delta)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation V x z tau0 C0 := (tm_subst (s1sub x z tau0) (s1var (ty_dsubst z C0))) (z in scope function_scope).
Local Notation L tau0 C0 a0 := (ty_subst1 (fill TS1 r a0 tube (var 0))
  (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d (ty_subst (up tau0) C0))))).
Local Notation D := (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) Cr)) r r' a) env dvar).
Local Notation D' := (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau') Cr')) r r' a') env' dvar).
Local Notation D0 t := (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) Cr)) r r' a) (cenv_shift t env)
  (dcomp t dvar)) (t in scope function_scope).
Local Notation D0' t := (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau') Cr')) r r' a') (cenv_shift t env')
  (dcomp t dvar)) (t in scope function_scope).
Local Notation ey t := (dscons (dsubst (dcomp t dvar) r') (dcomp t dvar)) (t in scope function_scope).

Hypotheses (P : c1sim c X) (P' : c1sim c' X').

Let GR : cereg R. Proof. apply cereg_shift, G. Qed.
Let GR' : cereg R'. Proof. apply cereg_shift, G'. Qed.
Let RX : creg X. Proof. apply creg_shift, creg_eval, G. Qed.
Let RX' : creg X'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let Rb : creg wb. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rb' : creg wb'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let Rl : creg wl. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rl' : creg wl'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let Rt' : creg (chtube X'). Proof. exact (proj1 (creg_tube_base _ RX')). Qed.
Let Ru' : creg (chbase X'). Proof. exact (proj2 (creg_tube_base _ RX')). Qed.
Let H : chcom X r r' a. Proof. exact (c1sim_chcom _ _ _ _ _ P Hc). Qed.
Let H' : chcom X' r r' a'. Proof. exact (c1sim_chcom _ _ _ _ _ P' Hc'). Qed.
Let PX : cper TS1 R d X X'. Proof. exact (cper_shift _ _ _ _ _ sigma G (proj2 E)). Qed.

Let PS : s1parts X r a (chtube X') (chbase X') a'.
Proof.
  pose proof PX as P0; destruct P0 as (_ & _ & Q).
  apply (s1parts_cs1 X X' r r' a a'); [| exact H | exact H'].
  exact (cs1_sim_r _ _ (Q dvar) _ _ (comp_eq_csim _ _ (comp_eq_shift_id _ RX)) (comp_eq_csim _ _ (comp_eq_shift_id _ RX'))).
Qed.

(** Each side's motive, Kan and valid against itself, and its
    substitutions related to themselves, the other side's read in the
    context of [s1var] at its own motive. *)
Let HK1 : csv phi (TS1 :: Gamma) C C. Proof. exact (csv_wf_l _ _ _ _ HK). Qed.
Let HK2 : csv phi (TS1 :: Gamma) C' C'. Proof. exact (csv_wf_l _ _ _ _ (csv_sym _ _ _ _ HK)). Qed.
Let KK1 : ckanv phi (TS1 :: Gamma) C C. Proof. exact (ckanv_trans _ _ _ _ _ HK KK (ckanv_sym _ _ _ _ HK KK)). Qed.
Let KK2 : ckanv phi (TS1 :: Gamma) C' C'.
Proof. exact (ckanv_trans _ _ _ _ _ (csv_sym _ _ _ _ HK) (ckanv_sym _ _ _ _ HK KK) KK). Qed.
Let Ectx : csctx Gs delta. Proof. exact (s1v_ctx _ _ _ _ (csv_id _ _ _ _ HK) (csv_dshift _ _ _ _ HK) delta Hs). Qed.
Let Es1 : csub_per Gs delta tau rho tau rho. Proof. exact (csub_per_refl_l _ _ _ _ _ _ Ectx G G' E). Qed.
Let Es2 : csub_per (s1vctx C' Gamma) delta tau' rho' tau' rho'.
Proof. exact (csub_per_s1vctx _ _ _ _ _ _ _ _ _ HK Hs G' G' (csub_per_refl_r _ _ _ _ _ _ Ectx G G' E)). Qed.

(** The inductive hypotheses moved to the scrutinees along [c1sim]. *)
Let IK1 : forall e e', s1coh X r r' a e e' -> s1vrel e e'. Proof. exact (s1coh_vrel_sim _ _ _ _ _ P IHk). Qed.
Let IK2 : forall e e', s1coh X' r r' a' e e' -> s1vrel e e'. Proof. exact (s1coh_vrel_sim _ _ _ _ _ P' IHk'). Qed.

Let ITB1 : forall s, Semantics.sat s a ->
  s1vrel (comp_shift (dscons (dsubst s r) s) (chtube X)) (comp_shift s (chbase X)).
Proof.
  intros s Ha; destruct (c1sim_tube_base _ _ P) as (Pt & Pb).
  exact (s1vrel_sim _ _ _ _ (c1sim_shift _ _ _ Pt) (c1sim_shift _ _ _ Pb) (IHl s Ha)).
Qed.

Let ITB2 : forall s, Semantics.sat s a' ->
  s1vrel (comp_shift (dscons (dsubst s r) s) (chtube X')) (comp_shift s (chbase X')).
Proof.
  intros s Ha; destruct (c1sim_tube_base _ _ P') as (Pt & Pb).
  exact (s1vrel_sim _ _ _ _ (c1sim_shift _ _ _ Pt) (c1sim_shift _ _ _ Pb) (IHr s Ha)).
Qed.

(** The instances of [s1var] related as NbeS1indCom.v asks, the other
    side given by the tube, base and cofibration of [X'], by
    NbeS1indInst.v from the inductive hypotheses at the bases, the
    tubes, and the tube of [X] at the source against its base. *)
Let HCr : csv phi (TS1 :: Gs) Cr Cr'. Proof. exact (s1v_csv _ _ _ _ HK). Qed.
Let KCr : ckanv phi (TS1 :: Gs) Cr Cr'. Proof. exact (s1v_ckanv _ _ _ _ KK). Qed.
Let Hb : csem_tm_eq phi Gs (var 2) (var 2) (s1vbase Cr).
Proof. exact (s1v_branch_base phi Gamma C C (csv_id _ _ _ _ HK1) (csv_dshift _ _ _ _ HK1)). Qed.
Let Hp : csem_tm_eq phi Gs (plam tube) (plam tube) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift Cr)) (var 2) (var 2)).
Proof. exact (s1v_branch_loop phi Gamma C HK1). Qed.

Let HB := s1v_inst_base phi Gs delta sigma tau tau' rho rho' Hs G G' E Cr Cr' (var 2) (var 2) tube tube HCr KCr Hb Hp
  X (chtube X') (chbase X') r a a' RX Rt' Ru' PS
  (fun s => s1vrel_sim _ _ _ _ (c1sim_shift s _ _ (proj2 (c1sim_tube_base _ _ P)))
     (c1sim_shift s _ _ (proj2 (c1sim_tube_base _ _ P'))) (IHb s)).
Let HT := s1v_inst_tube phi Gs delta sigma tau tau' rho rho' Hs G G' E Cr Cr' (var 2) (var 2) tube tube HCr KCr Hb Hp
  X (chtube X') (chbase X') r a a' RX Rt' Ru' PS
  (fun s x Ha => s1vrel_sim _ _ _ _ (c1sim_shift _ _ _ (proj1 (c1sim_tube_base _ _ P)))
     (c1sim_shift _ _ _ (proj1 (c1sim_tube_base _ _ P'))) (IHt s x Ha)).
Let HTB := s1v_inst_src phi Gs delta sigma tau tau' rho rho' Hs G G' E Cr Cr' (var 2) (var 2) tube tube HCr KCr Hb Hp
  X (chtube X') (chbase X') r a a' RX Rt' Ru' PS ITB1.

(** The types: each side's line at its end, the motive at each
    scrutinee, and the two lines at their ends, equal. *)
Let Te1 t : cteq (L tau Cr a) (cenv_shift t env) (ey t) A (cenv_shift t R) (dcomp t d).
Proof. exact (s1v_end_teq_at phi Gs delta sigma tau tau' rho rho' Hs G G' E Cr Cr' HCr (tau 0) (tau' 0) wb wl Rb Rl
  r r' a PX H t). Qed.

Let Te2 t : cteq (L tau' Cr' a') (cenv_shift t env') (ey t) A' (cenv_shift t R') (dcomp t d).
Proof.
  exact (s1v_end_teq_at phi (s1vctx C' Gamma) delta sigma tau' tau' rho' rho' Hs G' G' Es2 Cr' Cr' (s1v_csv _ _ _ _ HK2)
    (tau' 0) (tau' 0) wb' wl' Rb' Rl' r r' a' (cper_shift _ _ _ _ _ sigma G' (proj2 Es2)) H' t).
Qed.

Let TA0 : cteq A rho delta A' rho' delta. Proof. exact (s1v_teq phi Gamma C C' HK delta tau tau' rho rho' Hs G G' E). Qed.
Let TAs : cteq A R d A' R' d. Proof. apply cteq_shift; [exact G | exact G' | exact TA0]. Qed.
Let TA1 : cteq A R d A R d. Proof. exact (cteq_trans _ _ _ _ _ _ _ _ _ TAs (cteq_sym _ _ _ _ _ _ TAs)). Qed.

Let TL t : cteq (L tau Cr a) (cenv_shift t env) (ey t) (L tau' Cr' a') (cenv_shift t env') (ey t).
Proof.
  exact (cteq_trans _ _ _ _ _ _ _ _ _ (Te1 t) (cteq_trans _ _ _ _ _ _ _ _ _ (cteq_shift _ _ _ _ _ _ t GR GR' TAs)
    (cteq_sym _ _ _ _ _ _ (Te2 t)))).
Qed.

Let TL1 t : cteq (L tau Cr a) (cenv_shift t env) (ey t) (L tau Cr a) (cenv_shift t env) (ey t).
Proof. exact (cteq_trans _ _ _ _ _ _ _ _ _ (Te1 t) (cteq_sym _ _ _ _ _ _ (Te1 t))). Qed.

(** NbeS1indCom.v's relations at every later stage: the evaluations,
    and the first against the other side's instances. *)
Let Pat := s1v_com_at phi Gs delta sigma tau tau' rho rho' Hs G G' E Cr Cr' HCr KCr X (chtube X') (chbase X')
  wb wb' wl wl' RX Rt' Ru' Rb Rb' Rl Rl' r r' a a' PS HB HT HTB.

(** * The two evaluations *)

(** The two evaluations of [s1ind_comt] are related at the motive at
    the scrutinee, by [s1v_com] and [s1v_com_end]. *)
Lemma s1v_sides_com : cper A R d D D'.
Proof.
  exact (s1v_com_end phi Gs delta sigma tau tau' rho rho' Hs G G' E Cr Cr' HCr (tau 0) (tau' 0) wb wl Rb Rl r r' a PX H
    _ _ (s1v_com phi Gs delta sigma tau tau' rho rho' Hs G G' E Cr Cr' HCr KCr X (chtube X') (chbase X')
      wb wb' wl wl' RX Rt' Ru' Rb Rb' Rl Rl' r r' a a' PS HB HT HTB)).
Qed.

(** * Each side glued to its evaluation *)

(** The first side, by [s1v_side]: its evaluation is related at the
    line's end to its own instances through the other side's, which
    [s1v_com_at] relates to the evaluation and NbeS1indCom.v's
    [s1v_com_tube] and [s1v_com_base_at] to its own instances. *)
Lemma s1v_sides_one : cper A R d c0 D.
Proof.
  pose proof s1v_sides_com as Dx.
  apply (s1v_side phi Gamma C delta sigma tau rho Hs G HK1 KK1 Es1 r r' a H IK1 ITB1).
  - exact (cper_trans _ _ _ _ _ _ _ _ _ TA1 Dx (cper_sym _ _ _ _ _ _ _ _ TA1 Dx)).
  - intros t Ha; apply (cper_trans _ _ _ _ _ _ _ _ _ (TL1 t) (proj1 (proj2 (Pat t)) Ha)).
    exact (cper_sym _ _ _ _ _ _ _ _ (TL1 t) (s1v_com_tube phi Gs delta sigma tau tau' rho rho' Hs G G' E Cr Cr' HCr
      X (chtube X') (chbase X') wb wb' wl wl' RX Rt' Ru' Rb Rb' Rl Rl' r a a' PS HT t _ Ha)).
  - intros t Q; apply (cper_trans _ _ _ _ _ _ _ _ _ (TL1 t) (proj2 (proj2 (Pat t)) Q)).
    pose proof (s1v_com_base_at phi Gs delta sigma tau tau' rho rho' Hs G G' E Cr Cr' HCr X (chtube X') (chbase X')
      wb wb' wl wl' RX Rt' Ru' Rb Rb' Rl Rl' r a a' PS HB t) as B.
    rewrite Q in B; exact (cper_sym _ _ _ _ _ _ _ _ (TL1 t) B).
Qed.

(** The other side, by [s1v_side] in the context of [s1var] at its own
    motive: its evaluation is related at the line's end to its own
    instances through the first side's evaluation, which [s1v_com_at]
    relates to both, so that no [s1vrel] with the sides swapped is
    needed. *)
Lemma s1v_sides_other : cper A' R' d c0' D'.
Proof.
  pose proof s1v_sides_com as Dx.
  apply (s1v_side phi Gamma C' delta sigma tau' rho' Hs G' HK2 KK2 Es2 r r' a' H' IK2 ITB2).
  - exact (proj1 (cper_teq _ _ _ _ _ _ _ _ TAs)
      (cper_trans _ _ _ _ _ _ _ _ _ TA1 (cper_sym _ _ _ _ _ _ _ _ TA1 Dx) Dx)).
  - intros t Ha'; apply (proj1 (cper_teq _ _ _ _ _ _ _ _ (TL t))).
    apply (cper_trans _ _ _ _ _ _ _ _ _ (TL1 t) (cper_sym _ _ _ _ _ _ _ _ (TL1 t) (proj1 (Pat t)))).
    exact (proj1 (proj2 (Pat t)) (proj2 (proj1 PS _) Ha')).
  - intros t Q; apply (proj1 (cper_teq _ _ _ _ _ _ _ _ (TL t))).
    apply (cper_trans _ _ _ _ _ _ _ _ _ (TL1 t) (cper_sym _ _ _ _ _ _ _ _ (TL1 t) (proj1 (Pat t)))).
    exact (proj2 (proj2 (Pat t)) Q).
Qed.

(** The two [s1ind]s are related, each to its evaluation and those to
    each other. *)
Theorem s1v_sides : cper A R d c0 c0'.
Proof.
  apply (cper_trans _ _ _ _ _ _ _ _ _ TA1 s1v_sides_one), (cper_trans _ _ _ _ _ _ _ _ _ TA1 s1v_sides_com).
  exact (cper_sym _ _ _ _ _ _ _ _ TA1 (proj2 (cper_teq _ _ _ _ _ _ _ _ TAs) s1v_sides_other)).
Qed.

End Sides.

(** * The rule *)

(** The case [cs1_hcom] of NbeS1indRule.v's induction. *)
Theorem s1vrel_hcom_holds : s1vrel_hcom.
Proof.
  intros c c' r r' a a' _ Hc Hc' IHt IHb IHl IHr IHk IHk' phi Gamma C C' delta tau tau' rho rho' sigma
    HK KK Hs G G' E P P'; cbv zeta; right.
  exact (s1v_sides c c' r r' a a' Hc Hc' IHt IHb IHl IHr IHk IHk' phi Gamma C C' delta tau tau' rho rho' sigma
    HK KK Hs G G' E P P').
Qed.

(** NbeS1indRule.v's [s1v_rule] without its premise: the [s1ind]s of a
    variable under two related substitutions are related. *)
Theorem s1var_rule phi Gamma C C' : csv phi (TS1 :: Gamma) C C' -> ckanv phi (TS1 :: Gamma) C C' ->
  forall delta tau tau' rho rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
  csub_per (s1vctx C Gamma) delta tau rho tau' rho' ->
  cper (ty_subst (scons (tau 0) tau) (ty_ren (up_ren (fun k => 3 + k)) C)) rho delta
    (ceval (tm_subst tau (s1var C)) rho delta) (ceval (tm_subst tau' (s1var C')) rho' delta).
Proof.
  intros HK KK delta tau tau' rho rho' Hs G G' E.
  exact (s1v_rule phi Gamma C C' HK KK delta tau tau' rho rho' Hs G G' E s1vrel_hcom_holds).
Qed.
