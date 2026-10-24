(** One side of the case [cs1_hcom] of C3's NbeS1indRule.v: the
    [s1ind] of a variable (NbeS1indVar.v's [s1var]) whose scrutinee
    reads a stuck composition [X], glued by NbeS1indGlue.v's
    [cper_s1ind_hcom] to its own evaluation [D] of [s1ind_comt]
    (S1indReadings.v), given [D] related to itself and, at the line's
    end, to the side's own instances of [s1var] at the base and along
    the tube at the target ([s1v_side]). Along a trivial direction and
    where the cofibration holds, the [s1ind] is related to those
    instances by NbeS1indSelfOn.v and NbeS1indSelfTube.v, and to [D]
    through them by NbeS1indComEnd.v's [s1v_com_on] ([s1v_side_on]); at
    the stuck stages, the evaluation it reads there is related to [D]
    shifted there by NbeS1indStuck.v's [s1v_com_stuck], with its
    premises from NbeS1indStuckInst.v and NbeS1indStuckSrc.v
    ([s1v_side_stuck]). The branches of [s1var] are the variable [2]
    and the path eta of the variable [1] ([s1v_branch_loop]), and
    [s1vrel] is taken at the pairs of [s1coh] of [X] and at its tube
    at the source against its base.

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), from C3's
    NbeS1indGlue.v, NbeS1indComEnd.v, NbeS1indStuck.v and the files
    giving their premises.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indGlue, CartesianCircle.NbeS1indStuck,
    CartesianCircle.NbeS1indStuckSrc, CartesianCircle.NbeS1indSelfTube,
    CartesianCircle.S1indReadings, CartesianCircle.NbeS1indStuckInst,
    CartesianCircle.NbeS1indMove, CartesianCircle.NbeFillS1,
    CartesianCircle.NbeS1Agree, CartesianCircle.NbeKanS1Read,
    CartesianCircle.NbeSemPathLam, CartesianCircle.NbeSemVar,
    CartesianCircle.NbeSemEquiv,
    CartesianCircle.SubstLaws, CartesianCircle.SyntaxLaws,
    CartesianInterval.Instances, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianCircle Require Export NbeS1indGlue NbeS1indStuck NbeS1indStuckSrc NbeS1indSelfTube.
From Loquat.CartesianCircle Require Import S1indReadings NbeS1indStuckInst NbeS1indMove NbeFillS1 NbeS1Agree
  NbeKanS1Read NbeSemPathLam NbeSemVar NbeSemEquiv SubstLaws SyntaxLaws.

(** The branch of [s1var] at [loop], the path eta of the variable [1],
    at the type NbeS1indInst.v's [Hp] asks. *)
Lemma s1v_branch_loop phi Gamma C : csv phi (TS1 :: Gamma) C C ->
  csem_tm_eq phi (s1vctx C Gamma) (plam (papp (var 1) (dvar 0))) (plam (papp (var 1) (dvar 0)))
    (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift (ty_ren (up_ren (fun k => 3 + k)) C))) (var 2) (var 2)).
Proof.
  intros HK.
  pose proof (s1v_ctx _ _ _ _ (csv_id _ _ _ _ HK) (csv_dshift _ _ _ _ HK)) as HG.
  pose proof (csem_path_eta _ _ _ _ _ _ (csem_var _ _ 1 (ty_ren S (ty_ren S (TPath (s1vline C) (var 0) (var 0))))
    HG (in_there _ _ _ _ (in_here _ _)))) as Eta.
  cbn [tm_dshift tm_dsubst dsubst] in Eta.
  replace (ty_subst1 (tloop (dvar 0)) (ty_dshift (ty_ren (up_ren (fun k => 3 + k)) C)))
    with (ty_ren S (ty_ren S (s1vline C))) by (unfold s1vline; rewrite !ty_ren_subst1, !ty_ren_comp; cbn [tm_ren];
      f_equal; unfold ty_dshift; rewrite !ty_dsubst_ren, ty_ren_comp; apply ty_ren_ext; intros [| n]; reflexivity).
  exact (csem_tm_trans _ _ _ _ _ _ (csem_tm_sym _ _ _ _ _ Eta) Eta).
Qed.

(** A computation equal to a regular one is reached from it by
    [c1sim]. *)
Lemma c1sim_comp_eq c e : creg e -> comp_eq c e -> c1sim c e.
Proof. intros Re Q; exact (c1sim_step _ _ e (proj1 Re) (c1cof_comp_eq _ _ Q) (csim_refl _)). Qed.

Section Side.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (delta sigma : stage) (tau : nat -> tm) (rho : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (HK : csv phi (TS1 :: Gamma) C C)
  (KK : ckanv phi (TS1 :: Gamma) C C) (E : csub_per (s1vctx C Gamma) delta tau rho tau rho).

(** As in NbeS1indSelfOn.v: the motive in the context of [s1var], the
    scrutinee's stage, the line's dimensions, the scrutinee and the
    branches at the stage [σ], the environment of [s1ind_comt], the
    motive at the scrutinee, the [s1ind], and the instances of
    [s1var]. *)
Local Notation Cr := (ty_ren (up_ren (fun k => 3 + k)) C).
Local Notation Gs := (s1vctx C Gamma).
Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation R := (cenv_shift sigma rho).
Local Notation X := (comp_shift sigma (ceval (tau 0) rho delta)).
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau (var 2)) rho delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst tau (plam (papp (var 1) (dvar 0)))) rho delta)).
Local Notation env := (cs1env X wb wl R).
Local Notation A := (ty_subst (scons (tau 0) tau) Cr).
Local Notation c0 := (comp_shift sigma (ceval (tm_subst tau (s1var C)) rho delta)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation V x z := (tm_subst (s1sub x z tau) (s1var (ty_dsubst z Cr))) (z in scope function_scope).

(** The scrutinee reads a stuck composition, with [s1vrel] at the
    pairs of [s1coh] and at the tube at the source against the
    base. *)
Variables (r r' : dim) (a : cof).
Hypotheses (H : chcom X r r' a)
  (IK : forall e e', s1coh X r r' a e e' -> s1vrel e e')
  (ITB : forall s, Semantics.sat s a ->
     s1vrel (comp_shift (dscons (dsubst s r) s) (chtube X)) (comp_shift s (chbase X))).

(** The line, the evaluation [D] of [s1ind_comt], that under the
    environment shifted to [t], and the point of the line at the
    tube's target. *)
Local Notation F := (fill TS1 r a tube (var 0)).
Local Notation L := (ty_subst1 F (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d (ty_subst (up tau) Cr))))).
Local Notation D := (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) Cr)) r r' a) env dvar).
Local Notation D0 t := (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) Cr)) r r' a) (cenv_shift t env)
  (dcomp t dvar)) (t in scope function_scope).
Local Notation ey t := (dscons (dsubst (dcomp t dvar) r') (dcomp t dvar)) (t in scope function_scope).

Let GR : cereg R. Proof. apply cereg_shift, G. Qed.
Let RX : creg X. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rt : creg (chtube X). Proof. exact (proj1 (creg_tube_base _ RX)). Qed.
Let Ru : creg (chbase X). Proof. exact (proj2 (creg_tube_base _ RX)). Qed.
Let Rb : creg wb. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rl : creg wl. Proof. apply creg_shift, creg_eval, G. Qed.
Let E1 : cereg env. Proof. apply cereg_cs1env; first [exact RX | exact Rb | exact Rl | exact GR]. Qed.
Let PX : cper TS1 R d X X. Proof. exact (cper_shift _ _ _ _ _ sigma G (proj2 E)). Qed.
Let HCr : csv phi (TS1 :: Gs) Cr Cr. Proof. exact (s1v_csv _ _ _ _ HK). Qed.
Let KCr : ckanv phi (TS1 :: Gs) Cr Cr. Proof. exact (s1v_ckanv _ _ _ _ KK). Qed.
Let Hb : csem_tm_eq phi Gs (var 2) (var 2) (s1vbase Cr).
Proof. exact (s1v_branch_base phi Gamma C C (csv_id _ _ _ _ HK) (csv_dshift _ _ _ _ HK)). Qed.
Let Hp : csem_tm_eq phi Gs (plam tube) (plam tube) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift Cr)) (var 2) (var 2)).
Proof. exact (s1v_branch_loop phi Gamma C HK). Qed.

Let S0 : cs1 X X.
Proof.
  pose proof PX as P0; destruct P0 as (_ & _ & P).
  exact (cs1_sim_r _ _ (P dvar) _ _ (comp_eq_csim _ _ (comp_eq_shift_id _ RX))
    (comp_eq_csim _ _ (comp_eq_shift_id _ RX))).
Qed.

Let TA : cteq A R d A R d.
Proof. apply cteq_shift; [exact G | exact G |]; exact (s1v_teq phi Gamma C C HK delta tau tau rho rho Hs G G E). Qed.

(** * Along a trivial direction and where the cofibration holds *)

(** The [s1ind] at the later stage [t] is related to [D] shifted
    there, given [D] related at the line's end to the side's own
    instances: by [s1v_com_on], the [s1ind] related to those instances
    by [s1self_on_tube] and [s1self_on_base], from the pairs of
    [s1coh_diag] and [s1coh_tube] and NbeS1indInst.v's [s1v_inst_src]
    at [X]'s own tube and base. *)
Lemma s1v_side_on t :
  (Semantics.sat (dcomp t dvar) a ->
     cper L (cenv_shift t env) (ey t) (D0 t) (ceval (V tube zeta) (cenv_shift t env) (ey t))) ->
  (dsubst (dcomp t dvar) r = dsubst (dcomp t dvar) r' ->
     cper L (cenv_shift t env) (ey t) (D0 t) (ceval (V (var 0) d) (cenv_shift t env) (dcomp t dvar))) ->
  dsubst t r = dsubst t r' \/ Semantics.sat t a ->
  cper A (cenv_shift t R) (dcomp t d) (comp_shift t c0) (comp_shift t D).
Proof.
  intros P1 P2 Ht.
  destruct (cs1_hcom_inv2 _ _ _ _ _ _ S0 H H) as (_ & _ & _ & Htb & _ & K & _).
  assert (SD : forall s, dsubst s r = dsubst s r' -> cs1 (comp_shift s X) (comp_shift s (chbase X)))
    by (intros s Q; exact (K _ _ (s1coh_diag X r r' a s Q))).
  assert (ID : forall s, dsubst s r = dsubst s r' -> s1vrel (comp_shift s X) (comp_shift s (chbase X)))
    by (intros s Q; exact (IK _ _ (s1coh_diag X r r' a s Q))).
  assert (ST : forall s, dsubst s r <> dsubst s r' -> Semantics.sat s a ->
    cs1 (comp_shift s X) (comp_shift (dscons (dsubst s r') s) (chtube X)))
    by (intros s Q Ha; exact (K _ _ (s1coh_tube X r r' a s Q Ha))).
  assert (IT : forall s, dsubst s r <> dsubst s r' -> Semantics.sat s a ->
    s1vrel (comp_shift s X) (comp_shift (dscons (dsubst s r') s) (chtube X)))
    by (intros s Q Ha; exact (IK _ _ (s1coh_tube X r r' a s Q Ha))).
  pose proof (s1v_inst_src phi Gs delta sigma tau tau rho rho Hs G G E Cr Cr (var 2) (var 2) tube tube HCr KCr Hb Hp
    X (chtube X) (chbase X) r a a RX Rt Ru (s1parts_cs1 X X r r' a a S0 H H) ITB) as HTB.
  apply (cper_r_eq _ _ _ _ (D0 t));
    [apply cereg_shift, GR | apply creg_shift, creg_eval, E1 | apply comp_eq_sym, comp_eq_eval_shift, E1 |].
  apply (s1v_com_on phi Gs delta sigma tau tau rho rho Hs G G E Cr Cr HCr (tau 0) (tau 0) wb wb wl wl Rb Rl
    r r' a PX H t _ (D0 t) P1 P2); [| | exact Ht].
  - intros Ha; exact (s1self_on_tube phi Gamma C delta sigma tau rho Hs G HK KK E r r' a SD ID ST IT Htb HTB t Ha).
  - intros Q; exact (s1self_on_base phi Gamma C delta sigma tau rho Hs G HK KK E r r' SD ID t Q).
Qed.

(** * At the stuck stages *)

(** At a later stage [s] off a trivial direction and the cofibration,
    where the scrutinee reads a stuck composition with the cofibration
    [a1], the evaluation of [s1ind_comt] that the [s1ind] reads is
    related to [D] shifted there: by [s1v_com_stuck], with [s1vrel] at
    the pairs of [s1coh_hbase] and [s1coh_htube] moved to the
    composition read there along [c1sim]. *)
Lemma s1v_side_stuck s a1 : dsubst s r <> dsubst s r' -> ~ Semantics.sat s a ->
  chcom (comp_shift (dcomp s sigma) (ceval (tau 0) rho delta)) (dsubst s r) (dsubst s r') a1 ->
  (forall s', Semantics.sat s' a1 <-> Semantics.sat s' (csubst s a)) ->
  cper A (cenv_shift s R) (dcomp s d)
    (ceval (s1ind_comt (ty_dsubst (dcomp (dcomp s sigma) delta) (ty_subst (up tau) Cr)) (dsubst s r) (dsubst s r') a1)
       (cs1env (comp_shift (dcomp s sigma) (ceval (tau 0) rho delta))
          (comp_shift (dcomp s sigma) (ceval (tm_subst tau (var 2)) rho delta))
          (comp_shift (dcomp s sigma) (ceval (tm_subst tau (plam tube)) rho delta)) (cenv_shift (dcomp s sigma) rho))
       dvar)
    (comp_shift s D).
Proof.
  intros Q Ha H1 Ha1.
  assert (Ex : c1sim (comp_shift s X) (comp_shift (dcomp s sigma) (ceval (tau 0) rho delta)))
    by (apply c1sim_comp_eq; [apply creg_shift, creg_eval, G | apply comp_eq_shift_comp, creg_eval, G]).
  assert (IB : forall s', s1vrel (comp_shift s' (chbase (comp_shift (dcomp s sigma) (ceval (tau 0) rho delta))))
    (comp_shift s' (comp_shift s (chbase X)))).
  { intros s'; refine (s1vrel_sim _ _ _ _ _ _ (IK _ _ (s1coh_hbase X r r' a s s' Q Ha))).
    - exact (c1sim_shift s' _ _ (proj2 (c1sim_tube_base _ _ Ex))).
    - apply c1sim_comp_eq; [apply creg_shift, creg_shift, Ru | apply comp_eq_sym, comp_eq_shift_comp, Ru]. }
  assert (IT : forall s' x, Semantics.sat s' a1 ->
    s1vrel (comp_shift (dscons x s') (chtube (comp_shift (dcomp s sigma) (ceval (tau 0) rho delta))))
      (comp_shift (dscons x s') (comp_shift (dup s) (chtube X)))).
  { intros s' x Hs'; refine (s1vrel_sim _ _ _ _ _ _ (IK _ _ (s1coh_htube X r r' a s s' x Q Ha (proj1 (Ha1 s') Hs')))).
    - exact (c1sim_shift _ _ _ (proj1 (c1sim_tube_base _ _ Ex))).
    - apply c1sim_comp_eq; [apply creg_shift, creg_shift, Rt |].
      apply (comp_eq_trans _ (comp_shift (dcomp (dscons x s') (dup s)) (chtube X)));
        [apply comp_eq_shift_seq; [exact Rt |] | apply comp_eq_sym, comp_eq_shift_comp, Rt].
      intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn; destruct (s n); reflexivity. }
  exact (s1v_com_stuck phi Gs delta sigma tau rho Hs G E Cr HCr KCr (tau 0) wb wl Rb Rl r r' a PX H s a1 _ _
    (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G)) Q Ha H1 Ha1
    (s1v_stuck_base phi Gs delta sigma tau rho Hs G E Cr (var 2) tube (tau 0) HCr KCr Hb Hp r r' a PX H
      s a1 Q Ha H1 Ha1 IB)
    (s1v_stuck_tube phi Gs delta sigma tau rho Hs G E Cr (var 2) tube (tau 0) HCr KCr Hb Hp r r' a PX H
      s a1 Q Ha H1 Ha1 IT)
    (s1v_stuck_src phi Gs delta sigma tau rho Hs G E Cr (var 2) tube (tau 0) HCr KCr Hb Hp r r' a PX H
      s a1 Q Ha H1 Ha1 IB IT ITB)).
Qed.

(** * The side glued to its evaluation *)

(** Given [D] related to itself, and at the line's end at every later
    stage to the side's own instances along the tube at the target
    and at the base, the [s1ind] is related to [D]: by
    [cper_s1ind_hcom], with [s1v_side_on] and [s1v_side_stuck]. *)
Theorem s1v_side :
  cper A R d D D ->
  (forall t, Semantics.sat (dcomp t dvar) a ->
     cper L (cenv_shift t env) (ey t) (D0 t) (ceval (V tube zeta) (cenv_shift t env) (ey t))) ->
  (forall t, dsubst (dcomp t dvar) r = dsubst (dcomp t dvar) r' ->
     cper L (cenv_shift t env) (ey t) (D0 t) (ceval (V (var 0) d) (cenv_shift t env) (dcomp t dvar))) ->
  cper A R d c0 D.
Proof.
  intros HD P1 P2.
  destruct (cs1_hcom_inv2 _ _ _ _ _ _ S0 H H) as (_ & _ & _ & _ & _ & _ & St & _).
  exact (cper_s1ind_hcom A R d GR TA _ _ _ (tau 0) rho delta sigma r r' a G D St HD
    (fun t => s1v_side_on t (P1 t) (P2 t)) s1v_side_stuck).
Qed.

End Side.
