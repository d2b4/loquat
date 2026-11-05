(** The case [s1per_hcom] of C4's NbeS1indRule.v ([s1vrel_hcom]), which
    NbeS1indVarRule.v closes. At two stuck compositions related by
    [s1per], with the inductive hypotheses moved to the scrutinees along
    [c1sim] (NbeS1indMove.v's [s1coh_vrel_sim] and [s1src_vrel_sim]),
    each side's [s1ind] is glued to its own evaluation of [s1ind_comt]
    by NbeS1indSide.v's [s1v_side], and the two evaluations are related
    by NbeS1indCom.v's [s1v_com] and NbeS1indComEnd.v's [s1v_com_end]
    ([s1v_sides]). The premises of [s1v_side] for each side, its
    evaluation related at the line's end to its own instances of
    [s1var], come from [s1v_com_at] by the PER laws there, through the
    first side's evaluation and the other side's instances, so that
    [s1vrel] is never needed with the sides swapped. The other side's
    substitutions are read in the context of [s1var] at its own motive
    (NbeS1indCtx.v's [csub_per_s1vctx]).

    Source: Written here, following C3's NbeS1indSides.v (CartesianCircle),
    unchanged but for C4's relations at the circle and its levels
    (part (n3d8d4b4d) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indSide,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeS1indMove,
    CartesianUniverses.NbeSbS1, CartesianUniverses.NbeSemEquiv,
    CartesianUniverses.NbeSemS1, CartesianInterval.Instances,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianUniverses Require Export NbeS1indSide.
From Loquat.CartesianUniverses Require Import NbeNeApp NbeS1indMove NbeSbS1 NbeSemEquiv NbeSemS1.

(** A type equality at a later stage. *)
Lemma cteq_shift l A rho delta A' rho' delta' t : cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta' -> cteq l A (cenv_shift t rho) (dcomp t delta) A' (cenv_shift t rho') (dcomp t delta').
Proof.
  intros G G' (R0 & D0); destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D0 G G' t) as (R1 & D1 & _); exists R1; exact D1.
Qed.

Section Sides.

(** Two stuck compositions, with the inductive hypotheses of the case
    [s1per_hcom], and two substitutions related in the context of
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
  destruct (proj1 (cper_s1_iff _ _ _ _ GR) PX) as (_ & _ & Q).
  apply (s1parts_s1per X X' r r' a a'); [| exact H | exact H'].
  exact (s1per_ext _ _ (Q dvar) _ _ (comp_eq_shift_dvar _ RX) (comp_eq_shift_dvar _ RX')).
Qed.

(** Each side's motive, Kan and valid against itself, and its
    substitutions related to themselves, the other side's read in the
    context of [s1var] at its own motive. *)
Let HK1 : csv phi (TS1 :: Gamma) C C. Proof. exact (csv_wf_l _ _ _ _ HK). Qed.
Let HK2 : csv phi (TS1 :: Gamma) C' C'. Proof. exact (csv_wf_l _ _ _ _ (csv_sym _ _ _ _ HK)). Qed.
Let KK1 : ckanv phi (TS1 :: Gamma) C C. Proof. exact (ckanv_trans _ _ _ _ _ HK KK (ckanv_sym _ _ _ _ HK KK)). Qed.
Let KK2 : ckanv phi (TS1 :: Gamma) C' C'.
Proof. exact (ckanv_trans _ _ _ _ _ (csv_sym _ _ _ _ HK) (ckanv_sym _ _ _ _ HK KK) KK). Qed.
Let HGs : csem_ctx phi Gs. Proof. exact (s1v_ctx _ _ _ _ (csv_id _ _ _ _ HK) (csv_dshift _ _ _ _ HK)). Qed.
Let HGs' : csem_ctx phi (s1vctx C' Gamma).
Proof. exact (s1v_ctx _ _ _ _ (csv_id _ _ _ _ HK2) (csv_dshift _ _ _ _ HK2)). Qed.
Let Ectx : csctx Gs delta. Proof. exact (csem_ctx_csctx _ _ _ HGs Hs). Qed.
Let Es1 : csub_per Gs delta tau rho tau rho. Proof. exact (csub_per_refl_l _ _ _ _ _ _ Ectx G G' E). Qed.
Let Es2 : csub_per (s1vctx C' Gamma) delta tau' rho' tau' rho'.
Proof. exact (csub_per_s1vctx _ _ _ _ _ _ _ _ _ HK Hs G' G' (csub_per_refl_r _ _ _ _ _ _ Ectx G G' E)). Qed.

(** The inductive hypotheses moved to the scrutinees along [c1sim]. *)
Let IK1 : forall e e', s1coh X r r' a e e' -> s1vrel e e'. Proof. exact (s1coh_vrel_sim _ _ _ _ _ P IHk). Qed.
Let IK2 : forall e e', s1coh X' r r' a' e e' -> s1vrel e e'. Proof. exact (s1coh_vrel_sim _ _ _ _ _ P' IHk'). Qed.

Let ITB1 := s1src_vrel_sim _ _ _ _ P IHl.
Let ITB2 := s1src_vrel_sim _ _ _ _ P' IHr.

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
Let Te1 t : exists l, cteq l (L tau Cr a) (cenv_shift t env) (ey t) A (cenv_shift t R) (dcomp t d).
Proof. exact (s1v_end_teq_at phi Gs delta sigma tau tau' rho rho' HGs Hs G G' E Cr Cr' HCr (tau 0) (tau' 0) wb wl Rb Rl
  r r' a PX H t). Qed.

Let Te2 t : exists l, cteq l (L tau' Cr' a') (cenv_shift t env') (ey t) A' (cenv_shift t R') (dcomp t d).
Proof.
  exact (s1v_end_teq_at phi (s1vctx C' Gamma) delta sigma tau' tau' rho' rho' HGs' Hs G' G' Es2 Cr' Cr' (s1v_csv _ _ _ _ HK2)
    (tau' 0) (tau' 0) wb' wl' Rb' Rl' r r' a' (cper_shift _ _ _ _ _ sigma G' (proj2 Es2)) H' t).
Qed.

Let TAs : exists l, cteq l A R d A' R' d.
Proof.
  destruct (s1v_lvl _ _ _ _ HK) as (lC & HCm & _); exists lC.
  exact (cteq_shift lC _ _ _ _ _ _ sigma G G' (s1v_teq phi Gamma C C' lC HCm delta tau tau' rho rho' Hs G G' E)).
Qed.

Let Gt t : cereg (cenv_shift t env). Proof. apply cereg_shift, cereg_cs1env; assumption. Qed.
Let Gt' t : cereg (cenv_shift t env'). Proof. apply cereg_shift, cereg_cs1env; assumption. Qed.

(** A relation at the first side's line at its end is one at the other
    side's, through the motives at the scrutinees. *)
Let ML t x y : cper (L tau Cr a) (cenv_shift t env) (ey t) x y -> cper (L tau' Cr' a') (cenv_shift t env') (ey t) x y.
Proof.
  destruct (Te1 t) as (l1 & Q1); destruct (Te2 t) as (l2 & Q2); destruct TAs as (l0 & Q0).
  intros P0.
  apply (proj1 (cper_teq l1 _ _ _ _ _ _ _ _ (Gt t) (cereg_shift _ _ GR) Q1)) in P0.
  apply (proj1 (cper_teq l0 _ _ _ _ _ _ _ _ (cereg_shift _ _ GR) (cereg_shift _ _ GR')
    (cteq_shift l0 _ _ _ _ _ _ t GR GR' Q0))) in P0.
  exact (proj2 (cper_teq l2 _ _ _ _ _ _ _ _ (Gt' t) (cereg_shift _ _ GR') Q2) P0).
Qed.

(** NbeS1indCom.v's relations at every later stage: the evaluations,
    and the first against the other side's instances. *)
Let Pat := s1v_com_at phi Gs delta sigma tau tau' rho rho' HGs Hs G G' E Cr Cr' HCr KCr X (chtube X') (chbase X')
  wb wb' wl wl' RX Rt' Ru' Rb Rb' Rl Rl' r r' a a' PS HB HT HTB.

(** * The two evaluations *)

(** The two evaluations of [s1ind_comt] are related at the motive at
    the scrutinee, by [s1v_com] and [s1v_com_end]. *)
Lemma s1v_sides_com : cper A R d D D'.
Proof.
  exact (s1v_com_end phi Gs delta sigma tau tau' rho rho' HGs Hs G G' E Cr Cr' HCr (tau 0) (tau' 0) wb wl Rb Rl r r' a PX H
    _ _ (s1v_com phi Gs delta sigma tau tau' rho rho' HGs Hs G G' E Cr Cr' HCr KCr X (chtube X') (chbase X')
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
  - exact (cper_trans _ _ _ _ _ _ GR Dx (cper_sym _ _ _ _ _ GR Dx)).
  - intros t Ha; apply (cper_trans _ _ _ _ _ _ (Gt t) (proj1 (proj2 (Pat t)) Ha)).
    exact (cper_sym _ _ _ _ _ (Gt t) (s1v_com_tube phi Gs delta sigma tau tau' rho rho' HGs Hs G G' E Cr Cr' HCr
      X (chtube X') (chbase X') wb wb' wl wl' RX Rt' Ru' Rb Rb' Rl Rl' r a a' PS HT t _ Ha)).
  - intros t Q; apply (cper_trans _ _ _ _ _ _ (Gt t) (proj2 (proj2 (Pat t)) Q)).
    pose proof (s1v_com_base_at phi Gs delta sigma tau tau' rho rho' HGs Hs G G' E Cr Cr' HCr X (chtube X') (chbase X')
      wb wb' wl wl' RX Rt' Ru' Rb Rb' Rl Rl' r a a' PS HB t) as B.
    rewrite Q in B; exact (cper_sym _ _ _ _ _ (Gt t) B).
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
  - destruct TAs as (l0 & Q0).
    exact (proj1 (cper_teq l0 _ _ _ _ _ _ _ _ GR GR' Q0) (cper_trans _ _ _ _ _ _ GR (cper_sym _ _ _ _ _ GR Dx) Dx)).
  - intros t Ha'; apply ML.
    apply (cper_trans _ _ _ _ _ _ (Gt t) (cper_sym _ _ _ _ _ (Gt t) (proj1 (Pat t)))).
    exact (proj1 (proj2 (Pat t)) (proj2 (proj1 PS _) Ha')).
  - intros t Q; apply ML.
    apply (cper_trans _ _ _ _ _ _ (Gt t) (cper_sym _ _ _ _ _ (Gt t) (proj1 (Pat t)))).
    exact (proj2 (proj2 (Pat t)) Q).
Qed.

(** The two [s1ind]s are related, each to its evaluation and those to
    each other. *)
Theorem s1v_sides : cper A R d c0 c0'.
Proof.
  destruct TAs as (l0 & Q0).
  apply (cper_trans _ _ _ _ _ _ GR s1v_sides_one), (cper_trans _ _ _ _ _ _ GR s1v_sides_com).
  exact (cper_sym _ _ _ _ _ GR (proj2 (cper_teq l0 _ _ _ _ _ _ _ _ GR GR' Q0) s1v_sides_other)).
Qed.

End Sides.
