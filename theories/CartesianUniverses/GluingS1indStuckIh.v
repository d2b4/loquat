(** The motive of the induction on [gs1] (GluingS1indIh.v's [s1ind_ih]) at a stuck
    composition in the circle, given its premises at the base and along the tube: under a
    glued substitution extended by the scrutinee, the scrutinee's [s1ind] is glued at every
    closure of the motive there ([gl_s1ind_stuck]). GluingS1indCom.v's [gl_s1ind_comt] glues
    the composition at the end of its line, from GluingS1indTube.v's and GluingS1indBase.v's
    premises; GluingEquivFun.v's [glu_along] moves it to the motive along GluingS1indEnd.v's
    [s1com_teq_end] and the reading of [s1ind_comt] (NbeHcomS1ind.v) related to the [s1ind]
    of the variable there (GluingS1indStuckRel.v's [s1stuck_rel], [HP]); and the composition
    equals the scrutinee's [s1ind] by [E_s1ind_com] and the scrutinee's equation. Part
    (n4d7b3d3c) of C4's Norm (docs/plans/c4-norm.md), its hypothesis [HP] discharged in part
    (n4d7b3d3b3).

    Source: Written here, after C3's GluingS1indHcom.v ([s1ind_ih_gs1], CartesianCircle), its
    case at a stuck composition, which glues to the value of [s1ind] by [rglued_s1ind_comt]
    and [E_s1ind_com]; here the glued [s1ind_comt] is moved along the model.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingS1indTube GluingS1indEnd GluingS1indStuckRel.
From Loquat.CartesianUniverses Require Import GluingWeaken Presupposition SysLaws.
Import ListNotations.

Section Stuck.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (b0 l0 : tm) (tau : nat -> tm) (delta : stage)
  (Delta : list ty) (u : tm) (X : comp) (rho : cenv) (r r' : dim) (a : cof) (t b : tm).
Hypotheses (HC : wf_ty phi (TS1 :: Gamma) C) (IC : gsem_ty phi (TS1 :: Gamma) C)
  (Tb : has_ty phi Gamma b0 (ty_subst1 tbase C))
  (Tl : has_ty (cshift_ctx phi) (dshift_ctx Gamma) l0 (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
  (Tl0 : tm_eq phi Gamma (tm_dsubst1 d0 l0) b0 (ty_subst1 tbase C))
  (Tl1 : tm_eq phi Gamma (tm_dsubst1 d1 l0) b0 (ty_subst1 tbase C))
  (Hx : genv phi (TS1 :: Gamma) Delta (scons u tau) (ccons X rho) delta)
  (Hc : chcom X r r' a) (Ha : decide [] a = false) (Hu : tm_eq [] Delta u (com TS1 r r' a t b) TS1)
  (HK : kan_ok [] Delta TS1 r r' a t b)
  (Ht : forall theta, decide [] (csubst theta (cshift a)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (comp_shift theta (chtube X)))
  (Hb : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase X)))
  (IHt : forall theta, decide [] (csubst theta (cshift a)) = true ->
     s1ind_ih phi Gamma C b0 l0 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (comp_shift theta (chtube X)))
  (IHb : forall sigma, s1ind_ih phi Gamma C b0 l0 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase X))).

Local Notation d := (dcomp dvar delta).
Local Notation wb := (comp_shift dvar (ceval b0 rho delta)).
Local Notation wl := (comp_shift dvar (ceval (plam l0) rho delta)).
Local Notation env := (cs1env X wb wl (cenv_shift dvar rho)).
Local Notation zeta := (dcomp dshift (dcomp dvar delta)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation TT := (ty_subst (scons tube (s1sub tube zeta var)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst zeta C))).
Local Notation Tt := (s1ind (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d C))) (tm_dshift (var 2))
  (tm_dsubst (dup dshift) (papp (var 3) (dvar 0))) tube).
Local Notation Bv := (s1ind (ty_ren (up_ren S) C) (tm_ren S b0) (tm_ren S l0) (var 0)).
Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
Local Notation b0' := (tm_subst tau (tm_dsubst delta b0)).
Local Notation l0' := (tm_subst (dlift tau) (tm_dsubst (dup delta) l0)).
Local Notation A' := (ty_subst1 (fill TS1 r a t b) (ty_dshift C0)).
Local Notation ti := (s1ind (ty_dshift C0) (tm_dshift b0') (tm_dsubst (dup dshift) l0') t).

Let Hg : genv phi Gamma Delta tau rho delta := genv_tail _ _ _ _ _ _ _ Hx.
Let GX : cereg (ccons X rho) := proj1 (proj2 (proj2 (proj2 Hx))).
Let RX : creg X := GX 0.
Let Y : gtie Delta TS1 u X := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hx)))) 0 TS1 (in_here _ _)).

(** [s1ind_comt]'s reading related, at the motive at the environment extended by the
    scrutinee, to the [s1ind] of the variable there (GluingS1indStuckRel.v). *)
Let HP : cper C (ccons X rho) delta (ceval (s1ind_comt (ty_dsubst d C) r r' a) env dvar)
  (ceval Bv (ccons X rho) delta) :=
  s1stuck_rel phi Gamma C b0 l0 tau delta Delta u X rho r r' a HC Tb Tl Tl0 Tl1 Hx Hc.

(** * The motive at a stuck composition *)

(** The scrutinee's [s1ind] glued at every closure of the motive at the environment extended
    by the scrutinee. *)
Theorem gl_s1ind_stuck L P E : glu L C (ccons X rho) delta P E ->
  E Delta (ty_subst1 u C0) (s1ind C0 b0' l0' u) (ceval Bv (ccons X rho) delta).
Proof.
  intros D.
  pose proof (s1ind_loop_path _ _ _ _ _ HC Tl Tl0 Tl1) as Tp.
  pose proof (proj1 (proj2 (proj2 (proj2 Hg)))) as G.
  (* The [s1ind] of the scrutinee equals the composition [s1ind] reads at it. *)
  pose proof (genv_has_ty _ _ _ _ _ _ Hx _ _ (s1base_typed _ _ _ _ _ HC Tb Tl Tl0 Tl1)) as T0.
  assert (EC : ty_subst (up (scons u tau)) (ty_dsubst delta (ty_ren (up_ren S) C)) = C0)
    by (rewrite ty_dsubst_ren, ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity).
  cbn [tm_dsubst tm_subst] in T0; rewrite EC, !tm_dsubst_ren, !tm_subst_ren in T0.
  change (has_ty [] Delta (s1ind C0 b0' l0' u) (ty_subst (scons u tau) (ty_dsubst delta C))) in T0.
  rewrite <- ty_subst1_up in T0.
  destruct (s1ind_inv _ _ _ _ _ _ _ T0) as (WC0 & Tb0 & Tl' & _).
  pose proof (E_s1ind _ _ _ _ _ _ _ _ _ _ T0 (TE_refl _ _ _ WC0) (Typing.E_refl _ _ _ _ Tb0)
    (Typing.E_refl _ _ _ _ Tl') Hu) as ES.
  pose proof (ty_eq_subst1_both _ _ _ _ _ _ _ (TE_refl _ _ _ WC0) Hu) as TEu.
  pose proof (T_conv _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ ES)) TEu) as T1.
  pose proof (E_s1ind_com _ _ _ _ _ _ _ _ _ _ T1) as E2.
  (* The composition glued at the end of its line, from the premises at the tube and the base. *)
  destruct (gl_s1tube phi Gamma C b0 l0 tau delta Delta u X rho r r' a t b HC IC Tb Tl Tl0 Tl1 Hg RX Hc Y Ha Hu HK
    Ht IHt) as (kt & GT).
  destruct (gl_s1base phi Gamma C b0 l0 tau delta Delta u X rho r r' a t b HC IC Tb Tl Tl0 Tl1 Hg RX Hc Y Ha Hu HK
    Hb IHb) as (kb & GB).
  pose proof (fun s x => gtie_s1tube phi Gamma C b0 l0 tau delta Delta u X rho r r' a t b HC Tb Tl Tl0 Tl1 Hg RX Hc Y
    Ha Hu HK Ht s x) as YT.
  pose proof (gtie_s1base phi Gamma C b0 l0 tau delta Delta u X rho r r' a t b HC Tb Tl Tl0 Tl1 Hg RX Hc Y Ha Hu HK Hb)
    as YB.
  assert (GT' : forall s x, Semantics.sat (dcomp s dvar) a -> gl_one (max kt kb) TT (cenv_shift s env)
    (dscons x (dcomp s dvar)) (dctx s Delta) (ty_dsubst (dscons x s) A') (tm_dsubst (dscons x s) ti)
    (ctube Tt env dvar s x)).
  { intros s x Hsa; destruct (GT s x Hsa) as (P1 & E1 & D1 & He1).
    exists P1, E1; split; [exact (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_l _ _) D1) | exact He1]. }
  destruct (gl_s1ind_comt phi Gamma C b0 l0 tau delta Delta u X rho r r' a t b (max kt kb) HC IC Tb Tp Hg RX Hc Y Ha
    Hu HK Ht Hb GT' YT (gl_cumu _ _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) GB) YB (ex_intro _ _ T1)) as (k & P1 & E1 & D1 & He1).
  (* Moved to the motive along the model, and to the [s1ind] of the scrutinee. *)
  destruct (s1com_teq_end phi Gamma C tau delta Delta u X rho wb wl r r' a t b HC Hx RX
    (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G)) Hc Y Ha Hu HK Ht Hb) as (k' & K).
  assert (Ge : cereg env) by exact (cereg_cs1env _ _ _ _ RX (creg_shift dvar _ (creg_eval _ _ _ G))
    (creg_shift dvar _ (creg_eval _ _ _ G)) (cereg_shift dvar _ G)).
  pose proof (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ge GX K HP D1 D He1) as R.
  rewrite ty_dsubst1_motive, fill_dsubst1 in R.
  refine (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ D GX R (TE_sym _ _ _ _ TEu) _).
  exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E2) (E_conv _ _ _ _ _ _ (E_sym _ _ _ _ _ ES) TEu)).
Qed.

End Stuck.
