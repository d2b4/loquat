(** The end of the line along which [s1ind] composes at a stuck composition in the circle
    ([s1ind_comt], NbeHcomS1ind.v), equal in the model to the motive at the environment
    extended by the scrutinee ([s1com_teq_end]): both closures are related to the context's
    environment at their instances, GluingS1indLine.v's [s1line_rel] at the line's end
    (GluingKanTieValid.v's [gty_rel_end]) and the extended substitution's [genv_ty_rel], and
    the two instances are equal, the filler at the target being the composition, which
    equals the scrutinee. Part (n4d7b3d3a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after C4's GluingS1indCom.v ([s1com_teq_base]), at the line's end;
    C3's GluingS1indHcom.v ([s1ind_ih_gs1], CartesianCircle) moves its gluing along the
    syntactic equation of the two instances instead ([rglued_conv]).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingS1indCom.
From Loquat.CartesianUniverses Require Import GluingWeaken GluingKanTieValid NbeSemComplete Presupposition SysLaws.
Import ListNotations.

Section End.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (tau : nat -> tm) (delta : stage)
  (Delta : list ty) (u : tm) (X : comp) (rho : cenv) (wb wl : comp) (r r' : dim) (a : cof) (t b : tm).
Hypotheses (HC : wf_ty phi (TS1 :: Gamma) C)
  (Hx : genv phi (TS1 :: Gamma) Delta (scons u tau) (ccons X rho) delta)
  (RX : creg X) (Rb : creg wb) (Rl : creg wl) (Hc : chcom X r r' a) (Y : gtie Delta TS1 u X)
  (Ha : decide [] a = false) (Hu : tm_eq [] Delta u (com TS1 r r' a t b) TS1)
  (HK : kan_ok [] Delta TS1 r r' a t b)
  (Ht : forall theta, decide [] (csubst theta (cshift a)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (comp_shift theta (chtube X)))
  (Hb : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase X))).

Local Notation d := (dcomp dvar delta).
Local Notation env := (cs1env X wb wl (cenv_shift dvar rho)).
Local Notation F := (fill TS1 r a (papp (var 1) (dvar 0)) (var 0)).
Local Notation L := (ty_subst1 F (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d C)))).
Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
Local Notation A' := (ty_subst1 (fill TS1 r a t b) (ty_dshift C0)).

Let Hg : genv phi Gamma Delta tau rho delta := genv_tail _ _ _ _ _ _ _ Hx.
Let G : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 Hg)).
Let Hg1 : genv phi Gamma Delta tau (cenv_shift dvar rho) d :=
  genv_eenv _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ (dcomp_id_l _)) Hg.

(** * The line's end *)

(** The end of [s1ind_comt]'s line under its environment, equal to the motive at the
    environment extended by the scrutinee. *)
Theorem s1com_teq_end : exists k, cteq k L env (dscons (dsubst dvar r') dvar) C (ccons X rho) delta.
Proof.
  pose proof (s1line_rel phi Gamma C tau d Delta u X wb wl (cenv_shift dvar rho) r r' a t b HC Hg1 RX Rb Rl Hc Y
    Ha Hu HK Ht Hb) as HR.
  assert (EA : ty_subst1 (fill TS1 r a t b) (ty_dshift (ty_subst (up tau) (ty_dsubst d C))) = A')
    by (rewrite (ty_dsubst_ext _ _ _ (dcomp_id_l delta)); reflexivity).
  rewrite EA in HR.
  assert (E1 : cereg env) by exact (cereg_cs1env _ _ _ _ RX Rb Rl (cereg_shift dvar _ G)).
  pose proof (proj1 (proj2 (proj2 (proj2 Hx)))) as GX.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GI.
  (* Both closures related to the context's environment at their instances, which are equal. *)
  destruct (gty_rel_id _ _ _ _ _ E1 HD (gty_rel_end _ _ _ _ _ r' E1 HR)) as (k1 & K1).
  destruct (gty_rel_id _ _ _ _ _ GX HD (genv_ty_rel _ _ _ _ _ _ _ HC Hx)) as (k2 & K2).
  assert (ET : ty_eq [] Delta (ty_dsubst1 r' A') (ty_subst (scons u tau) (ty_dsubst delta C))).
  { pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ (W_sigma _ _ _ _ (W_s1 _ _ (proj1 (proj2 Hg))) HC)) as HS.
    cbn [ty_dsubst ty_subst] in HS; destruct (wf_sigma_inv _ _ _ _ HS) as (_ & WC0).
    replace (ty_subst (scons u tau) (ty_dsubst delta C)) with (ty_subst1 u C0).
    2:{ unfold ty_subst1; rewrite ty_subst_comp; apply ty_subst_ext; intros [| n]; [reflexivity |].
        unfold up; cbn; rewrite tm_subst_ren; rewrite <- (tm_subst_id (tau n)) at 2; apply tm_subst_ext; intros m; reflexivity. }
    rewrite ty_dsubst1_motive, fill_dsubst1.
    exact (ty_eq_subst1_both _ _ _ _ _ _ _ (TE_refl _ _ _ WC0) (E_sym _ _ _ _ _ Hu)). }
  destruct (cteq_at_env _ _ _ ET) as (l & K3).
  exists (max k1 (max l k2)); rewrite dsubst_id.
  apply (cteq_trans _ _ _ _ (ty_dsubst1 r' A') (cenv_id Delta) dvar); [exact E1 | exact GI | exact GX | |].
  - exact (cteq_sym _ _ _ _ _ _ _ GI E1 (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) K1)).
  - apply (cteq_trans _ _ _ _ (ty_subst (scons u tau) (ty_dsubst delta C)) (cenv_id Delta) dvar);
      [exact GI | exact GI | exact GX | exact (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_trans _ _ _ (Nat.le_max_l l k2) (Nat.le_max_r k1 _)) K3) |].
    exact (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_trans _ _ _ (Nat.le_max_r l k2) (Nat.le_max_r k1 _)) K2).
Qed.

End End.
