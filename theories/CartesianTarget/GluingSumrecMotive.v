(** The motive of a [sumrec] in C5's semantic judgments (GluingSemantic.v),
    at the closure a neutral [sumrec] reads it in. Under the variable
    reflected at a type, glued substitutions extend by that variable
    ([genv_var]). Where the scrutinee reads a neutral at a sum, of a
    closure of its own, the variable reflected there is related at the
    sum to the one reflected at the sum's own closure (NbeSumVar.v), so
    the motive reads back alike under both, to a normal type it is
    related to ([gsumrec_motive]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingNatrecStep.v
    ([genv_step]) and GluingNatrecNe.v (the motive's normal type in
    [gnatrec_ne]), whose headers give the sources. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingNatVar GluingBranch GluingReflect GluingSumRules NbeSumVar
  NbeSemNatrecNe SubstOrder.
Import ListNotations.

(** * Instances under a variable *)

(** An instance at the substitution moved past a variable is the instance
    weakened. *)
Lemma ty_inst_wk tau delta T :
  ty_subst (fun n => tm_ren S (tm_dsubst dvar (tau n))) (ty_dsubst (dcomp dvar delta) T) =
  ty_ren S (ty_subst tau (ty_dsubst delta T)).
Proof. rewrite <- (ty_later dvar S tau delta T), ty_dsubst_id; reflexivity. Qed.

(** A term under the binder of a substitution moved past its variable. *)
Lemma tm_motive_eq t tau delta : tm_subst (scons (var 0) (fun n => tm_ren S (tm_dsubst dvar (tau n))))
  (tm_dsubst (dcomp dvar delta) t) = tm_subst (up tau) (tm_dsubst delta t).
Proof.
  assert (E : tm_dsubst (dcomp dvar delta) t = tm_dsubst delta t).
  { transitivity (tm_dsubst dvar (tm_dsubst delta t)); [rewrite tm_dsubst_comp; reflexivity | apply tm_dsubst_id]. }
  rewrite E; apply tm_subst_ext; intros [| n]; [reflexivity |]; cbn; rewrite tm_dsubst_id; reflexivity.
Qed.

(** * Under a reflected variable *)

Section Var.
  Variables (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Local Notation tS := (fun n => tm_ren S (tm_dsubst dvar (tau n))).
  Local Notation rS := (cenv_ren S (cenv_shift dvar rho)).
  Local Notation dS := (dcomp dvar delta).

  (** The substitution moved past a variable at an instance of [T]. *)
  Lemma genv_under T : wf_ty phi Gamma T -> genv phi Gamma (ty_subst tau (ty_dsubst delta T) :: Delta) tS rS dS.
  Proof.
    intros WT; pose proof Hg as (_ & _ & HD & _).
    pose proof (C_cons _ _ _ HD (genv_wf_ty _ _ _ _ _ _ Hg _ WT)) as Wc.
    assert (Hxi : ren_ok S (dctx dvar Delta) (ty_subst tau (ty_dsubst delta T) :: Delta))
      by (rewrite dctx_id; exact (ren_ok_shift _ _)).
    exact (genv_later dvar S _ _ _ _ _ _ _ Hg Hxi Wc).
  Qed.

  (** And extended by that variable, reflected at [T]. *)
  Theorem genv_var T : wf_ty phi Gamma T -> gsem_ty phi Gamma T ->
    genv phi (T :: Gamma) (ty_subst tau (ty_dsubst delta T) :: Delta) (scons (var 0) tS)
      (ccons (creflect T rS dS (var 0)) rS) dS.
  Proof.
    intros WT (lT & IT); pose proof Hg as (_ & _ & HD & Gr & _).
    pose proof (C_cons _ _ _ HD (genv_wf_ty _ _ _ _ _ _ Hg _ WT)) as Wc.
    pose proof (genv_under T WT) as Hg1.
    pose proof (cereg_ren S _ (cereg_shift dvar _ Gr)) as G1.
    pose proof (in_here Delta (ty_subst tau (ty_dsubst delta T))) as H0; rewrite <- ty_inst_wk in H0.
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WT) Hg1) as (k & CT).
    pose proof (cper_creflect _ _ _ _ _ G1 (nterm_var 0) CT) as PR.
    apply (genv_cons _ _ _ _ _ _ _ _ _ lT Hg1 WT PR).
    - exact (gtie_var _ _ _ T _ dS G1 H0 (genv_ty_rel _ _ _ _ _ _ _ WT Hg1)).
    - exact (gl_var _ _ _ _ _ _ _ G1 Wc H0 (IT _ _ _ _ Hg1) PR).
  Qed.
End Var.

(** * The motive at a neutral scrutinee *)

Section Motive.
  Variables (phi : list cof) (Gamma : list ty) (A B C : ty) (x : tm).
  Hypotheses (WA : wf_ty phi Gamma A) (WB : wf_ty phi Gamma B) (HC : wf_ty phi (TSum A B :: Gamma) C)
    (Tx : has_ty phi Gamma x (TSum A B)) (IA : gsem_ty phi Gamma A) (IB : gsem_ty phi Gamma B)
    (IC : gsem_ty phi (TSum A B :: Gamma) C).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.
  Variables (m0 : nat) (A1 B1 : ty) (rho1 : nat -> stage -> rd) (d1 : stage) (e : tm).
  Hypothesis Eb : ceval x rho delta m0 (dcomp dvar dvar) = RNe (TSum A1 B1) rho1 d1 e.

  Local Notation rS := (cenv_ren S (cenv_shift dvar rho)).
  Local Notation dS := (dcomp dvar delta).
  Local Notation N := (cne_env (ceval x rho delta) (dcomp dvar dvar)).
  Local Notation xv T := (creflect T (cenv_ren S N) d1 (var 0)).
  Local Notation A' := (ty_subst tau (ty_dsubst delta A)).
  Local Notation B' := (ty_subst tau (ty_dsubst delta B)).
  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).

  (** The motive, under the variable reflected at the neutral's closure:
      its readback, and the normal type it is related to. *)
  Theorem gsumrec_motive : exists TC,
    crbty C (ccons (xv (TSum A1 B1)) rS) dS TC /\ nfty_of (TSum A' B' :: Delta) C0 TC.
  Proof.
    pose proof Hg as (_ & _ & _ & Gr & _).
    pose proof (W_sum _ _ _ _ WA WB) as WS.
    pose proof (genv_var _ _ _ _ _ _ Hg (TSum A B) WS (gsem_W_sum _ _ _ _ WS IA IB)) as Hv.
    pose proof Hv as (_ & _ & _ & Gv & _).
    (* Under the variable reflected at the sum's own closure, the motive's normal type. *)
    destruct IC as (lC & ICl).
    pose proof (ICl _ _ _ _ Hv) as Hm; rewrite ty_motive_eq in Hm.
    destruct (gty_at _ _ _ _ _ _ Gv Hm) as (Pm & Em & Dm & Hpm).
    destruct (glu_tyof _ _ _ _ _ _ _ Dm Gv _ _ Hpm) as (TC & Rm & Nm & _).
    (* That variable is related to the one reflected at the neutral's closure. *)
    pose proof (genv_under _ _ _ _ _ _ Hg (TSum A B) WS) as Hg1; pose proof Hg1 as (Hs1 & _ & _ & G1 & E1 & _).
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WS) Hg1) as (k & CT).
    pose proof (cper_sum_var _ _ _ _ _ _ dvar _ _ _ _ _ _ S (var 0) Gr (genv_tm_cper _ _ _ _ _ _ _ _ Tx Hg) Eb CT)
      as V.
    (* So the motive reads back alike under both. *)
    destruct (proj2 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ HC))) as (lC' & HCl).
    pose proof (cmot_up _ _ _ _ _ _ HCl dS var rS var rS) as CC.
    rewrite (ty_subst_id (TSum A B)), !ty_subst_up_var in CC.
    pose proof (CC _ _ Hs1 G1 G1 E1 V) as CV.
    destruct (cper_reg _ _ _ _ _ V) as (R0 & R1).
    destruct (cteq_crbty _ _ _ _ _ _ _ (cereg_ccons _ _ R0 G1) (cereg_ccons _ _ R1 G1) CV) as (TC' & H0 & H1).
    rewrite (crbty_unique _ _ _ _ _ Gv H0 Rm) in H1.
    exists TC; split; [exact H1 | exact Nm].
  Qed.
End Motive.

(** * Examples *)

(** Under the variable reflected at [bool], the empty substitution extends to the
    context [bool]. *)
Example genv_var_bool rho : cereg rho ->
  genv [] [TBool] [TBool] (scons (var 0) (fun n => tm_ren S (tm_dsubst dvar (var n))))
    (ccons (creflect TBool (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar dvar) (var 0))
      (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar dvar).
Proof.
  intros Gr; pose proof (C_nil []) as Hc.
  exact (genv_var [] [] [] var rho dvar (genv_nil _ Gr) TBool (W_bool _ _ Hc) (gsem_W_bool _ _)).
Qed.
