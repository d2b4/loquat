(** The branches of a [sumrec] in C5's semantic judgments
    (GluingSemantic.v), at the closure a neutral [sumrec] reads them in.
    Under the variable reflected at a part of the sum, glued
    substitutions extend by that variable (GluingSumrecMotive.v), and at
    the sum by its injection ([genv_inj_var]); the branch is glued there
    at the motive at the injection, so it has a readback, which is a
    normal form it is related to. Where the scrutinee reads a neutral at
    a sum, of a closure of its own, the variables reflected at that
    closure's parts are related to those at the sum's own (NbeSumVar.v),
    and the branch reads back alike under both ([gsumrec_branch]). A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingNatrecStep.v
    ([gl_natrec_step]), GluingSumrecInj.v ([sumrec_inj_model]) and
    NbeSemSumrecNe.v ([sumrec_branch_rb]), whose headers give the
    sources. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require GluingCodeBind.
From Loquat.CartesianTarget Require Import GluingSumrecMotive GluingBranch GluingReflect GluingSumRules
  GluingWeaken NbeRbSum NbeSumVar NbeSemSumrecNe NbeSemSum NbeSemSumrecBranch NbeSemNatrecNe NbeRegularRead SubstOrder.
Import ListNotations.

Section Branch.
  Variables (phi : list cof) (Gamma : list ty) (A B C : ty) (l r x : tm).
  Hypotheses (WA : wf_ty phi Gamma A) (WB : wf_ty phi Gamma B) (HC : wf_ty phi (TSum A B :: Gamma) C)
    (Tl : has_ty phi (A :: Gamma) l (sumrec_inl_ty C)) (Tr : has_ty phi (B :: Gamma) r (sumrec_inr_ty C))
    (Tx : has_ty phi Gamma x (TSum A B)) (IA : gsem_ty phi Gamma A) (IB : gsem_ty phi Gamma B)
    (IC : gsem_ty phi (TSum A B :: Gamma) C)
    (Il : gsem_tm phi (A :: Gamma) l (sumrec_inl_ty C)) (Ir : gsem_tm phi (B :: Gamma) r (sumrec_inr_ty C)).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Local Notation tS := (fun n => tm_ren S (tm_dsubst dvar (tau n))).
  Local Notation rS := (cenv_ren S (cenv_shift dvar rho)).
  Local Notation dS := (dcomp dvar delta).
  Local Notation A' := (ty_subst tau (ty_dsubst delta A)).
  Local Notation B' := (ty_subst tau (ty_dsubst delta B)).
  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
  (** The variable reflected at the part [bp] of the sum's own closure. *)
  Local Notation y0 bp := (creflect (spart bp A B) rS dS (var 0)).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let G1 : cereg rS := cereg_ren S _ (cereg_shift dvar _ Gr).

  Lemma gsb_part_ty bp : ty_subst tau (ty_dsubst delta (spart bp A B)) = spart bp A' B'.
  Proof. destruct bp; reflexivity. Qed.

  Lemma gsb_under bp : genv phi Gamma (spart bp A' B' :: Delta) tS rS dS.
  Proof.
    rewrite <- gsb_part_ty; apply (genv_under _ _ _ _ _ _ Hg); destruct bp; assumption.
  Qed.

  Lemma gsb_var bp : genv phi (spart bp A B :: Gamma) (spart bp A' B' :: Delta) (scons (var 0) tS)
    (ccons (y0 bp) rS) dS.
  Proof.
    rewrite <- gsb_part_ty; apply (genv_var _ _ _ _ _ _ Hg); destruct bp; assumption.
  Qed.

  (** The injection of the variable, related at the sum to itself and
      cofinal with the injection's evaluation. *)
  Lemma gsb_inj_cper bp : cper (TSum A B) rS dS (cinj bp (y0 bp)) (cinj bp (y0 bp)).
  Proof.
    pose proof (W_sum _ _ _ _ WA WB) as WS.
    pose proof (gsb_under bp) as Hg1.
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WS) Hg1) as (kS & RS & DS).
    assert (WP : wf_ty phi Gamma (spart bp A B)) by (destruct bp; assumption).
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WP) Hg1) as (kP & CP).
    pose proof (cper_creflect _ _ _ _ _ G1 (nterm_var 0) CP) as PR.
    destruct bp; [exact (cper_sum_inl _ _ _ _ _ _ _ _ G1 DS PR) | exact (cper_sum_inr _ _ _ _ _ _ _ _ G1 DS PR)].
  Qed.

  Lemma gsb_inj_ccof bp : ccof (ceval (sinj bp (var 0)) (ccons (y0 bp) rS) dS) (cinj bp (y0 bp)).
  Proof.
    pose proof (gsb_var bp) as (_ & _ & _ & Gv & _).
    destruct bp; (eapply ccof_trans; [apply ccof_eval_inl || apply ccof_eval_inr; exact Gv |]).
    - exact (ccof_inj true _ _ (ccof_var 0 _ dS Gv)).
    - exact (ccof_inj false _ _ (ccof_var 0 _ dS Gv)).
  Qed.

  Lemma gsb_inj_eval bp : cper (TSum A B) rS dS (ceval (sinj bp (var 0)) (ccons (y0 bp) rS) dS) (cinj bp (y0 bp)).
  Proof.
    pose proof (gsb_var bp) as (_ & _ & _ & Gv & _).
    exact (cper_l_ccof _ _ _ _ _ _ G1 (creg_eval _ _ _ Gv) (ccof_sym _ _ (gsb_inj_ccof bp)) (gsb_inj_cper bp)).
  Qed.

  (** At the sum, the substitution moved past the variable extends by its
      injection. *)
  Theorem genv_inj_var bp : genv phi (TSum A B :: Gamma) (spart bp A' B' :: Delta) (scons (sinj bp (var 0)) tS)
    (ccons (cinj bp (y0 bp)) rS) dS.
  Proof.
    pose proof (W_sum _ _ _ _ WA WB) as WS.
    pose proof (gsb_var bp) as Hv; pose proof Hv as (_ & HGP & _ & Gv & _).
    pose proof (gsb_under bp) as Hg1.
    (* The injection of the variable, typed and glued under the variable. *)
    pose proof (wf_ty_ren _ _ _ _ _ (ren_ok_shift _ (spart bp A B)) HGP WA) as WA1.
    pose proof (wf_ty_ren _ _ _ _ _ (ren_ok_shift _ (spart bp A B)) HGP WB) as WB1.
    pose proof (W_sum _ _ _ _ WA1 WB1) as WS1.
    assert (Tv : has_ty phi (spart bp A B :: Gamma) (var 0) (spart bp (ty_ren S A) (ty_ren S B)))
      by (destruct bp; exact (T_var _ _ _ _ HGP (in_here _ _))).
    assert (Ti : has_ty phi (spart bp A B :: Gamma) (sinj bp (var 0)) (TSum (ty_ren S A) (ty_ren S B)))
      by (destruct bp; [apply T_inl | apply T_inr]; assumption).
    pose proof (gsem_ty_wk _ _ (spart bp A B) _ WA IA) as IA1.
    pose proof (gsem_ty_wk _ _ (spart bp A B) _ WB IB) as IB1.
    assert (Iv : gsem_tm phi (spart bp A B :: Gamma) (var 0) (spart bp (ty_ren S A) (ty_ren S B)))
      by (destruct bp; exact (gsem_var _ _ _ _ (in_here _ _))).
    pose proof (gsem_T_sinj bp _ _ _ _ _ WA1 WB1 Tv IA1 IB1 Iv) as Ii.
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_sum _ _ _ _ WS1 IA1 IB1) Ii _ _ _ _ Hv) as (li & Gi).
    pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Ti Hv) as Yi.
    assert (Q1 : ty_subst (scons (var 0) tS) (ty_dsubst dS (TSum (ty_ren S A) (ty_ren S B))) =
                 ty_subst tS (ty_dsubst dS (TSum A B)))
      by (cbn [ty_dsubst ty_subst]; rewrite !ty_dsubst_ren, !ty_subst_ren; reflexivity).
    assert (Q2 : tm_subst (scons (var 0) tS) (tm_dsubst dS (sinj bp (var 0))) = sinj bp (var 0))
      by (destruct bp; reflexivity).
    rewrite Q1, Q2 in Gi, Yi.
    (* Moved to the sum's closure and to the injection. *)
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WS) Hg1) as (kS & CT).
    pose proof (cteq_sym _ _ _ _ _ _ _ G1 Gv
      (proj2 (cteq_ty_ren_r _ (TSum A B) rS dS (TSum A B) S (ccons (y0 bp) rS) dS G1 Gv) CT)) as CS.
    pose proof (gsb_inj_cper bp) as PI.
    apply (genv_cons _ _ _ _ _ _ _ _ _ (max li kS) Hg1 WS PI).
    - exact (gtie_ccof _ _ _ _ _ (proj1 (cper_reg _ _ _ _ _ PI)) (gsb_inj_ccof bp) Yi).
    - exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gv G1 CS (gsb_inj_eval bp) Gi).
  Qed.
  (** * The branch at a neutral scrutinee *)

  Variables (m0 : nat) (A1 B1 : ty) (rho1 : nat -> stage -> rd) (d1 : stage) (e : tm).
  Hypothesis Eb : ceval x rho delta m0 (dcomp dvar dvar) = RNe (TSum A1 B1) rho1 d1 e.

  Local Notation N := (cne_env (ceval x rho delta) (dcomp dvar dvar)).
  Local Notation xv T := (creflect T (cenv_ren S N) d1 (var 0)).

  (** The motive at the injection of the variable, and the branch's type
      under the variable, are the instances of the branch's type. *)
  Lemma gsb_ty_inj bp : ty_subst (scons (sinj bp (var 0)) tS) (ty_dsubst dS C) =
    spart bp (sumrec_inl_ty C0) (sumrec_inr_ty C0).
  Proof.
    assert (E : ty_dsubst dS C = ty_dsubst delta C).
    { transitivity (ty_dsubst dvar (ty_dsubst delta C)); [rewrite ty_dsubst_comp; reflexivity | apply ty_dsubst_id]. }
    rewrite E; destruct bp; cbn [spart sinj]; unfold sumrec_inl_ty, sumrec_inr_ty; rewrite ty_subst_comp;
      apply ty_subst_ext; intros [| n]; try reflexivity;
      cbn; rewrite tm_subst_ren, tm_dsubst_id, <- (tm_subst_id (tau n)) at 1; rewrite tm_ren_subst;
      apply tm_subst_ext; reflexivity.
  Qed.

  Lemma gsb_ty_branch bp :
    ty_subst (scons (var 0) tS) (ty_dsubst dS (spart bp (sumrec_inl_ty C) (sumrec_inr_ty C))) =
    spart bp (sumrec_inl_ty C0) (sumrec_inr_ty C0).
  Proof.
    destruct bp; cbn [spart]; rewrite ty_motive_eq;
      [rewrite ty_dsubst_sumrec_inl, ty_subst_sumrec_inl | rewrite ty_dsubst_sumrec_inr, ty_subst_sumrec_inr];
      reflexivity.
  Qed.

  (** The branch [bp], under the variable reflected at the part of the
      neutral's closure: its readback, and the normal form it is related to. *)
  Theorem gsumrec_branch bp : exists t,
    crb C (ccons (cinj bp (xv (spart bp A1 B1))) rS) dS
      (ceval (spart bp l r) (ccons (xv (spart bp A1 B1)) rS) dS) t /\
    nf_of (spart bp A' B' :: Delta) (spart bp (sumrec_inl_ty C0) (sumrec_inr_ty C0))
      (tm_subst (up tau) (tm_dsubst delta (spart bp l r))) t.
  Proof.
    pose proof Hg as (Hs & _ & _ & _ & Ep & _).
    pose proof (gsb_var bp) as Hv; pose proof Hv as (_ & _ & _ & Gv & _).
    pose proof (gsb_under bp) as Hg1; pose proof Hg1 as (Hs1 & _ & _ & _ & E1 & _).
    pose proof (genv_inj_var bp) as HgI; pose proof HgI as (_ & _ & _ & GI & _).
    destruct (cper_reg _ _ _ _ _ (gsb_inj_cper bp)) as (RI & _).
    (* The branch, glued under the variable at its part. *)
    assert (Tb : has_ty phi (spart bp A B :: Gamma) (spart bp l r) (spart bp (sumrec_inl_ty C) (sumrec_inr_ty C)))
      by (destruct bp; assumption).
    assert (Ib : gsem_tm phi (spart bp A B :: Gamma) (spart bp l r) (spart bp (sumrec_inl_ty C) (sumrec_inr_ty C)))
      by (destruct bp; assumption).
    destruct (Ib _ _ _ _ Hv) as (l2 & T2 & Gs).
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tb Hv) as Pb.
    pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Tb Hv) as Yb; rewrite gsb_ty_branch in Yb.
    (* In the model, the branch's type under the variable is the motive at
       the variable's injection. *)
    destruct (proj2 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ HC))) as (lC & HCl).
    assert (Esub : csub_per (TSum A B :: Gamma) dS (scons (sinj bp (var 0)) (fun k => var (S k)))
                     (ccons (y0 bp) rS) var (ccons (cinj bp (y0 bp)) rS)).
    { split; [exact (csub_per_wk _ _ _ _ _ _ _ _ G1 G1 (Gv 0) RI E1) |].
      refine (cper_r_ccof _ _ _ _ _ _ Gv (creg_eval _ _ _ GI) (ccof_sym _ _ (ccof_var 0 _ dS GI)) _).
      change (stl (scons (sinj bp (var 0)) (fun k => var (S k)))) with (fun k => var (S k)).
      rewrite (ty_subst_var_ren S).
      exact (proj2 (cper_ty_ren (TSum A B) S _ _ _ _ Gv) (gsb_inj_eval bp)). }
    pose proof (HCl _ _ _ _ _ Hs1 Gv GI Esub) as TS; rewrite ty_subst_id in TS.
    assert (Qd : ty_subst (scons (sinj bp (var 0)) (fun k => var (S k))) C =
                 spart bp (sumrec_inl_ty C) (sumrec_inr_ty C)) by (destruct bp; reflexivity).
    rewrite Qd in TS.
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gv GI TS) Pb) as Pb'.
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gv GI TS Pb' Gs) as G2.
    destruct IC as (lC' & ICl).
    pose proof (ICl _ _ _ _ HgI) as Hty; rewrite gsb_ty_inj in Hty.
    pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ GI Hty G2) as G3.
    (* The common readback under the variables of the two closures. *)
    pose proof (sum_var_part0 _ _ _ _ _ dvar _ _ _ _ _ _ S bp (var 0) Gr (genv_tm_cper _ _ _ _ _ _ _ _ Tx Hg) Eb
      (nterm_var 0)) as PX.
    assert (GN : cereg N) by (apply cereg_cne, creg_eval, Gr).
    pose proof (sumrec_branch_rb _ _ _ _ _ _ _ _ _ _ _ _ _ HCl HCl
      (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tx)) (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tl))
      (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tr)) delta var var rho rho Hs Gr Gr Ep bp dvar
      (cenv_shift dvar rho) dS A B N d1 A1 B1 (cereg_shift dvar _ Gr) GN) as Hrb.
    assert (Ut : forall t, tm_subst (up var) t = t)
      by (intros t; rewrite (tm_subst_ext t _ var up_var); apply tm_subst_id).
    rewrite (ty_subst_id (spart bp A B)), ty_subst_up_var, !Ut in Hrb.
    destruct (Hrb PX) as (t & H0 & H1).
    pose proof (gl_reify _ _ _ _ _ _ _ _ _ GI G3 Yb Pb' H0) as Nt; rewrite GluingCodeBind.tm_inst_var0 in Nt.
    exists t; split; [exact H1 | exact Nt].
  Qed.
End Branch.

(** * Examples *)

(** Under the variable reflected at the left part of [bool + bool], the
    empty substitution extends at the sum by the variable's left injection. *)
Example genv_inj_var_bool rho : cereg rho ->
  genv [] [TSum TBool TBool] [TBool] (scons (tinl (var 0)) (fun n => tm_ren S (tm_dsubst dvar (var n))))
    (ccons (cinjl (creflect TBool (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar dvar) (var 0)))
      (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar dvar).
Proof.
  intros Gr; pose proof (W_bool [] [] (C_nil [])) as HB.
  exact (genv_inj_var [] [] TBool TBool HB HB (gsem_W_bool _ _) (gsem_W_bool _ _) [] var rho dvar
    (genv_nil _ Gr) true).
Qed.
