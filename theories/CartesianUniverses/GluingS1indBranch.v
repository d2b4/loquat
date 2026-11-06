(** The branch at [loop] of an [s1ind] in C4's semantic judgments, at the fresh
    dimension, at the closure a neutral [s1ind] reads it in: applied there as a path
    it is the body at that dimension, related at the motive under [loop] there, and
    so it has a readback, which is a normal form it is related to. Part (n4d7b2) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingS1indNf.v (CartesianCircle), its case
    of a neutral scrutinee, and C4's NbeSemS1indNe.v for the branch in the
    completeness model. Departure: the body is glued by its own judgment, where C3
    reads the path's glued value at the fresh dimension.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingS1indParts, CartesianUniverses.GluingParts,
    CartesianUniverses.GluingPathParts, CartesianUniverses.GluingReflect,
    CartesianUniverses.GluingWeaken, CartesianUniverses.NbeSemS1,
    CartesianUniverses.NbeSemS1indNe, CartesianUniverses.NbePlam,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeSubst,
    CartesianUniverses.ContextLaws, CartesianUniverses.DimStability,
    CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingS1indParts.
From Loquat.CartesianUniverses Require Import ContextLaws DimStability GluingParts GluingPathParts
  GluingReflect GluingWeaken NbePlam NbeSemS1 NbeSemS1indNe NbeShiftLaws NbeSubst SyntaxLaws.
Import ListNotations.

(** * The branch at the fresh dimension *)

(** The branch at [loop] at the fresh dimension, at the closure a neutral [s1ind]
    reads it in: its readback, and the normal form it is related to. *)
Lemma gl_loop_branch phi Gamma Delta tau rho delta C l : wf_ty phi (TS1 :: Gamma) C ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  gsem_ty phi (TS1 :: Gamma) C ->
  gsem_tm (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  genv phi Gamma Delta tau rho delta -> exists n,
  crb C (ccons (fun _ => vloop0) (cenv_shift dshift (cenv_shift dvar rho))) (dcomp dshift (dcomp dvar delta))
    (cloop (comp_shift dvar (ceval (plam l) rho delta))) n /\
  nf_of (dshift_ctx Delta) (ty_subst1 (tloop (dvar 0)) (ty_dshift (ty_subst (up tau) (ty_dsubst delta C))))
    (tm_subst (dlift tau) (tm_dsubst (dup delta) l)) n.
Proof.
  intros HC Tl IC Il Hg; pose proof Hg as (_ & _ & _ & Gr & _).
  set (W := ceval (plam l) rho delta).
  pose proof (genv_stage dshift _ _ _ _ _ _ Hg) as HgS.
  pose proof HgS as (_ & _ & _ & GE & _).
  pose proof (genv_line (dvar 0) _ _ _ _ _ _ HgS) as HgL.
  pose proof HgL as (_ & HG' & _).
  set (E0 := cenv_ren (fun k => k) (cenv_shift dshift rho)) in *.
  set (D0 := dcomp dshift delta) in *.
  set (Lx := ceval (tloop (dvar 0)) E0 (dscons (dvar 0) D0)).
  assert (RL : creg Lx) by apply creg_eval, GE.
  (* The branch's type at the fresh dimension is the motive under [loop] there. *)
  pose proof (cper_loop_at E0 D0 Lx (fun _ => vloop0) (dvar 0) GE RL creg_vloop0
    (fun s => proj1 (cs1_loop_at Lx (dvar 0) (fun m s => eq_refl) s))
    (fun s => proj1 (cs1_loop_at (fun _ => vloop0) (dvar 0) (fun m s => eq_refl) s))) as HLx.
  destruct (cteq_loop_line _ _ _ _ _ _ C (dvar 0) HC HgS) as (k1 & C1).
  destruct (genv_family_both _ _ _ HC) as (k2 & Hk).
  pose proof (Hk _ _ _ _ _ _ HgS HLx) as C2.
  pose proof (cereg_ccons _ _ RL GE) as Gx.
  pose proof (cereg_ccons _ _ creg_vloop0 GE) as Gv0.
  pose proof (cereg_ccons _ _ creg_vloop0 (cereg_shift dshift _ (cereg_shift dvar _ Gr))) as Gt.
  assert (Ee : ceenv (cenv_shift dshift rho) (cenv_shift dshift (cenv_shift dvar rho))).
  { intros n; exact (comp_eq_shift dshift _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ (Gr n)))). }
  assert (Ev : ceenv (ccons (fun _ => vloop0) E0)
                 (ccons (fun _ => vloop0) (cenv_shift dshift (cenv_shift dvar rho))))
    by exact (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_trans _ _ _ (ceenv_ren_id _) Ee)).
  assert (Sd : seq D0 (dcomp dshift (dcomp dvar delta))).
  { intros n; unfold D0, dcomp; rewrite dsubst_id; reflexivity. }
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ GE Gx Gv0 (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l k1 k2) C1)
    (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r k1 k2) C2)) as CT0.
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE Gv0 GE Gt (ceenv_refl _) (seq_refl _) Ev Sd CT0) as CT.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GE Gt CT) (genv_tm_cper _ _ _ _ _ _ _ _ Tl HgL)) as Pl.
  (* The branch at the fresh dimension is the path at [loop] applied there. *)
  pose proof (creg_eval (plam l) _ delta Gr) as RW.
  assert (Z : comp_eq (cpapp (ceval (plam l) E0 D0) (dvar 0)) (cloop (comp_shift dvar W))).
  { change (cloop (comp_shift dvar W)) with (cpapp (comp_shift dshift (comp_shift dvar W)) (dvar 0)).
    apply comp_eq_papp.
    refine (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_ren_id _) (seq_refl _)) _).
    refine (comp_eq_trans _ _ _ (comp_eq_sym _ _ (comp_eq_shift_eval dshift (plam l) rho delta Gr)) _).
    exact (comp_eq_shift dshift _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ RW))). }
  pose proof (creg_cloop dvar l rho delta Gr) as Rcl.
  pose proof (ccof_sym _ _ (ccof_papp_plam l E0 D0 (dvar 0) GE)) as Cc.
  pose proof (creg_papp _ (dvar 0) (creg_eval (plam l) E0 D0 GE)) as Rpp.
  pose proof (cper_r_eq _ _ _ _ _ _ Gt Rcl Z (cper_r_ccof _ _ _ _ _ _ Gt Rpp Cc Pl)) as Pm.
  pose proof (cper_refl_r _ _ _ _ _ Gt Pm) as Ps.
  (* The branch, glued at its type. *)
  pose proof (wf_ty_dshift _ _ _ HC) as HC'; cbn [map] in HC'.
  pose proof (gsem_ty_subst1 _ _ _ _ _ (W_s1 _ _ HG') HC' (T_loop _ _ (dvar 0) HG') (gsem_W_s1 _ _)
    (gsem_ty_dshift _ _ _ HC IC) (gsem_T_loop _ _ _)) as IT.
  destruct (gsem_tm_inst _ _ _ _ IT Il _ _ _ _ HgL) as (lv & Gv).
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GE Gt CT Pm Gv) as G.
  pose proof (gtie_ext _ _ _ _ _ Rcl Z (gtie_ccof _ _ _ _ _ Rpp Cc (genv_tm_tie _ _ _ _ _ _ _ _ Tl HgL))) as Hy.
  destruct (cper_crb_self _ _ _ _ Gt Ps) as (n & Hn).
  exists n; split; [exact Hn |].
  pose proof (gl_reify _ _ _ _ _ _ _ _ _ Gt G Hy Ps Hn) as Nn.
  (* The instance's type and term. *)
  assert (Et : forall k, tm_ren (fun k => k) (tm_dsubst dshift (tau k)) = dlift tau k).
  { intros k; rewrite tm_ren_id; reflexivity. }
  rewrite (ty_subst_ext _ _ _ Et), (tm_subst_ext _ _ _ Et), ty_inst_subst1 in Nn.
  change (dscons (dvar 0) D0) with (dup delta) in Nn.
  rewrite (ty_subst_ext _ _ _ (up_dlift tau)), ty_dsubst_up_shift, ty_subst_dshift in Nn.
  exact Nn.
Qed.

(** * Examples *)

(** The branch [base] of an [s1ind] into the circle is its own normal form, at the
    fresh dimension in the empty context. *)
Example gl_loop_branch_base (rho : cenv) : cereg rho -> exists n,
  nf_of (dshift_ctx []) TS1 tbase n.
Proof.
  intros Gr; pose proof (C_nil []) as Hc.
  assert (HC : wf_ty [] [TS1] TS1) by (apply W_s1; constructor; [exact Hc | apply W_s1, Hc]).
  destruct (gl_loop_branch [] [] [] var rho dvar TS1 tbase HC (T_base _ _ Hc) (gsem_W_s1 _ _)
    (gsem_T_base _ _) (genv_nil _ Gr)) as (n & _ & Hn).
  exists n; exact Hn.
Qed.
