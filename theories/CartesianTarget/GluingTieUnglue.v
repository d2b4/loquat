(** A term's relation to a computation at a Glue type ([gtie], GluingTie.v),
    from its parts where the cofibration holds and its [unglue]
    ([gtie_of_unglue]), the converse of GluingTieGlue.v's [gtie_unglue],
    and at any type a tie moved along the model ([gtie_along]). Read by
    C5's [wglue] (GluingWglueAt.v). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingTieUnglue.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianTarget Require Export GluingTieGlue.
From Loquat.CartesianTarget Require Import GluingAgreeParts NbeSemComplete NbeGlueEval
  Presupposition NbeShiftSumId.
Import ListNotations.

(** * A relation at the closure, at a later context, and a tie along it *)

(** What a closure relates, a type related to it relates at each later context. *)
Lemma cper_rel_later Gamma T A rho delta c c' tau xi Delta : cereg rho -> gty_rel Gamma T A rho delta ->
  cper A rho delta c c' -> ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta ->
  cper (ty_ren xi (ty_dsubst tau T)) (cenv_id Delta) dvar (cren xi (comp_shift tau c)) (cren xi (comp_shift tau c')).
Proof.
  intros Gr Ht P Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun n => n)) as GE.
  pose proof (cereg_shift tau _ Gr) as Gs.
  pose proof (cereg_ren xi _ Gs) as Gx.
  destruct (Ht tau xi Delta Hxi HD) as (l & C).
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ GE Gx C)).
  destruct (cper_shift _ _ _ _ _ tau Gr P) as (k & R1 & D1 & H1).
  pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ Gx GE Gx (cteq_sym _ _ _ _ _ _ _ GE Gx C) C) as Cs.
  destruct (cteq_cumu _ (max k l) _ _ _ _ _ _ (Nat.le_max_r k l) Cs) as (R2 & D2).
  apply (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ Gx Gx D2)).
  exact (teq_rel_ren_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (teq_cumu_max_l _ _ _ _ _ _ _ _ _ D1) D2 Gs Gs Gx Gx
    (fun _ => comp_eq_refl _) (seq_refl _) (fun _ => comp_eq_refl _) (seq_refl _) H1).
Qed.

(** Along one relation in the model: the instance's relation to its closure gives the closure at
    each renaming the tie reads, so no family over every renaming is asked, as [gtie_move] asks. *)
Theorem gtie_along Gamma T A rho delta u c c' : cereg rho ->
  gty_rel Gamma T A rho delta -> cper A rho delta c c' -> gtie Gamma T u c -> gtie Gamma T u c'.
Proof.
  intros Gr Ht P H tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun n => n)) as GE.
  exact (cper_trans _ _ _ _ _ _ GE (H tau xi Delta Hxi HD) (cper_rel_later _ _ _ _ _ _ _ tau xi Delta Gr Ht P Hxi HD)).
Qed.

(** * The tie *)

(** A term of a Glue type is tied to a computation that the closure relates to itself, when
    its parts are where the cofibration holds and its [unglue] is. *)
Theorem gtie_of_unglue Gamma X a' T' f' B' u a T f B rho delta c : cereg rho -> creg c ->
  has_ty [] Gamma u X -> ty_eq [] Gamma X (TGlue a' T' f' B') ->
  entails [a'] (csubst delta a) -> entails [csubst delta a] a' ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
    gtie (dctx s Gamma) (ty_dsubst s (TPi T' (ty_ren S B'))) (tm_dsubst s (fst f'))
      (cfst (ceval f (cenv_shift s rho) (dcomp s delta)))) ->
  gty_rel Gamma X (TGlue a T f B) rho delta -> cper (TGlue a T f B) rho delta c c ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
    gtie (dctx s Gamma) (ty_dsubst s T') (tm_dsubst s u) (comp_shift s c)) ->
  gtie Gamma B' (unglue a' f' u) (cunglue a rho delta (ceval f rho delta) c) ->
  gtie Gamma X u c.
Proof.
  intros Gr Rc Tu EX Ha1 Ha2 Hf RG Pv Ht Hu tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ EX)) as WGl.
  pose proof (ty_eq_later _ _ _ _ _ _ Hxi HD EX) as EXl.
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ EXl)) as WGd.
  pose proof (creg_ren xi _ (creg_shift tau _ Rc)) as Rc2.
  pose proof (cper_at_env_conv _ _ _ _ _ EXl (cper_rel_later _ _ _ _ _ _ _ tau xi Delta Gr RG Pv Hxi HD)) as Pc.
  apply (cper_at_env_conv _ _ _ _ _ (TE_sym _ _ _ _ EXl)).
  cbn [ty_dsubst ty_ren] in WGd, Pc |- *.
  pose proof (cung_tie_cross _ _ _ _ _ _ _ _ _ _ tau xi Delta Gr Rc WGl Ha1 Ha2 Hf Hxi HD Pc) as Q.
  pose proof (Hu tau xi Delta Hxi HD) as U1; cbn [tm_dsubst tm_ren] in U1.
  pose proof (cper_l_ccof _ _ _ _ _ _ GE (creg_unglue _ _ _ _ _ (creg_eval _ _ _ GE) (creg_eval _ _ _ GE))
    (ccof_eval_unglue _ _ _ _ _ GE) U1) as U2.
  pose proof (cper_trans _ _ _ _ _ _ GE U2 (cper_sym _ _ _ _ _ GE Q)) as U3.
  (* The parts, at each later stage where the cofibration holds. *)
  assert (Parts : forall sigma, decide [] (csubst (dcomp sigma dvar) (csubst tau a')) = true ->
    cper (ty_ren xi (ty_dsubst tau T')) (cenv_shift sigma (cenv_id Delta)) (dcomp sigma dvar)
      (comp_shift sigma (ceval (tm_ren xi (tm_dsubst tau u)) (cenv_id Delta) dvar))
      (comp_shift sigma (cren xi (comp_shift tau c)))).
  { intros sigma Hon.
    assert (Ea : entails [] (csubst sigma (csubst tau a'))).
    { apply decide_sound; rewrite <- (CartesianInterval_Conj.Syntax.csubst_ext _ _ _ (dcomp_id_r sigma)); exact Hon. }
    assert (Hs : decide [] (csubst (dcomp (dcomp sigma tau) delta) a) = true)
      by (rewrite <- decide_assoc; rewrite <- (decide_glue_stage tau sigma delta a a' Ha1 Ha2); exact Hon).
    assert (Hx0 : ren_ok xi (dctx dvar (dctx (dcomp sigma tau) Gamma)) (dctx sigma Delta)).
    { rewrite dctx_id; pose proof (ren_ok_dsubst sigma _ _ _ Hxi) as Hk; rewrite dctx_comp in Hk; exact Hk. }
    pose proof (Ht _ Hs dvar xi _ Hx0 (wf_ctx_dsubst sigma _ HD)) as Q0.
    rewrite ty_dsubst_id, tm_dsubst_id in Q0.
    assert (EW : ty_ren xi (ty_dsubst (dcomp sigma tau) T') = ty_dsubst sigma (ty_ren xi (ty_dsubst tau T')))
      by (rewrite ty_dsubst_ren, ty_dsubst_comp; reflexivity).
    assert (Et : tm_ren xi (tm_dsubst (dcomp sigma tau) u) = tm_dsubst sigma (tm_ren xi (tm_dsubst tau u)))
      by (rewrite tm_dsubst_ren, tm_dsubst_comp; reflexivity).
    rewrite EW, Et in Q0.
    pose proof (has_ty_dsubst sigma _ _ _ (has_ty_later _ _ _ _ _ _ Hxi HD (T_conv _ _ _ _ _ Tu EX))) as Hu1.
    cbn [ty_dsubst ty_ren] in Hu1.
    pose proof (T_conv _ _ _ _ _ Hu1 (TE_glue_face _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Hu1) Ea)) as Hu2.
    pose proof (cper_stage_env _ _ _ _ _ HD Hu2 Q0) as P5.
    pose proof (cereg_shift sigma _ GE) as Gx.
    refine (cper_l_eq _ _ _ _ _ _ Gx (creg_shift _ _ (creg_eval _ _ _ GE)) (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ GE)) _).
    refine (cper_r_eq _ _ _ _ _ _ Gx (creg_shift _ _ Rc2) _ P5).
    apply comp_eq_ren; exact (comp_eq_trans _ _ _ (comp_eq_shift_dvar _ (creg_shift _ _ Rc)) (comp_eq_sym _ _ (comp_eq_shift_comp sigma tau c Rc))). }
  destruct (decide [] (csubst dvar (csubst tau a'))) eqn:Ed.
  - (* Where the cofibration holds, the type's instance is its part. *)
    apply (proj2 (cper_glue_on _ _ _ _ _ _ _ _ GE Ed)).
    assert (Hs : decide [] (csubst (dcomp tau delta) a) = true).
    { pose proof (decide_glue_stage tau dvar delta a a' Ha1 Ha2) as Dd.
      rewrite (CartesianInterval_Conj.Syntax.csubst_ext _ _ _ (dcomp_id_l _)), (CartesianInterval_Conj.Syntax.csubst_ext _ _ _ (dcomp_id_l (dcomp tau delta))) in Dd.
      rewrite <- Dd; exact Ed. }
    assert (Hx0 : ren_ok xi (dctx dvar (dctx tau Gamma)) Delta) by (rewrite dctx_id; exact Hxi).
    pose proof (Ht _ Hs dvar xi _ Hx0 HD) as Q0.
    rewrite ty_dsubst_id, tm_dsubst_id in Q0.
    exact (cper_r_eq _ _ _ _ _ _ GE Rc2 (comp_eq_ren _ _ _ (comp_eq_shift_dvar _ (creg_shift _ _ Rc))) Q0).
  - (* Elsewhere, its [unglue] and its parts at later stages. *)
    destruct (cteq_at_env _ _ _ (TE_refl _ _ _ WGd)) as (l & R & D).
    apply (proj2 (cper_glue_off_iff _ _ _ _ _ _ _ _ _ _ GE Ed D)).
    exact (Logic.conj (creg_eval _ _ _ GE) (Logic.conj Rc2 (Logic.conj U3 Parts))).
Qed.

(** * Examples *)

(** At a Glue type whose cofibration is false, the parts ask nothing: a tie follows from the
    [unglue]'s alone. *)
Example gtie_of_unglue_bot Gamma T' f' B' u T f B rho delta c : cereg rho -> creg c ->
  has_ty [] Gamma u (TGlue (ceq d0 d1) T' f' B') -> wf_ty [] Gamma (TGlue (ceq d0 d1) T' f' B') ->
  gty_rel Gamma (TGlue (ceq d0 d1) T' f' B') (TGlue (ceq d0 d1) T f B) rho delta ->
  cper (TGlue (ceq d0 d1) T f B) rho delta c c ->
  gtie Gamma B' (unglue (ceq d0 d1) f' u) (cunglue (ceq d0 d1) rho delta (ceval f rho delta) c) ->
  gtie Gamma (TGlue (ceq d0 d1) T' f' B') u c.
Proof.
  intros Gr Rc Tu WG RG Pv Hu.
  assert (Vac : forall s, decide [] (csubst (dcomp s delta) (ceq d0 d1)) <> true) by (intros s; discriminate).
  refine (gtie_of_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rc Tu (TE_refl _ _ _ WG) _ _ _ RG Pv _ Hu);
    [apply Entailment.E_hyp; now left | apply Entailment.E_hyp; now left | |];
    intros s Hs; destruct (Vac s Hs).
Qed.
