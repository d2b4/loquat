(** A Glue type's [unglue] under C4's relation of a term to a computation
    ([gtie], GluingTie.v). Off the cofibration [unglue] reads [vunglue] of its
    argument at any closure (NbeUnglueCross.v), so crossing from the context's
    environment to the closure asks only the equivalence's function related
    where the cofibration holds, which reads GluingEnvStage.v's relation between a
    stage's context and the context's environment shifted to that stage. Part (n4d2)
    of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, by the decisions of 2026-11-05 in
    docs/process/decisions.md on how gluing supplies a type's reading and on
    what a Glue type's parts hold for it.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon.
From Loquat.CartesianUniverses Require Export GluingEnvStage.
From Loquat.CartesianUniverses Require Import GluingGlueStage NbeNeApp NbeSemComplete Presupposition NbeGlueEval NbeRenLaws.
Import ListNotations.

(** * The function of an equivalence at a later stage *)

Lemma cper_fun_stage sigma Delta T1 B1 f1 g x x' : wf_ctx [] Delta ->
  has_ty [] (dctx sigma Delta) (tm_dsubst sigma (fst f1)) (ty_dsubst sigma (TPi T1 (ty_ren S B1))) ->
  cper (ty_dsubst sigma (TPi T1 (ty_ren S B1))) (cenv_id (dctx sigma Delta)) dvar
    (ceval (tm_dsubst sigma (fst f1)) (cenv_id (dctx sigma Delta)) dvar) g ->
  cper T1 (cenv_shift sigma (cenv_id Delta)) (dcomp sigma dvar) x x' ->
  cper B1 (cenv_shift sigma (cenv_id Delta)) (dcomp sigma dvar)
    (capp (cfst (ceval f1 (cenv_shift sigma (cenv_id Delta)) (dcomp sigma dvar))) x) (capp g x').
Proof.
  intros HD Ht P Hx.
  pose proof (cereg_shift sigma _ (cereg_cenv_ctx Delta (fun k => k))) as Gx.
  pose proof (cper_stage_env _ _ _ _ _ HD Ht P) as P5.
  pose proof (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  pose proof (cper_l_ccof _ _ _ _ _ _ Gx (creg_fst _ (creg_eval _ _ _ Gx)) (ccof_eval_fst _ _ _ Gx) P5) as P6.
  exact (proj1 (cper_ty_ren B1 S _ _ _ _ (cereg_ccons _ _ Rx Gx)) (cper_pi_app _ _ _ _ _ _ _ _ Gx P6 Hx)).
Qed.

(** * [unglue] *)

(** The function of a Glue type's equivalence is typed where its cofibration
    holds. *)
Lemma glue_fun_typed tau xi sigma Gamma Delta a' T' f' B' : ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta ->
  wf_ty [] Gamma (TGlue a' T' f' B') -> entails [] (csubst sigma (csubst tau a')) ->
  has_ty [] (dctx sigma Delta) (tm_dsubst sigma (fst (tm_ren xi (tm_dsubst tau f'))))
    (ty_dsubst sigma (TPi (ty_ren xi (ty_dsubst tau T')) (ty_ren S (ty_ren xi (ty_dsubst tau B'))))).
Proof.
  intros Hxi HD HG Ha.
  destruct (wf_glue_inv _ _ _ _ _ _ HG) as (_ & _ & Hf).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hf (dcomp sigma tau)) as H2; cbn [map] in H2.
  assert (Ea : entails [] (csubst (dcomp sigma tau) a')) by (unfold dcomp; rewrite <- csubst_comp; exact Ha).
  pose proof (has_ty_cof_cut _ _ _ _ _ Ea H2) as H3.
  pose proof (ren_ok_dsubst sigma _ _ _ Hxi) as Hx; rewrite dctx_comp in Hx.
  pose proof (has_ty_ren _ _ _ _ _ _ Hx (wf_ctx_dsubst sigma _ HD) H3) as H4.
  rewrite ty_dsubst_equiv, ty_ren_equiv in H4.
  pose proof (T_fst _ _ _ _ _ H4) as H5.
  cbn [ty_dsubst tm_dsubst].
  rewrite !ty_dsubst_ren, !tm_dsubst_ren, !ty_dsubst_comp, !tm_dsubst_comp.
  exact H5.
Qed.

(** The relation of an equivalence to its closure's, read at its function: the first
    part of a Σ type, whose type is related to the closure's first part. *)
Lemma gequiv_tie_fun T f B rho delta Gamma T' B' f' : cereg rho -> wf_ty [] Gamma (equiv T' B') ->
  gequiv_tie T f B rho delta Gamma (equiv T' B') f' ->
  gfun_tie T f B rho delta Gamma (TPi T' (ty_ren S B')) (fst f').
Proof.
  intros Gr WX (Hr & Hy); split.
  - intros tau xi Delta Hxi HD; destruct (Hr tau xi Delta Hxi HD) as (k & C); exists k.
    rewrite ty_dsubst_equiv, ty_ren_equiv in C.
    rewrite ty_dsubst_fun, ty_ren_fun.
    exact (proj1 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx Delta (fun k => k))
      (cereg_ren _ _ (cereg_shift _ _ Gr)) C)).
  - exact (gtie_fst _ _ _ _ _ _ (TE_refl _ _ _ WX) (creg_eval _ _ _ Gr) Hy).
Qed.

(** So at a stage where a Glue type's cofibration holds, from its parts. *)
Lemma gglue_parts_fun a T f B rho delta PB PT EF Gamma a' T' f' B' s : cereg rho ->
  wf_ty [] Gamma (TGlue a' T' f' B') -> gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' ->
  decide [] (csubst (dcomp s delta) a) = true ->
  gfun_tie T f B (cenv_shift s rho) (dcomp s delta) (dctx s Gamma)
    (ty_dsubst s (TPi T' (ty_ren S B'))) (tm_dsubst s (fst f')).
Proof.
  intros Gr WG (H1 & H2 & _ & H4) Hs.
  destruct (H4 s Hs) as (_ & _ & Ht & _).
  pose proof (entails_at_stage _ _ _ _ H1 H2 Hs) as Ea.
  destruct (wf_glue_inv _ _ _ _ _ _ WG) as (_ & _ & Hf).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hf s) as Hfs; cbn [map] in Hfs.
  pose proof (has_ty_wf_ty _ _ _ _ (has_ty_cof_cut _ _ _ _ _ Ea Hfs)) as WX.
  rewrite ty_dsubst_equiv in Ht, WX; rewrite ty_dsubst_fun; cbn [tm_dsubst].
  exact (gequiv_tie_fun _ _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) WX Ht).
Qed.

(** A Glue type's cofibration and its closure's hold at the same later stages. *)
Lemma decide_glue_stage tau sigma delta a a' : entails [a'] (csubst delta a) -> entails [csubst delta a] a' ->
  decide [] (csubst (dcomp sigma dvar) (csubst tau a')) = decide [] (csubst (dcomp sigma (dcomp tau delta)) a).
Proof.
  intros Ha1 Ha2.
  pose proof (entails1_csubst (dcomp sigma tau) _ _ Ha1) as E1; pose proof (entails1_csubst (dcomp sigma tau) _ _ Ha2) as E2.
  rewrite (csubst_seq _ _ _ (dcomp_id_r sigma)); rewrite <- (csubst_seq _ _ a (dcomp_assoc sigma tau delta)).
  rewrite csubst_comp; rewrite csubst_comp in E1, E2; exact (decide_agree _ _ E1 E2).
Qed.

(** [unglue] in a context's environment respects the relation at a Glue type. *)
Lemma cung_at_env a1 T1 f1 B1 Delta x y : wf_ty [] Delta (TGlue a1 T1 f1 B1) ->
  cper (TGlue a1 T1 f1 B1) (cenv_id Delta) dvar x y ->
  cper B1 (cenv_id Delta) dvar (cunglue a1 (cenv_id Delta) dvar (ceval f1 (cenv_id Delta) dvar) x)
    (cunglue a1 (cenv_id Delta) dvar (ceval f1 (cenv_id Delta) dvar) y).
Proof.
  intros WGd P.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  destruct (wf_glue_inv _ _ _ _ _ _ WGd) as (_ & _ & Hf1).
  pose proof P as (l0 & R0 & D0 & _).
  refine (cper_cung_rel l0 _ _ _ _ _ _ _ _ _ _ _ _ _ GE GE (ex_intro _ R0 D0) eq_refl _ P).
  intros Hon; rewrite csubst_id in Hon.
  exact (csem_at_env _ _ _ _ (Typing.E_refl _ _ _ _ (has_ty_cof_cut _ _ _ _ _ (decide_sound _ _ Hon) Hf1))).
Qed.

(** The [unglue] by a Glue type's equivalence and the [unglue] by its closure's agree at a
    computation that the type relates to itself, in a later context's environment. *)
Lemma cung_tie_cross Gamma a' T' f' B' a f rho delta c tau xi Delta : cereg rho -> creg c ->
  wf_ty [] Gamma (TGlue a' T' f' B') ->
  entails [a'] (csubst delta a) -> entails [csubst delta a] a' ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
    gtie (dctx s Gamma) (ty_dsubst s (TPi T' (ty_ren S B'))) (tm_dsubst s (fst f'))
      (cfst (ceval f (cenv_shift s rho) (dcomp s delta)))) ->
  ren_ok xi (dctx tau Gamma) Delta -> wf_ctx [] Delta ->
  cper (TGlue (csubst tau a') (ty_ren xi (ty_dsubst tau T')) (tm_ren xi (tm_dsubst tau f')) (ty_ren xi (ty_dsubst tau B')))
    (cenv_id Delta) dvar (cren xi (comp_shift tau c)) (cren xi (comp_shift tau c)) ->
  cper (ty_ren xi (ty_dsubst tau B')) (cenv_id Delta) dvar
    (cunglue (csubst tau a') (cenv_id Delta) dvar (ceval (tm_ren xi (tm_dsubst tau f')) (cenv_id Delta) dvar)
       (cren xi (comp_shift tau c)))
    (cren xi (comp_shift tau (cunglue a rho delta (ceval f rho delta) c))).
Proof.
  intros Gr Rc WGl Ha1 Ha2 Hf Hxi HD Pc.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  pose proof (ty_eq_later _ _ _ _ _ _ Hxi HD (TE_refl _ _ _ WGl)) as EXl.
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ EXl)) as WGd.
  cbn [ty_dsubst ty_ren] in WGd.
  destruct (wf_glue_inv _ _ _ _ _ _ WGd) as (WB1 & _ & Hf1).
  pose proof (cereg_ren xi _ (cereg_shift tau _ Gr)) as GE'.
  pose proof (creg_ren xi _ (creg_shift tau _ Rc)) as Rc2.
  pose proof (cung_at_env _ _ _ _ _ _ _ WGd Pc) as Q3.
  set (a1 := csubst tau a') in *; set (T1 := ty_ren xi (ty_dsubst tau T')) in *;
    set (B1 := ty_ren xi (ty_dsubst tau B')) in *; set (f1 := tm_ren xi (tm_dsubst tau f')) in *;
    set (E := cenv_ctx Delta (fun k => k)) in *;
    set (E' := cenv_ren xi (cenv_shift tau rho)) in *; set (D' := dcomp tau delta) in *;
    set (c2 := cren xi (comp_shift tau c)) in *.
  pose proof (fun sigma => decide_glue_stage tau sigma delta a a' Ha1 Ha2) as Dd.
  (* The functions, where the cofibration holds. *)
  assert (FF : forall sigma, decide [] (csubst (dcomp sigma dvar) a1) = true -> forall x x',
     cper T1 (cenv_shift sigma E) (dcomp sigma dvar) x x' ->
     cper B1 (cenv_shift sigma E) (dcomp sigma dvar)
       (capp (cfst (ceval f1 (cenv_shift sigma E) (dcomp sigma dvar))) x)
       (capp (cfst (ceval f (cenv_shift sigma E') (dcomp sigma D'))) x')).
  { intros sigma Hon x x' Hx.
    assert (Hs : decide [] (csubst (dcomp (dcomp sigma tau) delta) a) = true)
      by (apply decide_comp_on; exact (eq_trans (eq_sym (Dd sigma)) Hon)).
    assert (Ea : entails [] (csubst sigma a1)).
    { apply decide_sound; rewrite <- (csubst_seq _ _ _ (dcomp_id_r sigma)); exact Hon. }
    pose proof (glue_fun_typed tau xi sigma Gamma Delta a' T' f' B' Hxi HD WGl Ea) as Ft.
    assert (Hx0 : ren_ok xi (dctx dvar (dctx (dcomp sigma tau) Gamma)) (dctx sigma Delta)).
    { rewrite dctx_id; pose proof (ren_ok_dsubst sigma _ _ _ Hxi) as Hk; rewrite dctx_comp in Hk; exact Hk. }
    pose proof (Hf _ Hs dvar xi _ Hx0 (wf_ctx_dsubst sigma _ HD)) as Q.
    rewrite ty_dsubst_id, tm_dsubst_id in Q.
    assert (EW : ty_ren xi (ty_dsubst (dcomp sigma tau) (TPi T' (ty_ren S B'))) = ty_dsubst sigma (TPi T1 (ty_ren S B1))).
    { unfold T1, B1; cbn [ty_dsubst ty_ren]; rewrite !ty_dsubst_ren, !ty_ren_comp, !ty_dsubst_comp.
      f_equal; rewrite !ty_dsubst_ren, ty_ren_comp; apply ty_ren_ext; reflexivity. }
    assert (Et : tm_ren xi (tm_dsubst (dcomp sigma tau) (fst f')) = tm_dsubst sigma (fst f1)).
    { unfold f1; cbn [tm_dsubst tm_ren]; rewrite tm_dsubst_ren, tm_dsubst_comp; reflexivity. }
    rewrite EW, Et in Q.
    pose proof (cper_fun_stage _ _ _ _ _ _ _ _ HD Ft Q Hx) as P0.
    pose proof (cereg_shift sigma _ GE) as Gs.
    refine (cper_r_eq _ _ _ _ _ _ Gs (creg_app _ _ (creg_fst _ (creg_eval _ _ _ (cereg_shift _ _ GE'))) (proj2 (cper_reg _ _ _ _ _ Hx))) _ P0).
    apply comp_eq_app; [| apply comp_eq_refl].
    refine (comp_eq_trans _ _ _ (comp_eq_ren xi _ _ (comp_eq_shift_dvar _ (creg_fst _ (creg_eval _ _ _ (cereg_shift _ _ Gr))))) _).
    refine (comp_eq_trans _ _ _ (comp_eq_ren_fst _ _) (comp_eq_fst _ _ _)).
    refine (comp_eq_trans _ _ _ (comp_eq_ren_eval _ _ _ _) _).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_ren_shift xi sigma tau rho Gr) (dcomp_assoc _ _ _)). }
  destruct (cteq_at_env _ _ _ (TE_refl _ _ _ WB1)) as (l & BB).
  pose proof (cper_cung_glue_l l a1 f1 a f T1 B1 E dvar E' D' GE GE' BB Dd FF c2 Rc2
    (fun s Hs => proj1 (cper_glue_on _ _ _ _ _ _ _ _ (cereg_shift s _ GE) Hs) (cper_shift _ _ _ _ _ s GE Pc)) Q3) as Q4.
  refine (cper_r_eq _ _ _ _ _ _ GE (creg_ren _ _ (creg_shift _ _ (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) Rc))) _
    (cper_sym _ _ _ _ _ GE Q4)).
  refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_ren xi _ _ (comp_eq_unglue_shift _ _ _ _ _ _ Gr Rc)) _)).
  exact (comp_eq_ren_unglue _ _ _ _ _ _).
Qed.

Theorem gtie_unglue Gamma X a' T' f' B' u a f rho delta c : cereg rho -> creg c ->
  ty_eq [] Gamma X (TGlue a' T' f' B') ->
  entails [a'] (csubst delta a) -> entails [csubst delta a] a' ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
    gtie (dctx s Gamma) (ty_dsubst s (TPi T' (ty_ren S B'))) (tm_dsubst s (fst f'))
      (cfst (ceval f (cenv_shift s rho) (dcomp s delta)))) ->
  gtie Gamma X u c ->
  gtie Gamma B' (unglue a' f' u) (cunglue a rho delta (ceval f rho delta) c).
Proof.
  intros Gr Rc EX Ha1 Ha2 Hf H tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ EX)) as WGl.
  pose proof (ty_eq_later _ _ _ _ _ _ Hxi HD EX) as EXl.
  pose proof (cper_at_env_conv _ _ _ _ _ EXl (H tau xi Delta Hxi HD)) as P.
  pose proof (proj2 (ty_eq_wf_ty _ _ _ _ EXl)) as WGd.
  cbn [ty_dsubst ty_ren] in P, WGd.
  pose proof (cung_tie_cross _ _ _ _ _ _ _ _ _ _ tau xi Delta Gr Rc WGl Ha1 Ha2 Hf Hxi HD
    (cper_trans _ _ _ _ _ _ GE (cper_sym _ _ _ _ _ GE P) P)) as Q.
  cbn [tm_dsubst tm_ren].
  refine (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ GE)) _).
  exact (cper_trans _ _ _ _ _ _ GE (cung_at_env _ _ _ _ _ _ _ WGd P) Q).
Qed.

(** * Examples *)

(** A cofibration of the closure's own instance reads alike at both stages. *)
Example decide_glue_stage_true tau sigma delta a : decide [] (csubst (dcomp sigma dvar) (csubst tau (csubst delta a))) =
  decide [] (csubst (dcomp sigma (dcomp tau delta)) a).
Proof.
  apply decide_glue_stage; apply Entailment.E_hyp; now left.
Qed.
