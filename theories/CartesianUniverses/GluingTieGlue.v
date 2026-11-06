(** A Glue type's [unglue] under C4's relation of a term to a computation
    ([gtie], GluingTie.v). Off the cofibration [unglue] reads [vunglue] of its
    argument at any closure (NbeUnglueCross.v), so crossing from the context's
    environment to the closure asks only the equivalence's function related
    where the cofibration holds. A relation there is at that stage's context,
    while the crossing reads the context's environment shifted to that stage:
    here those two environments are related. Part (n4d2) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, by the decisions of 2026-11-05 in
    docs/process/decisions.md on how gluing supplies a type's reading and on
    what a Glue type's parts hold for it.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision FacesCanon StageDecisions.
From Loquat.CartesianUniverses Require Export GluingTieLaws.
From Loquat.CartesianUniverses Require Import ContextLaws DimStability GluingGlueStage Inversion NbeKanGlueUng NbeKanLeftSubst NbeNeApp NbeSemComplete
  NbeSemDsubst NbeSemSigmaRel NbeSimClo NbeSimLevels NbeSubst NbeSubstWk NbePerLeft Presupposition ReadingLaws
  NbeGlueEval NbeRenLaws NbeShiftCodes NbeUnglueCross.
Import ListNotations.

(** * The environment of a context at a later stage *)

Theorem cenv_per_stage s Gamma : wf_ctx [] Gamma -> forall xi,
  cenv_per (dctx s Gamma) dvar (cenv_ctx (dctx s Gamma) xi) (cenv_shift s (cenv_ctx Gamma xi)).
Proof.
  induction Gamma as [| A Gamma IH]; intros HG xi; [exact I |].
  inversion HG as [| ? ? ? HG' HA]; subst.
  set (rho := cenv_ctx (dctx s Gamma) (fun k => xi (S k))).
  set (rho' := cenv_shift s (cenv_ctx Gamma (fun k => xi (S k)))).
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  assert (Gr' : cereg rho') by exact (cereg_shift _ _ (cereg_cenv_ctx _ _)).
  pose proof (IH HG' (fun k => xi (S k))) as E.
  split; [exact E |].
  change (cper (ty_dsubst s A) rho dvar (creflect (ty_dsubst s A) rho dvar (var (xi 0)))
    (comp_shift s (creflect A (cenv_ctx Gamma (fun k => xi (S k))) dvar (var (xi 0))))).
  destruct (csem_of_wf _ _ (wf_ty_dsubst s _ _ HA)) as (_ & l & Hl).
  assert (Ec : csub_per (dctx s Gamma) dvar var rho var rho')
    by exact (csub_per_cenv _ _ _ _ Gr Gr' (fun k => k) E).
  destruct (Hl _ _ _ _ _ (Instances.sat_nil dvar) Gr Gr' Ec) as (R & D); rewrite !ty_subst_id in D.
  assert (D1 : teq l (ty_dsubst s A) rho dvar A rho' (dcomp dvar s) R)
    by exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D Gr Gr') false _ _ _ _ _ _ Gr Gr'
                (cclo_sim_refl _ _ _) (cclo_sim_dsubst_r _ _ _ _)).
  pose proof (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ Gr Gr' D1) (creflect_rel_lvl _ _ _ _ _ _ _ _ (var (xi 0)) Gr Gr' (nterm_var _) D1)) as P.
  refine (cper_r_eq _ _ _ _ _ _ Gr (creg_shift _ _ (cereg_cenv_ctx (A :: Gamma) xi 0)) _ P).
  eapply comp_eq_trans; [| exact (comp_eq_sym _ _ (comp_eq_shift_reflect s A _ dvar (var (xi 0)) (cereg_cenv_ctx _ _)))].
  intros m t; unfold creflect, vreflect; apply req_reflect;
    [intros k u; apply req_refl | apply dcomp_seq; [apply seq_refl | exact (seq_trans _ _ _ (dcomp_id_l _) (seq_sym _ _ (dcomp_id_r _)))]].
Qed.

(** A term of a context at a later stage reads alike in that stage's
    environment and in the context's shifted; so does a type. *)
Lemma cteq_env_stage s Delta Y : wf_ctx [] Delta -> wf_ty [] (dctx s Delta) Y ->
  exists l, cteq l Y (cenv_id (dctx s Delta)) dvar Y (cenv_shift s (cenv_id Delta)) dvar.
Proof.
  intros HD HY; pose proof (cereg_cenv_ctx (dctx s Delta) (fun k => k)) as Gr.
  pose proof (cereg_shift s _ (cereg_cenv_ctx Delta (fun k => k))) as Gr'.
  destruct (csem_of_wf _ _ HY) as (_ & l & Hl).
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil dvar) Gr Gr' (csub_per_cenv _ _ _ _ Gr Gr' (fun k => k) (cenv_per_stage s _ HD _))) as D.
  rewrite !ty_subst_id in D; exists l; exact D.
Qed.

Lemma cper_env_stage s Delta t Y : wf_ctx [] Delta -> has_ty [] (dctx s Delta) t Y ->
  cper Y (cenv_id (dctx s Delta)) dvar (ceval t (cenv_id (dctx s Delta)) dvar)
    (ceval t (cenv_shift s (cenv_id Delta)) dvar).
Proof.
  intros HD Ht; pose proof (cereg_cenv_ctx (dctx s Delta) (fun k => k)) as Gr.
  pose proof (cereg_shift s _ (cereg_cenv_ctx Delta (fun k => k))) as Gr'.
  pose proof (proj2 (csem_of_has _ _ _ Ht) _ _ _ _ _ (Instances.sat_nil dvar) Gr Gr'
    (csub_per_cenv _ _ _ _ Gr Gr' (fun k => k) (cenv_per_stage s _ HD _))) as P.
  rewrite ty_subst_id, !tm_subst_id in P; exact P.
Qed.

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
  pose proof (cereg_cenv_ctx (dctx sigma Delta) (fun k => k)) as Gr.
  pose proof (cereg_shift sigma _ (cereg_cenv_ctx Delta (fun k => k))) as Gx.
  destruct (cteq_env_stage sigma Delta _ HD (has_ty_wf_ty _ _ _ _ Ht)) as (l & R & D).
  pose proof (cper_trans _ _ _ _ _ _ Gr (cper_sym _ _ _ _ _ Gr (cper_env_stage _ _ _ _ HD Ht)) P) as P1.
  pose proof (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ Gx Gr (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ Gr) (cereg_mono _ Gx))))
    (proj1 (cper_iff _ _ _ _ _ _ _ _ _ _ Gr Gx D) P1)) as P2.
  pose proof (proj1 (cper_ty_dsubst _ _ _ _ _ _ Gx) P2) as P3.
  assert (Sd : seq (dcomp dvar sigma) (dcomp sigma dvar))
    by exact (seq_trans _ _ _ (dcomp_id_l _) (seq_sym _ _ (dcomp_id_r _))).
  pose proof (cper_reg _ _ _ _ _ Hx) as (Rx & Rx').
  assert (RE : creg (ceval (fst f1) (cenv_shift sigma (cenv_id Delta)) (dcomp dvar sigma))) by exact (creg_eval _ _ _ Gx).
  pose proof (proj2 (cper_reg _ _ _ _ _ P3)) as Rg.
  pose proof (cper_csim_r _ _ _ _ _ _ _ Gx RE Rg (csim_dsubst_at sigma (fst f1) _ dvar) (csim_refl g) P3) as P4.
  pose proof (cper_eenv _ _ _ _ _ _ _ Gx Gx (ceenv_refl _) Sd P4) as P5a.
  pose proof (cper_l_eq _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx) (comp_eq_eval (fst f1) _ _ _ _ (ceenv_refl _) Sd) P5a) as P5.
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
  destruct (wf_glue_inv _ _ _ _ _ _ WGd) as (WB1 & _ & Hf1).
  pose proof (cereg_ren xi _ (cereg_shift tau _ Gr)) as GE'.
  pose proof (creg_ren xi _ (creg_shift tau _ Rc)) as Rc2.
  cbn [tm_dsubst tm_ren].
  set (a1 := csubst tau a') in *; set (T1 := ty_ren xi (ty_dsubst tau T')) in *;
    set (B1 := ty_ren xi (ty_dsubst tau B')) in *; set (f1 := tm_ren xi (tm_dsubst tau f')) in *;
    set (u1 := tm_ren xi (tm_dsubst tau u)) in *; set (E := cenv_ctx Delta (fun k => k)) in *;
    set (E' := cenv_ren xi (cenv_shift tau rho)) in *; set (D' := dcomp tau delta) in *;
    set (c2 := cren xi (comp_shift tau c)) in *.
  (* The cofibrations agree at every later stage. *)
  assert (Dd : forall sigma, decide [] (csubst (dcomp sigma dvar) a1) = decide [] (csubst (dcomp sigma D') a)).
  { intros sigma.
    pose proof (entails1_csubst (dcomp sigma tau) _ _ Ha1) as E1; pose proof (entails1_csubst (dcomp sigma tau) _ _ Ha2) as E2.
    rewrite (csubst_seq _ _ _ (dcomp_id_r sigma)); unfold D'; rewrite <- (csubst_seq _ _ a (dcomp_assoc sigma tau delta)).
    unfold a1; rewrite csubst_comp; rewrite csubst_comp in E1, E2; exact (decide_agree _ _ E1 E2). }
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
  (* One closure: the [unglue]s of the two sides. *)
  assert (Q2 : cper B1 E dvar (cunglue a1 E dvar (ceval f1 E dvar) (ceval u1 E dvar)) (cunglue a1 E dvar (ceval f1 E dvar) c2)).
  { pose proof P as (l0 & R0 & D0 & _).
    refine (cper_cung_rel l0 _ _ _ _ _ _ _ _ _ _ _ _ _ GE GE (ex_intro _ R0 D0) eq_refl _ P).
    intros Hon; rewrite csubst_id in Hon.
    exact (csem_at_env _ _ _ _ (Typing.E_refl _ _ _ _ (has_ty_cof_cut _ _ _ _ _ (decide_sound _ _ Hon) Hf1))). }
  pose proof (cper_trans _ _ _ _ _ _ GE (cper_sym _ _ _ _ _ GE Q2) Q2) as Q3.
  pose proof (cper_trans _ _ _ _ _ _ GE (cper_sym _ _ _ _ _ GE P) P) as Pc.
  destruct (cteq_at_env _ _ _ (TE_refl _ _ _ WB1)) as (l & BB).
  pose proof (cper_cung_glue_l l a1 f1 a f T1 B1 E dvar E' D' GE GE' BB Dd FF c2 Rc2
    (fun s Hs => proj1 (cper_glue_on _ _ _ _ _ _ _ _ (cereg_shift s _ GE) Hs) (cper_shift _ _ _ _ _ s GE Pc)) Q3) as Q4.
  pose proof (cper_trans _ _ _ _ _ _ GE Q2 (cper_sym _ _ _ _ _ GE Q4)) as Q5.
  refine (cper_l_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ GE)) _).
  refine (cper_r_eq _ _ _ _ _ _ GE (creg_ren _ _ (creg_shift _ _ (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) Rc))) _ Q5).
  refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_ren xi _ _ (comp_eq_unglue_shift _ _ _ _ _ _ Gr Rc)) _)).
  exact (comp_eq_ren_unglue _ _ _ _ _ _).
Qed.

(** * Examples *)

(** A closed type reads alike in both environments of the empty context. *)
Example cteq_env_stage_bool s :
  exists l, cteq l TBool (cenv_id (dctx s [])) dvar TBool (cenv_shift s (cenv_id [])) dvar.
Proof. exact (cteq_env_stage s [] TBool (C_nil _) (W_bool _ _ (C_nil _))). Qed.
