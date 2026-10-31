(** The Kan property of C3's gluing relation at one environment
    (GluingComAtLine.v's [glued_com_at]) at Π lines, from the property
    at the domain renamed past a variable, at its filler's line and at
    the family at each term: a composition at a Π type is glued to its
    value when the [λ] of [com_pi] is, and at each stage, renaming and
    glued argument its body is a composition in the family at the
    filler of the argument's coercion (GluingComAtCoe.v), whose tube
    and base are the tube and the base applied, glued by the clause of
    the gluing relation at Π, and whose line is glued by GluingSubstOrder.v's
    [glued_ty_sub] at the closure-level filler. Part (d6d4b3c3b) of
    C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C3's GluingComPi.v, whose
    [glued_com_pi] and [glued_com_rule_pi] prove the rule at a Π line
    in the glued judgments, here at the level of values, as
    GluingComAtSigma.v does for Σ lines, for the Kan operation of Π
    types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.9 (Π types, pp. 445–446, their Kan operation p. 446).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtCoe,
    CartesianCircle.GluingPiSigma, CartesianCircle.GluingTypeParts,
    CartesianCircle.GluingRenaming, CartesianCircle.GluingSubstOrder,
    CartesianCircle.SubstOrderLaws, CartesianCircle.GluingTypes,
    CartesianCircle.ComPiSigmaSteps, CartesianCircle.FillTyping,
    CartesianCircle.KanTyping, CartesianCircle.Functionality,
    CartesianCircle.Induction, CartesianCircle.EvalStage,
    CartesianCircle.EvalStageExt, CartesianCircle.EvalSimilar,
    CartesianCircle.EvalRen, CartesianCircle.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingComAtCoe.
From Loquat.CartesianCircle Require Import GluingPiSigma GluingTypeParts GluingRenaming GluingSubstOrder
  SubstOrderLaws GluingTypes ComPiSigmaSteps FillTyping KanTyping Functionality Induction EvalStage
  EvalStageExt EvalSimilar EvalRen Presupposition.
Import ListNotations.

(** * Application at a stage and a renaming *)

(** A glued function at a Π type, at a stage [σ] of its context and
    renamed into [Δ'], applied to a glued argument. *)
Lemma glued_app_at s1 s2 Delta T1 T2 u v sigma xi Delta' a y m :
  glued (SPi s1 s2) Delta (TPi T1 T2) u v -> ren_ok xi (dctx sigma Delta) Delta' -> wf_ctx [] Delta' ->
  vrel y y -> glued s1 Delta' (ty_ren xi (ty_dsubst sigma T1)) a y ->
  glued s2 Delta' (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst sigma T2)))
    (app (tm_ren xi (tm_dsubst sigma u)) a) (fun tau => vapp m (rd_ren xi (v (dcomp tau sigma))) (vshift tau y)).
Proof.
  intros Hv Hxi HD Hy Ha tau.
  pose proof (glued_ren xi _ _ _ _ _ _ Hxi HD (glued_dsubst sigma _ _ _ _ _ Hv) tau) as G.
  pose proof (glued_dsubst tau _ _ _ _ _ Ha) as Ga.
  cbn [ty_dsubst ty_ren] in G.
  pose proof (rglued_app _ _ _ _ _ _ _ _ _ m G (vrel_shift _ _ _ _ Hy (seq_refl _)) Ga) as R.
  rewrite ty_dsubst_subst1; cbn [tm_dsubst]; exact R.
Qed.

(** The base of the composition under the [λ] of [com_pi]: the base,
    at a stage and renamed, applied to a glued argument, is glued to
    the value of the base weakened past the argument and applied. *)
Lemma glued_pi_base_at s1 s2 Delta T1 T2 b B rho delta sigma xi Delta' a U x m :
  erel rho rho -> glued (SPi s1 s2) Delta (TPi T1 T2) b (eval m B rho delta) ->
  ren_ok xi (dctx sigma Delta) Delta' -> wf_ctx [] Delta' -> vrel x x ->
  glued s1 Delta' (ty_ren xi (ty_dsubst sigma T1)) a
    (eval m U (econs x (renv xi (venv sigma rho))) (dcomp sigma delta)) ->
  glued s2 Delta' (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst sigma T2))) (app (tm_ren xi (tm_dsubst sigma b)) a)
    (eval (S m) (app (tm_ren S B) U) (econs x (renv xi (venv sigma rho))) (dcomp sigma delta)).
Proof.
  intros Rr Hb Hxi HD Hx Ha.
  set (E := econs x (renv xi (venv sigma rho))).
  assert (RE : erel E E)
    by (apply erel_econs; [exact Hx | apply erel_renv, erel_venv; [exact Rr | apply seq_refl]]).
  pose proof (glued_app_at _ _ _ _ _ _ _ sigma _ _ _ _ m Hb Hxi HD (eval_reg _ _ _ _ RE) Ha) as G.
  intros tau; specialize (G tau); cbn beta in G.
  change (eval (S m) (app (tm_ren S B) U) E (dcomp sigma delta) tau)
    with (vapp m (eval m (tm_ren S B) E (dcomp sigma delta) tau) (vshift tau (eval m U E (dcomp sigma delta)))).
  apply (proj2 (rglued_sim _ _ _ _ _ _ (proj1 (proj2 (proj2 (eval_sim m))) _ _ _ _
    (eval_ren_sim m B S E _ tau) (vsim_refl _)))).
  refine (rglued_req _ _ _ _ _ _ (req_vapp _ _ _ _ _) G).
  eapply req_trans; [apply req_sym, eval_vren |].
  apply req_ren, rrel_req, rrel_sym, (eval_nat m B rho delta sigma Rr tau tau (seq_refl _)).
Qed.

(** The tube of the composition under the [λ] of [com_pi]: the tube,
    at a stage and renamed, applied to a glued argument at each stage
    of the line's context where the cofibration holds. *)
Lemma glued_pi_tube_at s1 s2 Delta A1' B1' c t T rho delta sigma xi Delta' a U x :
  erel rho rho -> vrel x x -> ren_ok xi (dctx sigma Delta) Delta' -> wf_ctx [] Delta' ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued (SPi s1 s2) (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (TPi A1' B1')) (tm_dsubst tau t)
       (eval m T (venv dshift rho) (dup delta) tau)) ->
  (forall m, glued s1 (dshift_ctx Delta') (ty_ren xi (ty_dsubst (dup sigma) A1')) a
     (eval m U (venv dshift (econs x (renv xi (venv sigma rho)))) (dup (dcomp sigma delta)))) ->
  forall m tau, entails [] (csubst tau (cshift (csubst (dcomp sigma delta) c))) ->
  rglued s2 (dctx tau (dshift_ctx Delta'))
    (ty_dsubst tau (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst (dup sigma) B1'))))
    (tm_dsubst tau (app (tm_ren xi (tm_dsubst (dup sigma) t)) a))
    (eval m (app (tm_ren S T) U) (venv dshift (econs x (renv xi (venv sigma rho)))) (dup (dcomp sigma delta)) tau).
Proof.
  intros Rr Hx Hxi HD Ht Ha.
  set (E := venv dshift (econs x (renv xi (venv sigma rho)))).
  assert (RE : erel E E)
    by (apply erel_venv; [apply erel_econs; [exact Hx | apply erel_renv, erel_venv; [exact Rr | apply seq_refl]]
       | apply seq_refl]).
  assert (HS : forall m tau, entails [] (csubst tau (cshift (csubst (dcomp sigma delta) c))) ->
    rglued s2 (dctx tau (dshift_ctx Delta'))
      (ty_dsubst tau (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst (dup sigma) B1'))))
      (tm_dsubst tau (app (tm_ren xi (tm_dsubst (dup sigma) t)) a))
      (eval (S m) (app (tm_ren S T) U) E (dup (dcomp sigma delta)) tau)).
  { intros m tau Hc.
    pose proof (tube_restage _ _ _ _ _ _ _ _ Rr Ht m sigma tau Hc) as G0.
    pose proof (rglued_ren _ _ _ _ _ _ _ (ren_ok_dsubst tau _ _ _ (ren_ok_dshift _ _ _ Hxi))
      (wf_ctx_dsubst tau _ (wf_ctx_dshift _ _ HD)) G0) as G1.
    cbn [ty_dsubst ty_ren] in G1.
    pose proof (glued_dsubst tau _ _ _ _ _ (Ha m)) as Ga; rewrite ty_dsubst_ren in Ga.
    pose proof (rglued_app _ _ _ _ _ _ _ _ _ m G1 (vrel_shift _ _ _ _ (eval_reg _ _ _ _ RE) (seq_refl _)) Ga) as R.
    rewrite ty_dsubst_subst1, ty_dsubst_ren; cbn [tm_dsubst]; rewrite tm_dsubst_ren.
    change (eval (S m) (app (tm_ren S T) U) E (dup (dcomp sigma delta)) tau)
      with (vapp m (eval m (tm_ren S T) E (dup (dcomp sigma delta)) tau)
              (vshift tau (eval m U E (dup (dcomp sigma delta))))).
    apply (proj2 (rglued_sim _ _ _ _ _ _ (proj1 (proj2 (proj2 (eval_sim m))) _ _ _ _
      (eval_ren_sim m T S E _ tau) (vsim_refl _)))).
    refine (rglued_req _ _ _ _ _ _ (req_vapp _ _ _ _ _) R).
    apply req_sym, eval_vren. }
  intros [| m] tau Hc; [| exact (HS m tau Hc)].
  refine (rglued_le _ _ _ _ _ _ _ (HS 0 tau Hc)); cbn; easy.
Qed.

(** The family of a glued Π line, at a stage and renamed, at a term
    glued to the closure-level filler [F] at every fuel: the line of
    the composition under the [λ] of [com_pi]. *)
Lemma glued_pi_fam_at s1 s2 Delta A1' B1' A1 B1 rho delta sigma xi Delta' x a F :
  erel rho rho -> vrel x x ->
  glued_ty (SPi s1 s2) (dshift_ctx Delta) (TPi A1' B1') (TPi A1 B1) (venv dshift rho) (dup delta) ->
  ren_ok xi (dctx sigma Delta) Delta' -> wf_ctx [] Delta' ->
  (forall m, glued s1 (dshift_ctx Delta') (ty_ren xi (ty_dsubst (dup sigma) A1')) a
     (eval m F (venv dshift (econs x (renv xi (venv sigma rho)))) (dup (dcomp sigma delta)))) ->
  glued_ty s2 (dshift_ctx Delta') (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst (dup sigma) B1')))
    (ty_subst (scons F (fun n => var (S n))) B1) (venv dshift (econs x (renv xi (venv sigma rho))))
    (dup (dcomp sigma delta)).
Proof.
  intros Rr Hx GL Hxi HD Ha.
  set (E := venv dshift (econs x (renv xi (venv sigma rho)))); set (D := dup (dcomp sigma delta)).
  assert (RE : erel E E)
    by (apply erel_venv; [apply erel_econs; [exact Hx | apply erel_renv, erel_venv; [exact Rr | apply seq_refl]]
       | apply seq_refl]).
  rewrite <- (ty_dsubst_id B1) at 1.
  apply glued_ty_sub with (delta' := D); [exact RE | apply dcomp_id_r |].
  exists 0; intros m _; exists (econs (eval m F E D) (fun n => E (S n))); split.
  - apply env_sub_scons; [intros j tau Hj; apply rsub_of_rle, eval_le; [exact Hj | apply env_le_refl] |].
    intros k j tau _; destruct (eval_var_cases j (S k) E D tau) as [-> | ->]; [apply rsub_bot | apply rsub_refl].
  - pose proof (glued_ty_dsubst (dup sigma) _ _ _ _ _ _ GL) as G0.
    replace (dctx (dup sigma) (dshift_ctx Delta)) with (dshift_ctx (dctx sigma Delta)) in G0
      by (rewrite <- (dctx_dshift Delta), <- (dctx_dshift (dctx sigma Delta)), !dctx_comp;
          apply dctx_ext; intros i; deq).
    change (ty_dsubst (dup sigma) (TPi A1' B1'))
      with (TPi (ty_dsubst (dup sigma) A1') (ty_dsubst (dup sigma) B1')) in G0.
    pose proof (glued_ty_fam true _ _ _ _ _ _ _ _ _ _ _ _ _ G0 (ren_ok_dshift _ _ _ Hxi) (wf_ctx_dshift _ _ HD)
      (eval_reg _ _ _ _ RE) (Ha m)) as G1.
    refine (glued_ty_ext _ _ _ _ _ _ _ _ G1 _ _ _).
    + apply erel_econs; [exact (eval_reg _ _ _ _ RE) | intros k; exact (RE (S k))].
    + apply env_req_of_erel; intros [| k] s s' Hs; [exact (eval_reg _ _ _ _ RE _ _ Hs) |].
      apply rrel_ren, Rr; intros i; unfold dcomp; cbn; unfold dshift_dim; rewrite dsubst_comp;
        apply dsubst_ext; intros j; cbn; apply Hs.
    + intros [| i]; unfold D, dcomp; deq.
Qed.

(** * The Kan property at Π lines *)

(** The Kan property at a Π line, from the property at its domain
    renamed past the argument, at that domain's filler's line, and at
    the family at each term. *)
Theorem glued_com_at_pi A1 B1 :
  glued_com_at (ty_ren S A1) -> glued_com_at (ty_dsubst (dup dshift) (ty_ren S A1)) ->
  (forall u, glued_com_at (ty_subst (scons u (fun n => var (S n))) B1)) -> glued_com_at (TPi A1 B1).
Proof.
  intros IHA IHF IHB s Delta A' rho delta r r' c t b T B n Hs Hs' Rr GL HK Ht Hb.
  destruct s as [| s1 s2 | | | |]; cbn in Hs; try discriminate; injection Hs as Hs1 Hs2.
  destruct A' as [| A1' B1' | | | |];
    try solve [exfalso; destruct (glued_ty_base _ _ _ _ _ _ GL) as [_ []]].
  cbn in Hs'; injection Hs' as Hs1' Hs2'.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  pose proof (E_com_pi _ _ _ _ _ _ _ _ _ Hcom) as Ecp.
  pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ Ecp)) as Hcp.
  refine (glued_tm_eq _ _ _ (com_pi A1' B1' _ _ _ t b) _ _ _ _ (E_sym _ _ _ _ _ Ecp) Hcom);
    [unfold ty_dsubst1; cbn; rewrite !shape_skel_of_dsubst; congruence |].
  destruct n as [| [| n]].
  1, 2: intros sigma; apply rglued_bot;
    [unfold ty_dsubst1; cbn; rewrite !shape_skel_of_dsubst; congruence | exact (has_ty_dsubst _ _ _ _ Hcp)].
  change (eval (S (S n)) (com (TPi A1 B1) r r' c T B) rho delta)
    with (eval (S n) (com_pi A1 B1 r r' c T B) rho delta).
  intros sigma.
  change (ty_dsubst sigma (ty_dsubst1 (dsubst delta r') (TPi A1' B1')))
    with (TPi (ty_dsubst sigma (ty_dsubst1 (dsubst delta r') A1')) (ty_dsubst sigma (ty_dsubst1 (dsubst delta r') B1'))).
  apply rglued_pi_intro; [exact (has_ty_dsubst _ _ _ _ Hcp) |].
  intros xi Delta' Hxi HD b0 x Hx Gx k0.
  (* At fuel [0] the application is out of fuel, below its value at [1]. *)
  match goal with |- rglued ?s ?D ?C ?u (vapp k0 ?f ?y) =>
    assert (HS : forall m, rglued s D C u (vapp (S m) f y)) end.
  2: destruct k0 as [| m]; [refine (rglued_le _ _ _ _ _ _ _ (HS 0)); cbn; easy | exact (HS m)].
  intros m.
  change (vapp (S m) (rd_ren xi (eval (S n) (com_pi A1 B1 r r' c T B) rho delta sigma)) x)
    with (eval m (com (ty_subst (scons (fill (ty_ren S A1) r' cbot abort (var 0)) (fun n => var (S n))) B1) r r' c
       (app (tm_ren S T) (fill (ty_ren S A1) r' cbot abort (var 0)))
       (app (tm_ren S B) (coe (ty_ren S A1) r' r (var 0)))) (econs x (renv xi (venv sigma rho))) (dcomp sigma delta) dvar).
  (* The argument, its coercion and the coercion's filler. *)
  assert (RE1 : erel (econs x (renv xi (venv sigma rho))) (econs x (renv xi (venv sigma rho))))
    by (apply erel_econs; [exact Hx | apply erel_renv, erel_venv; [exact Rr | apply seq_refl]]).
  pose proof (glued_pi_dom_at s1 s2 Delta A1' B1' A1 B1 rho delta sigma xi Delta' x Rr Hx GL Hxi HD) as GLd.
  pose proof (glued_pi_arg_at s1 A1' rho delta sigma xi Delta' x b0 r' Hs1' Gx) as Ga0.
  pose proof (glued_typed _ _ _ _ _ (Ga0 0)) as Hb0.
  assert (HsA : shape_skel s1 = shape_skel (shape_of (ty_ren S A1))) by (rewrite shape_of_ren; exact Hs1).
  assert (HsA' : shape_skel s1 = shape_skel (shape_of (ty_ren xi (ty_dsubst (dup sigma) A1'))))
    by (rewrite shape_of_ren, shape_skel_of_dsubst; exact Hs1').
  pose proof (glued_coe_at _ _ _ _ _ _ r' r _ _ IHA HsA HsA' RE1 GLd Hb0 Ga0) as GC.
  pose proof (glued_coe_fill_at _ _ _ _ _ _ _ _ _ IHF HsA HsA' RE1 GLd Hb0 Ga0) as GF.
  (* The line, tube and base of the composition in the family. *)
  pose proof (glued_pi_fam_at s1 s2 Delta A1' B1' A1 B1 rho delta sigma xi Delta' x _ _ Rr Hx GL Hxi HD GF) as GLB.
  pose proof (glued_pi_tube_at s1 s2 Delta A1' B1' c t T rho delta sigma xi Delta' _ _ x Rr Hx Hxi HD Ht GF) as GT.
  pose proof (kan_ok_ren xi _ _ _ _ _ _ _ _ _ Hxi HD (kan_ok_dsubst sigma _ _ _ _ _ _ _ _ HK)) as K0.
  cbn [map ty_dsubst ty_ren] in K0; rewrite !dsubst_comp, csubst_comp in K0.
  fold (dcomp sigma delta) in K0.
  assert (Edd : forall A q, ty_dsubst1 (dsubst (dcomp sigma delta) q) (ty_dsubst (dup sigma) A)
    = ty_dsubst sigma (ty_dsubst1 (dsubst delta q) A))
    by (intros A q; unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; unfold dcomp; deq).
  pose proof (kan_ok_pi_app _ _ _ _ _ _ _ _ _ b0 HD K0 Hb0) as KB.
  assert (GB : forall j, glued s2 Delta'
      (ty_dsubst1 (dsubst (dcomp sigma delta) r) (ty_subst1 (fill (ty_ren xi (ty_dsubst (dup sigma) A1'))
           (dsubst (dcomp sigma delta) r') cbot abort b0) (ty_ren (up_ren xi) (ty_dsubst (dup sigma) B1'))))
      (app (tm_ren xi (tm_dsubst sigma b)) (coe (ty_ren xi (ty_dsubst (dup sigma) A1'))
           (dsubst (dcomp sigma delta) r') (dsubst (dcomp sigma delta) r) b0))
      (eval j (app (tm_ren S B) (coe (ty_ren S A1) r' r (var 0))) (econs x (renv xi (venv sigma rho)))
         (dcomp sigma delta))).
  { rewrite ty_dsubst1_subst1, fill_dsubst1, <- ty_ren_dsubst1, Edd.
    assert (H : forall k, glued s2 Delta'
      (ty_subst1 (coe (ty_ren xi (ty_dsubst (dup sigma) A1')) (dsubst (dcomp sigma delta) r')
         (dsubst (dcomp sigma delta) r) b0) (ty_ren (up_ren xi) (ty_dsubst sigma (ty_dsubst1 (dsubst delta r) B1'))))
      (app (tm_ren xi (tm_dsubst sigma b)) (coe (ty_ren xi (ty_dsubst (dup sigma) A1'))
         (dsubst (dcomp sigma delta) r') (dsubst (dcomp sigma delta) r) b0))
      (eval (S k) (app (tm_ren S B) (coe (ty_ren S A1) r' r (var 0))) (econs x (renv xi (venv sigma rho)))
         (dcomp sigma delta))).
    { intros k; refine (glued_pi_base_at s1 s2 Delta (ty_dsubst1 (dsubst delta r) A1')
        (ty_dsubst1 (dsubst delta r) B1') _ _ _ _ _ _ _ _ _ _ _ Rr (Hb k) Hxi HD Hx _).
      rewrite <- Edd, ty_ren_dsubst1; exact (GC k). }
    intros [| k]; [| exact (H k)].
    intros tau; refine (rglued_le _ _ _ _ _ _ _ (H 0 tau)); cbn; easy. }
  (* The composition in the family, glued by the property there. *)
  assert (HsB : shape_skel s2 = shape_skel (shape_of
      (ty_subst (scons (fill (ty_ren S A1) r' cbot abort (var 0)) (fun n => var (S n))) B1)))
    by (rewrite shape_of_subst; exact Hs2).
  assert (HsB' : shape_skel s2 = shape_skel (shape_of (ty_subst1 (fill (ty_ren xi (ty_dsubst (dup sigma) A1'))
        (dsubst (dcomp sigma delta) r') cbot abort b0) (ty_ren (up_ren xi) (ty_dsubst (dup sigma) B1')))))
    by (rewrite shape_of_subst1, shape_of_ren, shape_skel_of_dsubst; exact Hs2').
  pose proof (IHB _ s2 Delta' _ _ _ r r' c _ _ _ _ m HsB HsB' RE1 GLB KB GT GB dvar) as G.
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in G.
  (* It is the application of [com_pi], up to the type of its end. *)
  rewrite tm_dsubst_com_pi, tm_ren_com_pi, !dsubst_comp, csubst_comp; fold (dcomp sigma delta).
  rewrite <- Edd, ty_ren_dsubst1.
  pose proof (com_pi_app _ _ _ _ _ _ _ _ _ b0 HD K0 Hb0) as Ecpa.
  pose proof K0 as (HP & _); pose proof (wf_ty_dsubst1 _ _ _ (dsubst (dcomp sigma delta) r') HP) as HPr.
  unfold ty_dsubst1 in HPr; cbn [ty_dsubst] in HPr; apply wf_pi_inv in HPr as [_ HBr].
  fold (ty_dsubst1 (dsubst (dcomp sigma delta) r') (ty_ren (up_ren xi) (ty_dsubst (dup sigma) B1'))) in HBr.
  clear GLd Ga0 GC GF GLB GT GB KB Gx Ht Hb GL HK Hcom Ecp Hcp IHA IHF IHB.
  assert (Hteq : ty_eq [] Delta'
    (ty_dsubst1 (dsubst (dcomp sigma delta) r') (ty_subst1 (fill (ty_ren xi (ty_dsubst (dup sigma) A1'))
        (dsubst (dcomp sigma delta) r') cbot abort b0) (ty_ren (up_ren xi) (ty_dsubst (dup sigma) B1'))))
    (ty_subst1 b0 (ty_dsubst1 (dsubst (dcomp sigma delta) r') (ty_ren (up_ren xi) (ty_dsubst (dup sigma) B1'))))).
  { rewrite ty_dsubst1_subst1, fill_dsubst1.
    apply wf_pi_inv in HP as [HA _].
    pose proof (has_ty_coe _ _ _ _ (dsubst (dcomp sigma delta) r') _ HA Hb0) as Hc.
    apply ty_eq_subst1_arg
      with (B := ty_dsubst1 (dsubst (dcomp sigma delta) r') (ty_ren xi (ty_dsubst (dup sigma) A1')));
      [exact HD | exact HBr | exact Hc | exact (E_com_refl _ _ _ _ _ _ _ _ Hc (Entailment.E_refl _ _))]. }
  assert (Hs3 : shape_skel s2 = shape_skel (shape_of (ty_subst1 b0 (ty_dsubst1 (dsubst (dcomp sigma delta) r')
      (ty_ren (up_ren xi) (ty_dsubst (dup sigma) B1'))))))
    by (rewrite shape_of_subst1; unfold ty_dsubst1;
        rewrite shape_skel_of_dsubst, shape_of_ren, shape_skel_of_dsubst; exact Hs2').
  assert (Hs4 : shape_skel s2 = shape_skel (shape_of (ty_dsubst1 (dsubst (dcomp sigma delta) r')
      (ty_subst1 (fill (ty_ren xi (ty_dsubst (dup sigma) A1')) (dsubst (dcomp sigma delta) r') cbot abort b0)
         (ty_ren (up_ren xi) (ty_dsubst (dup sigma) B1'))))))
    by (unfold ty_dsubst1; rewrite shape_skel_of_dsubst; exact HsB').
  exact (rglued_tm_eq _ _ _ _ _ _ Hs3 (rglued_conv _ _ _ _ _ _ _ Hs4 Hs3 G Hteq) (E_sym _ _ _ _ _ Ecpa)
    (proj1 (tm_eq_has_ty _ _ _ _ _ Ecpa))).
Qed.

(** * Examples *)

(** The Kan property at the line of functions on booleans. *)
Example glued_com_at_pi_bool : glued_com_at (TPi TBool TBool).
Proof. exact (glued_com_at_pi TBool TBool glued_com_at_bool glued_com_at_bool (fun _ => glued_com_at_bool)). Qed.
