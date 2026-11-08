(** The parts of a Glue closure related to a Glue type, for C4's
    checker. Two Glue closures whose cofibrations do not hold are equal
    in the model only by its Glue clause, which relates their bases and
    makes their cofibrations agree at every stage ([cteq_glue_base], by
    NbeKanGlueClauses.v's [teq_glue_glue_inv]).
    A closure related to a type equal to a Glue type whose cofibration
    does not hold, once unfolded to a Glue closure, is related to that
    Glue type ([crel_glue_clo], by CheckerParts.v's [crel_cwhd]); when
    the closure's cofibration does not hold at its stage, as
    CheckerGlueHead.v's [read_glue] finds it, its base is related to
    the type's base, and its cofibration is equivalent to the type's,
    the two having one canonical form (FacesCanon.v's [ccanon_agree])
    ([crel_glue_base]). Under hypotheses that entail the type's
    cofibration, the closure's fiber is related to the type's, face by
    face, at each face's unifier, where both cofibrations hold and the
    model relates Glue types by their fibers (NbeKanIcomAlign.v's
    [cteq_glue_on]) ([crel_glue_fiber]). At a stage where the type's
    cofibration holds, the model's Glue clause relates the type's
    equivalence, at its context's environment moved to the stage, to
    the closure's ([crel_glue_equiv], by NbeKanGlueClauses.v's
    [teq_glue_glue_inv]), and so the equivalence's instance, at the
    instance's own environment, by the fundamental lemma there
    (GluingEnvStage.v's [cenv_per_stage], [crel_glue_equiv_at]), where
    it is typed ([glue_equiv_has_at]), and at closures related to the
    instance's context ([crel_glue_equiv_clo]). There the closure's
    equivalence type is related to the type's ([crel_glue_equiv_ty]),
    and so, under hypotheses that entail the type's cofibration, face
    by face ([crel_glue_equiv_cof]). Parts (e3d3d3d1), (e3d3d3d2) and
    (e3d3d3d3b) of C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after CheckerPathHead.v's
    [crel_path_at] and [crel_path_line], and GluingTieEval.v's
    [gtie_eval] for the environment of a context at a stage.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws FacesCanon.
From Loquat.CartesianUniverses Require Import NbeSemComplete NbeSemDsubst NbeKanIcomAlign NbeKanGlueClauses
  Presupposition CheckerCtx CheckerHead CheckerParts CheckerConvFaces CheckerPointed GluingEnvStage GluingEnvModel NbeElPrem.
Import ListNotations.

(** * Glue closures equal in the model *)

(** Two Glue closures whose cofibrations do not hold at their stages
    are equal by the model's Glue clause: their cofibrations agree at
    every stage, and their bases are equal (NbeKanGlueClauses.v's
    [teq_glue_glue_inv], whose bases are at the identity shift). *)
Lemma cteq_glue_base l a T f B rho delta a' T' f' B' rho' delta' : cereg rho -> cereg rho' ->
  decide [] (csubst delta a) = false -> decide [] (csubst delta' a') = false ->
  cteq l (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = decide [] (csubst (dcomp sigma delta') a')) /\
  cteq l B rho delta B' rho' delta'.
Proof.
  intros G G' Ha Ha' (R & H); destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' H) as (Ag & HB & _).
  split; [exact Ag |].
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') G G' (ceenv_shift_dvar _ G)
    (dcomp_id_l _) (ceenv_shift_dvar _ G') (dcomp_id_l _) (HB dvar)).
Qed.

(** * A closure related to a Glue type *)

(** A closure related to a type equal to a Glue type whose cofibration
    does not hold, unfolded at a fuel to a Glue closure, is related to
    the Glue type. *)
Theorem crel_glue_clo Gamma T c X f B A rho delta m a' T' f' B' rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  crel_ty Gamma (TGlue c X f B) (TGlue a' T' f' B', rho', delta').
Proof.
  intros HC E Nc Ew.
  assert (Hl : forall rho0, lhead (TGlue c X f B) rho0 dvar)
    by (intros rho0; unfold lhead; rewrite csubst_id; exact (decide_not_entails _ _ Nc)).
  pose proof (crel_cwhd _ _ _ _ _ _ m HC E Hl) as H; rewrite Ew in H; exact H.
Qed.

(** When the Glue closure's cofibration does not hold at its stage, its
    base is related to the type's, and its cofibration is equivalent to
    the type's. *)
Theorem crel_glue_base Gamma T c X f B A rho delta m a' T' f' B' rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false ->
  crel_ty Gamma B (B', rho', delta') /\ entails [c] (csubst delta' a') /\ entails [csubst delta' a'] c.
Proof.
  intros HC E Nc Ew Hd; destruct (crel_glue_clo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew) as (Gr & l & H).
  pose proof (decide_not_entails _ _ Nc) as Hc; rewrite <- (csubst_id c) in Hc.
  pose proof (fun xi => cteq_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ xi) (cereg_ren xi _ Gr) Hc Hd (H xi))
    as P.
  pose proof (ccanon_agree _ _ _ _ (proj1 (P (fun k => k)))) as Ec; rewrite csubst_id in Ec, Hc.
  split; [split; [exact Gr | exists l; intros xi; exact (proj2 (P xi))] |].
  exact (conj (ccanon_cut _ _ Hc Hd Ec) (ccanon_cut _ _ Hd Hc (eq_sym Ec))).
Qed.

(** Under hypotheses that entail the type's cofibration, the Glue
    closure's fiber is related to the type's, face by face. *)
Theorem crel_glue_fiber psi Gamma T c X f B A rho delta m a' T' f' B' rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> entails psi c -> crel_ty_cof psi Gamma X (T', rho', delta').
Proof.
  intros HC E Nc Ew Hd Hpc; pose proof (crel_glue_clo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew) as HG.
  pose proof (decide_not_entails _ _ Nc) as Hc; rewrite <- (csubst_id c) in Hc.
  assert (Ag : forall sigma, decide [] (csubst (dcomp sigma dvar) c) = decide [] (csubst (dcomp sigma delta') a'))
    by (destruct HG as (_ & l0 & H0); destruct (H0 (fun k => k)) as (R0 & D0);
        exact (proj1 (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hd D0))).
  split; [exact (proj1 HG) |]; apply Forall_forall; intros F HF; unfold crel_face.
  destruct (solve dvar F) as [theta |] eqn:Hs; [| exact I].
  pose proof (pointed_sat _ _ _ HF Hs) as Hsat.
  destruct (crel_ty_at theta _ _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E)) HG) as (Gr' & l & H'); cbn [ty_dsubst] in H'.
  split; [exact Gr' |]; exists l; intros xi.
  assert (Hsc : Semantics.sat theta c) by exact (entails_sound _ _ Hpc theta (proj1 (instances_sat_iff theta psi) Hsat)).
  assert (H1 : decide [] (csubst dvar (csubst theta c)) = true)
    by (rewrite csubst_id; exact (decide_complete _ _ (sat_entails_nil _ _ Hsc))).
  assert (H2 : decide [] (csubst (dcomp theta delta') a') = true)
    by (rewrite <- Ag; apply (proj2 (decide_stage_sat _ _ _)); rewrite csubst_id; exact Hsc).
  exact (cteq_glue_on _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ _) (cereg_ren _ _ Gr') H1 H2 (H' xi)).
Qed.

(** * The equivalence where the cofibration holds *)

(** The equivalence of a Glue closure, at a stage where the type's
    cofibration holds, related to the type's equivalence there, at the
    environment of the type's context moved to the stage. *)
Theorem crel_glue_equiv Gamma T c X f B A rho delta m a' T' f' B' rho' delta' s : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  cper (equiv X B) (cenv_shift s (cenv_id Gamma)) (dcomp s dvar)
    (ceval f (cenv_shift s (cenv_id Gamma)) (dcomp s dvar)) (ceval f' (cenv_shift s rho') (dcomp s delta')).
Proof.
  intros HC E Nc Ew Hd Hs; destruct (crel_glue_clo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew) as (Gr & l & H).
  destruct (H (fun k => k)) as (R & D0).
  pose proof (decide_not_entails _ _ Nc) as Hc; rewrite <- (csubst_id c) in Hc.
  destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hd D0) as (_ & _ & HF).
  assert (Hcs : decide [] (csubst (dcomp s dvar) c) = true)
    by (apply (proj2 (decide_stage_sat _ _ _)); rewrite csubst_id; exact Hs).
  destruct (HF s Hcs) as (RE & DE & Rf).
  pose proof (cereg_shift s _ (cereg_cenv_ctx Gamma (fun k => k))) as G1.
  pose proof (cereg_shift s _ (cereg_ren (fun k => k) _ Gr)) as G2.
  apply (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ G1 G2 DE)) in Rf.
  refine (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ (cereg_shift _ _ Gr)) _ Rf).
  exact (comp_eq_eval _ _ _ _ _ (ceenv_shift _ _ _ (ceenv_ren_id _)) (seq_refl _)).
Qed.

(** A Glue type's equivalence is typed, at a stage where its
    cofibration holds, at the instance of its equivalence type. *)
Lemma glue_equiv_has_at Gamma c X f B s : wf_ty [] Gamma (TGlue c X f B) -> Semantics.sat s c ->
  has_ty [] (dctx s Gamma) (tm_dsubst s f) (equiv (ty_dsubst s X) (ty_dsubst s B)).
Proof.
  intros W Hs; destruct (wf_glue_inv _ _ _ _ _ _ W) as (_ & _ & Hf).
  pose proof (has_ty_inst _ _ _ _ _ Hf (Instances.sat_cons _ _ _ (Instances.sat_nil s) (sat_entails_nil _ _ Hs))) as Hf0.
  rewrite ty_dsubst_equiv in Hf0; exact Hf0.
Qed.

(** So the instance of the type's equivalence at the stage, at the
    environment of the type's context's instance, is related to the
    closure's equivalence there, by the fundamental lemma at the
    instance, whose environment is related to the one moved to the
    stage (GluingEnvStage.v's [cenv_per_stage]). *)
Theorem crel_glue_equiv_at Gamma T c X f B A rho delta m a' T' f' B' rho' delta' s : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  cper (equiv (ty_dsubst s X) (ty_dsubst s B)) (cenv_id (dctx s Gamma)) dvar
    (ceval (tm_dsubst s f) (cenv_id (dctx s Gamma)) dvar) (ceval f' (cenv_shift s rho') (dcomp s delta')).
Proof.
  intros HC E Nc Ew Hd Hs; pose proof (crel_glue_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew Hd Hs) as Rf.
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; pose proof (wf_ty_wf_ctx _ _ _ W) as HG.
  pose proof (glue_equiv_has_at _ _ _ _ _ s W Hs) as Hf0.
  pose proof (cereg_cenv_ctx (dctx s Gamma) (fun k => k)) as Ga.
  pose proof (cereg_shift s _ (cereg_cenv_ctx Gamma (fun k => k))) as Gc.
  pose proof (csub_per_cenv _ _ _ _ Ga Gc (fun k => k) (cenv_per_stage s Gamma HG (fun k => k))) as P.
  pose proof (proj2 (csem_of_has _ _ _ Hf0) _ _ _ _ _ (Instances.sat_nil dvar) Ga Gc P) as Q.
  change (fun k : nat => var ((fun k0 : nat => k0) k)) with var in Q; rewrite ty_subst_id, tm_subst_id in Q.
  destruct (csem_of_wf _ _ (has_ty_wf_ty _ _ _ _ Hf0)) as (_ & lW & Hl).
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil dvar) Ga Gc P) as DT.
  change (fun k : nat => var ((fun k0 : nat => k0) k)) with var in DT; rewrite !ty_subst_id in DT.
  pose proof (cper_eenv _ _ _ _ _ _ _ Gc Gc (ceenv_refl _) (dcomp_id_r s) Rf) as Rf1.
  apply (cper_l_eq _ _ _ _ _ _ Gc (creg_eval _ _ _ Gc) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (dcomp_id_r s))) in Rf1.
  apply (cper_l_sim _ _ _ _ _ _ Gc (creg_eval _ _ _ Gc) (csim_dsubst _ _ _)) in Rf1.
  apply (proj2 (cper_ty_dsubst_seq (equiv X B) s _ dvar s _ _ Gc (dcomp_id_l s))) in Rf1; rewrite ty_dsubst_equiv in Rf1.
  exact (cper_trans _ _ _ _ _ _ Ga Q (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Ga Gc DT) Rf1)).
Qed.

(** And at a stage where the type's cofibration holds, the closure's
    equivalence type is related to the instance of the type's. *)
Theorem crel_glue_equiv_ty Gamma T c X f B A rho delta m a' T' f' B' rho' delta' s : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  crel_ty (dctx s Gamma) (equiv (ty_dsubst s X) (ty_dsubst s B)) (equiv T' B', cenv_shift s rho', dcomp s delta').
Proof.
  intros HC E Nc Ew Hd Hs; destruct (crel_glue_clo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew) as (Gr & l & H).
  pose proof (decide_not_entails _ _ Nc) as Hc; rewrite <- (csubst_id c) in Hc.
  assert (Hcs : decide [] (csubst (dcomp s dvar) c) = true)
    by (apply (proj2 (decide_stage_sat _ _ _)); rewrite csubst_id; exact Hs).
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ E)) as W; pose proof (glue_equiv_has_at _ _ _ _ _ s W Hs) as Hf0.
  rewrite <- ty_dsubst_equiv in Hf0 |- *; refine (crel_ty_stage _ _ _ _ _ _ l (wf_ty_wf_ctx _ _ _ W) (has_ty_wf_ty _ _ _ _ Hf0) Gr _).
  intros xi; destruct (H xi) as (R & D0).
  destruct (proj2 (proj2 (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hd D0)) s Hcs) as (RE & DE & _).
  exists RE; exact DE.
Qed.

(** So, under hypotheses that entail the type's cofibration, the Glue
    closure's equivalence type is related to the type's, face by face,
    as [crel_glue_fiber] says of its fiber. *)
Theorem crel_glue_equiv_cof psi Gamma T c X f B A rho delta m a' T' f' B' rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> entails psi c -> crel_ty_cof psi Gamma (equiv X B) (equiv T' B', rho', delta').
Proof.
  intros HC E Nc Ew Hd Hpc; split; [exact (proj1 (crel_glue_clo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew)) |].
  apply Forall_forall; intros F HF; unfold crel_face.
  destruct (solve dvar F) as [theta |] eqn:Hs; [| exact I].
  pose proof (pointed_sat _ _ _ HF Hs) as Hsat; rewrite ty_dsubst_equiv.
  exact (crel_glue_equiv_ty _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ theta HC E Nc Ew Hd
    (entails_sound _ _ Hpc theta (proj1 (instances_sat_iff theta psi) Hsat))).
Qed.

(** And the value of the type's equivalence at closures related to the
    context's instance at the stage is related to the closure's
    equivalence there. *)
Theorem crel_glue_equiv_clo Gamma D T c X f B A rho delta m a' T' f' B' rho' delta' s :
  crel_ctx (dctx s Gamma) (map (clo_at s) D) -> crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> Semantics.sat s c ->
  cper (equiv (ty_dsubst s X) (ty_dsubst s B)) (cenv_id (dctx s Gamma)) dvar
    (ceval (tm_dsubst s f) (senv (map (clo_at s) D) (fun k => k)) dvar) (ceval f' (cenv_shift s rho') (dcomp s delta')).
Proof.
  intros HD HC E Nc Ew Hd Hs.
  pose proof (glue_equiv_has_at _ _ _ _ _ s (proj1 (ty_eq_wf_ty _ _ _ _ E)) Hs) as Hf0.
  pose proof (cereg_cenv_ctx (dctx s Gamma) (fun k => k)) as GL.
  pose proof (crel_has _ _ _ _ Hf0 HD (fun k => k)) as Hfv.
  pose proof (crel_glue_equiv_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew Hd Hs) as Heq.
  exact (cper_trans _ _ _ _ _ _ GL (cper_sym _ _ _ _ _ GL Hfv) Heq).
Qed.

(** * Examples *)

(** Glue closures at [i = 0] and at [j = 0] are not equal in the model:
    their cofibrations disagree at the stage that sends [i] to [0] and
    [j] to [1]. *)
Example cteq_glue_disagree l T f B rho T' f' B' rho' :
  ~ cteq l (TGlue (ceq (dvar 0) d0) T f B) rho dvar (TGlue (ceq (dvar 1) d0) T' f' B') rho' dvar.
Proof.
  intros (R & D); pose proof (proj1 (teq_glue_glue_inv l (ceq (dvar 0) d0) T f B (ceq (dvar 1) d0) T' f' B' rho dvar
    rho' dvar R eq_refl eq_refl D) (dscons d0 (dscons d1 dvar))) as H.
  vm_compute in H; discriminate H.
Qed.
