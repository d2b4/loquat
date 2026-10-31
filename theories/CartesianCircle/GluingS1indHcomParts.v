(** The parts of the glued [s1ind] at a stuck composition (part
    (d6d4b3d2) of C3's Dec) that do not need its induction: the
    branches of an [s1ind] glued, as one predicate stable under stages
    and under the eta-expansion of the loop branch that [s1ind_comt]
    evaluates; the readings of the base and the tube of [s1ind_comt]'s
    composition, each below [vs1ind] at the motive under the
    environment restaged, by Fuel.v's [fuel_mono] and EvalSimilar.v's
    [eval_sim]; the tube's scrutinee glued at each stage where the
    cofibration holds; and the types of the composition's tube, base
    and end, with its [kan_ok]. Part (d6d4b3d2a) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C3's GluingS1indNf.v, whose
    section's hypotheses [s1ind_branches] gathers, GluingS1indFill.v's
    [glued_fill_s1] for the tube at a stage, and CircleTyping.v's
    [has_ty_s1ind_com] for the types, for the elimination of the circle
    on a composition of Sterling and Angiuli, Normalization for Cubical
    Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 11 (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingS1indEnv,
    CartesianCircle.Functionality, CartesianCircle.EvalStageExt,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianCircle Require Export GluingS1indEnv.
From Loquat.CartesianCircle Require Import Functionality EvalStageExt.
Import ListNotations.
(** * Branches *)

(** The branches of an [s1ind] at the motive [C0], glued to [wb] and
    [wl]: the premises of GluingS1indNf.v's section, at one stage. *)
Definition s1ind_branches s Delta C0 b0 l0 wb wl : Prop :=
  has_ty [] Delta b0 (ty_subst1 tbase C0) /\
  has_ty [] (dshift_ctx Delta) l0 (ty_subst1 (tloop (dvar 0)) (ty_dshift C0)) /\
  tm_eq [] Delta (tm_dsubst1 d0 l0) b0 (ty_subst1 tbase C0) /\
  tm_eq [] Delta (tm_dsubst1 d1 l0) b0 (ty_subst1 tbase C0) /\
  glued s Delta (ty_subst1 tbase C0) b0 wb /\ vrel wb wb /\
  glued (SPath s) Delta (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C0)) b0 b0) (plam l0) wl /\
  vrel wl wl.

Lemma s1ind_branches_dsubst sigma s Delta C0 b0 l0 wb wl :
  s1ind_branches s Delta C0 b0 l0 wb wl ->
  s1ind_branches s (dctx sigma Delta) (ty_dsubst sigma C0) (tm_dsubst sigma b0)
    (tm_dsubst (dup sigma) l0) (vshift sigma wb) (vshift sigma wl).
Proof.
  intros (Hb & Hl & Hl0 & Hl1 & Gb & Rb & Gl & Rl).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hb sigma) as Hb'.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hl (dup sigma)) as Hl'.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Hl0 sigma) as Hl0'.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Hl1 sigma) as Hl1'.
  pose proof (glued_dsubst sigma _ _ _ _ _ Gb) as Gb'.
  pose proof (glued_dsubst sigma _ _ _ _ _ Gl) as Gl'.
  cbn [map] in *; rewrite <- dshift_ctx_dsubst in Hl'.
  rewrite tm_dsubst_dsubst1 in Hl0', Hl1'.
  cbn [ty_dsubst tm_dsubst] in *.
  rewrite !ty_dsubst_subst1, ty_dsubst_up_shift in *; cbn [tm_dsubst dsubst dup dscons] in *.
  refine (conj Hb' (conj Hl' (conj Hl0' (conj Hl1' (conj Gb' (conj _ (conj Gl' _)))))));
    apply vrel_shift; first [assumption | apply seq_refl].
Qed.

(** The loop branch that [s1ind_comt] evaluates, the eta-expansion of
    the environment's path, may replace the glued one. *)
Lemma s1ind_branches_eta s Delta C0 b0 l0 wb wl E m :
  E 3 = wl -> erel E E -> s1ind_branches s Delta C0 b0 l0 wb wl ->
  s1ind_branches s Delta C0 b0 l0 wb (eval m (plam (papp (var 3) (dvar 0))) E dvar).
Proof.
  intros HE RE (Hb & Hl & Hl0 & Hl1 & Gb & Rb & Gl & Rl).
  refine (conj Hb (conj Hl (conj Hl0 (conj Hl1 (conj Gb (conj Rb (conj _ _))))))).
  - exact (glued_plam_eta _ _ _ _ _ _ _ m HE Rl Gl).
  - exact (proj1 (eval_vrel m) _ _ _ _ _ RE (seq_refl _)).
Qed.

(** * The readings of [s1ind_comt]'s composition *)

(** The base of the composition: its reading is glued where [vs1ind]
    at the motive is, under the environment and the stage restaged,
    at the base's value, the branch at [base] and the eta-expanded
    loop branch. *)
Lemma rglued_s1ind_comt_base s D T u m sigma C rho delta tv bv wb wl :
  rglued s D T u (vs1ind (pred m) C (venv sigma rho) (dcomp sigma delta) (vshift sigma wb)
     (vshift sigma (eval (pred m) (plam (papp (var 3) (dvar 0)))
        (econs bv (econs (vtube tv) (econs wb (econs wl rho)))) dvar)) (vshift sigma bv)) ->
  rglued s D T u (eval m (s1ind (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta C)) (var 2)
     (papp (var 3) (dvar 0)) (var 0)) (econs bv (econs (vtube tv) (econs wb (econs wl rho)))) dvar sigma).
Proof.
  set (E := econs bv (econs (vtube tv) (econs wb (econs wl rho)))).
  intros G; destruct m as [| m]; [refine (rglued_le _ _ _ _ _ _ _ G); exact I |].
  cbn [pred] in G; cbn [eval].
  set (wl' := eval m (plam (papp (var 3) (dvar 0))) E dvar) in *.
  refine (rglued_le _ _ _ _ _ _ _ (proj2 (rglued_sim _ _ _ _ _ _
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sim m)))))) C (fun k => 4 + k) delta
      (venv sigma E) (venv sigma rho) (dcomp sigma dvar) (dcomp sigma delta)
      (vshift sigma wb) (vshift sigma wb) (vshift sigma wl') (vshift sigma wl')
      (vshift sigma bv) (vshift sigma bv) _ _ _ _ _)) G)).
  - apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono m m (le_n m))))))));
      [apply env_le_refl | apply seq_refl | | apply vle_refl |].
    + intros k; unfold vshift; destruct (eval_var_cases m 2 E dvar (dcomp k sigma)) as [-> | ->];
        first [exact I | apply rle_refl].
    + intros k; unfold vshift; destruct (eval_var_cases m 0 E dvar (dcomp k sigma)) as [-> | ->];
        first [exact I | apply rle_refl].
  - intros k j; apply rsim_refl.
  - intros k; unfold dcomp; apply dsubst_ext; intros j; reflexivity.
  - intros k; apply rsim_refl.
  - intros k; apply rsim_refl.
  - intros k; apply rsim_refl.
Qed.

(** The tube of the composition, at a stage of the line's context:
    its reading is glued where [vs1ind] at the motive is, under the
    environment shifted past the line's dimension and restaged, at the
    tube's value at the line's dimension. *)
Lemma rglued_s1ind_comt_tube s D T u m tau C rho delta tv bv wb wl :
  rglued s D T u (vs1ind (pred m) C (venv tau (venv dshift rho)) (dcomp tau (dcomp dshift delta))
     (vshift tau (vshift dshift wb))
     (vshift tau (eval (pred m) (plam (papp (var 3) (dvar 0)))
        (venv dshift (econs bv (econs (vtube tv) (econs wb (econs wl rho))))) dvar))
     (vshift tau (fun sigma => tv (dscons (sigma 0) (dcomp sigma dshift))))) ->
  rglued s D T u (eval m (s1ind (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta C)))
     (tm_dshift (var 2)) (tm_dsubst (dup dshift) (papp (var 3) (dvar 0))) (papp (var 1) (dvar 0)))
     (venv dshift (econs bv (econs (vtube tv) (econs wb (econs wl rho))))) (dup dvar) tau).
Proof.
  set (E := venv dshift (econs bv (econs (vtube tv) (econs wb (econs wl rho))))).
  intros G; destruct m as [| m]; [refine (rglued_le _ _ _ _ _ _ _ G); exact I |].
  cbn [pred] in G; cbn [eval tm_dsubst dsubst dup dscons].
  unfold ty_dshift; rewrite ty_dsubst_ren, ty_dsubst_comp.
  change (fun n : nat => dsubst dshift (delta n)) with (dcomp dshift delta).
  set (wl' := eval m (plam (papp (var 3) (dvar 0))) E dvar) in *.
  set (x' := fun sigma : stage => tv (dscons (sigma 0) (dcomp sigma dshift))) in *.
  refine (rglued_le _ _ _ _ _ _ _ (proj2 (rglued_sim _ _ _ _ _ _
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sim m)))))) C (fun k => 4 + k) (dcomp dshift delta)
      (venv tau E) (venv tau (venv dshift rho)) (dcomp tau (dup dvar)) (dcomp tau (dcomp dshift delta))
      (vshift tau (vshift dshift wb)) (vshift tau (vshift dshift wb)) (vshift tau wl') (vshift tau wl')
      (vshift tau x') (vshift tau x') _ _ _ _ _)) G)).
  - apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono m m (le_n m))))))));
      [apply env_le_refl | apply seq_refl | | | ]; apply vle_shift.
    + change (tm_dshift (var 2)) with (var 2).
      intros k; destruct (eval_var_cases m 2 E (dup dvar) k) as [-> | ->]; first [exact I | apply rle_refl].
    + apply (proj1 (fuel_mono m m (le_n m))); [apply env_le_refl | intros [| j]; reflexivity].
    + (* The scrutinee, the tube as a path applied at the line's dimension. *)
      intros k; destruct m as [| m]; [exact I |]; cbn [eval].
      destruct (eval_var_cases m 1 E (dup dvar) k) as [-> | ->]; [destruct m; exact I |].
      destruct m; [exact I |]; apply rle_refl.
  - intros k j; apply rsim_refl.
  - intros k; unfold dcomp; apply dsubst_ext; intros [| j]; reflexivity.
  - intros k; apply rsim_refl.
  - intros k; apply rsim_refl.
  - intros k; apply rsim_refl.
Qed.

(** * The tube's scrutinee *)

(** The tube of a composition glued at the circle where the
    cofibration holds, read at the line's dimension, is glued at each
    stage of the line's context where the cofibration holds. *)
Lemma glued_tube_path Delta c t tv tau :
  (forall theta, decide [] (csubst theta (cshift c)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (tv theta)) ->
  entails [] (csubst tau (cshift c)) ->
  glued SS1 (dctx tau (dshift_ctx Delta)) TS1 (tm_dsubst tau t)
    (vshift tau (fun sigma => tv (dscons (sigma 0) (dcomp sigma dshift)))).
Proof.
  intros Ht Hc sigma; unfold vshift.
  set (theta := dscons (dcomp sigma tau 0) (dcomp (dcomp sigma tau) dshift)).
  assert (Eth : forall k, theta k = dcomp sigma tau k) by (intros [| k]; reflexivity).
  assert (G : gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (tv theta)).
  { apply Ht, decide_complete; rewrite (csubst_ext theta (dcomp sigma tau)) by exact Eth.
    apply entails_nil_comp; exact Hc. }
  rewrite (dctx_ext theta (dcomp sigma tau)), (tm_dsubst_ext _ theta (dcomp sigma tau)) in G
    by exact Eth.
  rewrite dctx_comp, tm_dsubst_comp; split; [exact (gs1_typed _ _ _ G) | exact G].
Qed.

Lemma vrel_tube_path tv : vrel tv tv ->
  vrel (fun sigma => tv (dscons (sigma 0) (dcomp sigma dshift)))
    (fun sigma => tv (dscons (sigma 0) (dcomp sigma dshift))).
Proof. intros Rt s s' Hs; apply Rt; intros [| k]; [apply Hs | apply Hs]. Qed.

(** * Types *)

(** The composition of [s1ind_com] and its premises. *)
Lemma kan_ok_s1ind_com Delta C' b0 l0 r r' c t b X :
  has_ty [] Delta (s1ind C' b0 l0 (com TS1 r r' c t b)) X ->
  kan_ok [] Delta (ty_subst1 (fill TS1 r c t b) (ty_dshift C')) r r' c
    (s1ind (ty_dshift C') (tm_dshift b0) (tm_dsubst (dup dshift) l0) t) (s1ind C' b0 l0 b).
Proof. intros H; exact (com_inv _ _ _ _ _ _ _ _ _ (has_ty_s1ind_com _ _ _ _ _ _ _ _ _ _ _ H)). Qed.

(** The tube's [s1ind] has the composition's line at each stage where
    the cofibration holds. *)
Lemma s1ind_tube_ty_eq Delta C' r r' c t b tau :
  wf_ty [] (TS1 :: Delta) C' -> kan_ok [] Delta TS1 r r' c t b -> entails [] (csubst tau (cshift c)) ->
  ty_eq [] (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (ty_subst1 t (ty_dshift C')))
    (ty_dsubst tau (ty_subst1 (fill TS1 r c t b) (ty_dshift C'))).
Proof.
  intros HC HK Hc.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ (fill_tube _ _ _ _ _ _ _ _ HK) tau) as Hf.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Hf [] (cof_le_cut _ _ Hc)) as Hf'.
  pose proof (proj1 (proj2 judg_dsubst) _ _ _ HC dshift) as HCd.
  pose proof (proj1 (proj2 judg_dsubst) _ _ _ HCd tau) as HCt; cbn [map dctx ty_dsubst] in HCt.
  rewrite !ty_dsubst_subst1.
  apply TE_sym, (ty_eq_subst1_arg _ _ _ _ _ TS1);
    [| exact HCt | exact (proj1 (tm_eq_has_ty _ _ _ _ _ Hf')) | exact Hf'].
  exact (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Hf'))).
Qed.

(** The base's [s1ind] has the composition's line at its start. *)
Lemma s1ind_base_ty_eq Delta C' r r' c t b :
  wf_ty [] (TS1 :: Delta) C' -> kan_ok [] Delta TS1 r r' c t b ->
  ty_eq [] Delta (ty_subst1 b C') (ty_dsubst1 r (ty_subst1 (fill TS1 r c t b) (ty_dshift C'))).
Proof.
  intros HC HK; pose proof (fill_base _ _ _ _ _ _ _ _ HK) as HFb.
  pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ HFb))) as HG.
  rewrite ty_dsubst1_motive.
  exact (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HG HC (proj1 (tm_eq_has_ty _ _ _ _ _ HFb)) HFb)).
Qed.

(** The line at its end is the motive at the composition. *)
Lemma s1ind_comt_end_ty r r' c t b C' :
  ty_dsubst1 r' (ty_subst1 (fill TS1 r c t b) (ty_dshift C')) = ty_subst1 (com TS1 r r' c t b) C'.
Proof. rewrite ty_dsubst1_motive, fill_dsubst1; reflexivity. Qed.

(** * Examples *)

(** At the motive [bool], the line's end is [bool]. *)
Example s1ind_comt_end_ty_bool r r' c t b :
  ty_dsubst1 r' (ty_subst1 (fill TS1 r c t b) (ty_dshift TBool)) = TBool.
Proof. exact (s1ind_comt_end_ty r r' c t b TBool). Qed.

(** The empty tube read at the line's dimension is regular. *)
Example vrel_tube_path_bot : vrel (fun sigma => (fun _ : stage => RBot) (dscons (sigma 0) (dcomp sigma dshift)))
  (fun sigma => (fun _ : stage => RBot) (dscons (sigma 0) (dcomp sigma dshift))).
Proof. apply vrel_tube_path; intros s s' _; reflexivity. Qed.
