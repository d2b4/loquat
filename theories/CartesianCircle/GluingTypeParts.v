(** The parts of C3's glued types (GluingTypes.v): the domains and
    families of glued Π and Σ types, the lines and endpoints of glued
    path types, and the cofibrations, base, part and equivalence of a
    glued Glue type, each glued in turn. The part and the equivalence's
    function are glued where the cofibration holds, which, holding at
    the identity stage, holds at every stage (InstanceLaws.v). Part
    (d6c4) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingTypeParts.v
    (CartesianGlue), unchanged but for its terms and for the
    skeletons [glued_ty_equiv] takes to read the function off the
    whole equivalence's gluing, and through it the
    parts of glued types in C1c's GluingTypes.v (CartesianPiSigma),
    after Hu, Jang and Pientka, Normalization by evaluation for modal
    dependent type theory, JFP 33, 2023, §7.2 (from p. 30).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingTypes,
    CartesianCircle.StageLaws, CartesianCircle.EvalStage,
    CartesianCircle.ReadingLaws, CartesianCircle.Renaming,
    CartesianCircle.DimStability, CartesianCircle.ContextLaws,
    CartesianCircle.SyntaxLaws, CartesianCircle.SubstLaws,
    CartesianInterval.Stages, CartesianInterval.Decision,
    CartesianInterval.Stability, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages Decision Stability InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Export GluingTypes.
From Loquat.CartesianCircle Require Import StageLaws EvalStage ReadingLaws Renaming DimStability
  ContextLaws SyntaxLaws SubstLaws.
Import ListNotations.

(** * Π and Σ *)

(** Π and Σ share their clause. *)
Definition sbind (k : bool) (s1 s2 : shape) : shape := if k then SPi s1 s2 else SSigma s1 s2.
Definition tbind (k : bool) (A B : ty) : ty := if k then TPi A B else TSigma A B.

Lemma rglued_ty_bind k s1 s2 Delta T1 T2 A1 A2 rho delta xi Delta' :
  rglued_ty (sbind k s1 s2) Delta (tbind k T1 T2) (tbind k A1 A2) rho delta ->
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  rglued_ty s1 Delta' (ty_ren xi T1) A1 (renv xi rho) delta /\
  forall b x, vrel x x -> glued s1 Delta' (ty_ren xi T1) b x ->
  rglued_ty s2 Delta' (ty_subst1 b (ty_ren (up_ren xi) T2)) A2 (econs x (renv xi rho)) delta.
Proof. destruct k; intros [_ H] Hxi HD; exact (H _ _ Hxi HD). Qed.

Lemma glued_ty_dom k s1 s2 Delta T1 T2 A1 A2 rho delta xi Delta' :
  glued_ty (sbind k s1 s2) Delta (tbind k T1 T2) (tbind k A1 A2) rho delta ->
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  glued_ty s1 Delta' (ty_ren xi T1) A1 (renv xi rho) delta.
Proof.
  intros [Hr H] Hxi HD; split; [exact (erel_renv xi _ _ Hr) |]; intros sigma.
  assert (H' : rglued_ty (sbind k s1 s2) (dctx sigma Delta)
                 (tbind k (ty_dsubst sigma T1) (ty_dsubst sigma T2)) (tbind k A1 A2)
                 (venv sigma rho) (dcomp sigma delta)) by (destruct k; exact (H sigma)).
  rewrite ty_dsubst_ren.
  exact (proj1 (rglued_ty_bind _ _ _ _ _ _ _ _ _ _ _ _ H' (ren_ok_dsubst sigma _ _ _ Hxi)
    (wf_ctx_dsubst sigma _ HD))).
Qed.

Lemma glued_ty_fam k s1 s2 Delta T1 T2 A1 A2 rho delta xi Delta' b x :
  glued_ty (sbind k s1 s2) Delta (tbind k T1 T2) (tbind k A1 A2) rho delta ->
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> vrel x x -> glued s1 Delta' (ty_ren xi T1) b x ->
  glued_ty s2 Delta' (ty_subst1 b (ty_ren (up_ren xi) T2)) A2 (econs x (renv xi rho)) delta.
Proof.
  intros [Hr H] Hxi HD Hx Hb; split; [exact (erel_econs _ _ _ _ Hx (erel_renv xi _ _ Hr)) |].
  intros sigma.
  assert (H' : rglued_ty (sbind k s1 s2) (dctx sigma Delta)
                 (tbind k (ty_dsubst sigma T1) (ty_dsubst sigma T2)) (tbind k A1 A2)
                 (venv sigma rho) (dcomp sigma delta)) by (destruct k; exact (H sigma)).
  pose proof (glued_dsubst sigma _ _ _ _ _ Hb) as Hb'; rewrite ty_dsubst_ren in Hb'.
  pose proof (proj2 (rglued_ty_bind _ _ _ _ _ _ _ _ _ _ _ _ H' (ren_ok_dsubst sigma _ _ _ Hxi)
    (wf_ctx_dsubst sigma _ HD)) _ _ (vrel_shift _ _ _ _ Hx (seq_refl sigma)) Hb') as Hf.
  rewrite ty_dsubst_subst1, ty_dsubst_ren.
  refine (rglued_ty_ext _ _ _ _ _ _ _ _ _ (seq_refl _) Hf).
  intros [| j] s; apply req_refl.
Qed.

Lemma glued_ty_dom0 k s1 s2 Delta T1 T2 A1 A2 rho delta :
  glued_ty (sbind k s1 s2) Delta (tbind k T1 T2) (tbind k A1 A2) rho delta ->
  glued_ty s1 Delta T1 A1 rho delta.
Proof.
  intros G; pose proof (glued_ty_dom _ _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_id _)
    (glued_ty_wf_ctx _ _ _ _ _ _ G)) as H; rewrite ty_ren_id in H.
  exact (glued_ty_ext _ _ _ _ _ _ _ _ H (proj1 G) (env_req_renv_id _) (seq_refl _)).
Qed.

Lemma glued_ty_fam0 k s1 s2 Delta T1 T2 A1 A2 rho delta b x :
  glued_ty (sbind k s1 s2) Delta (tbind k T1 T2) (tbind k A1 A2) rho delta ->
  vrel x x -> glued s1 Delta T1 b x ->
  glued_ty s2 Delta (ty_subst1 b T2) A2 (econs x rho) delta.
Proof.
  intros G Hx Hb; rewrite <- (ty_ren_id T1) in Hb.
  pose proof (glued_ty_fam _ _ _ _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_id _)
    (glued_ty_wf_ctx _ _ _ _ _ _ G) Hx Hb) as H; rewrite ty_ren_up_id in H.
  exact (glued_ty_ext _ _ _ _ _ _ _ _ H (erel_econs _ _ _ _ Hx (proj1 G))
    (env_req_cons _ _ _ (env_req_renv_id _)) (seq_refl _)).
Qed.

(** * Path types *)

(** The line of a glued path type, at a fresh dimension. *)
Lemma glued_ty_line s1 Delta T1 t0 t1 A1 a0 a1 rho delta :
  glued_ty (SPath s1) Delta (TPath T1 t0 t1) (TPath A1 a0 a1) rho delta ->
  glued_ty s1 (dshift_ctx Delta) T1 A1 (venv dshift rho) (dscons (dvar 0) (dcomp dshift delta)).
Proof.
  intros [Hr H]; split; [exact (erel_venv _ _ _ _ Hr (seq_refl dshift)) |]; intros sigma.
  destruct (H (dcomp sigma dshift)) as (_ & Hl & _); specialize (Hl (sigma 0)).
  rewrite ty_dsubst1_dup in Hl.
  rewrite <- dctx_dshift, dctx_comp.
  replace (ty_dsubst sigma T1) with (ty_dsubst (dscons (sigma 0) (dcomp sigma dshift)) T1)
    by (apply ty_dsubst_ext; intros [| i]; reflexivity).
  refine (rglued_ty_ext _ _ _ _ _ _ _ _ (erel_req_venv _ _ _ _ Hr (seq_refl sigma)) _ Hl).
  intros [| i]; [reflexivity | apply dcomp_assoc].
Qed.

(** The endpoints of a glued path type. *)
Lemma glued_ty_ends s1 Delta T1 t0 t1 A1 a0 a1 rho delta :
  glued_ty (SPath s1) Delta (TPath T1 t0 t1) (TPath A1 a0 a1) rho delta ->
  (forall n, glued s1 Delta (ty_dsubst1 d0 T1) t0 (eval n a0 rho delta)) /\
  (forall n, glued s1 Delta (ty_dsubst1 d1 T1) t1 (eval n a1 rho delta)).
Proof.
  intros H; destruct (glued_ty_base _ _ _ _ _ _ H) as (_ & _ & H0 & H1); exact (conj H0 H1).
Qed.

(** The line of a glued path type at a dimension term. *)
Lemma glued_ty_at s1 Delta T1 t0 t1 A1 a0 a1 rho delta r :
  glued_ty (SPath s1) Delta (TPath T1 t0 t1) (TPath A1 a0 a1) rho delta ->
  glued_ty s1 Delta (ty_dsubst1 r T1) A1 rho (dscons r delta).
Proof.
  intros [Hr H]; split; [exact Hr |]; intros sigma.
  destruct (H sigma) as (_ & Hl & _); rewrite ty_dsubst_dsubst1.
  refine (rglued_ty_ext _ _ _ _ _ _ _ _ (env_req_refl _) _ (Hl (dsubst sigma r))).
  intros [| i]; reflexivity.
Qed.

(** * Glue types *)

(** The cofibrations of a glued Glue type entail each other at its
    stage. *)
Lemma glued_ty_cof c0 s1 s2 Delta c T1 f B a A1 g B' rho delta :
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  entails [c] (csubst delta a) /\ entails [csubst delta a] c.
Proof.
  intros H; destruct (glued_ty_base _ _ _ _ _ _ H) as (_ & Hc & Hc' & _); exact (conj Hc Hc').
Qed.

(** The base of a glued Glue type. *)
Lemma glued_ty_glue_base c0 s1 s2 Delta c T1 f B a A1 g B' rho delta :
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  glued_ty s2 Delta B B' rho delta.
Proof.
  intros [Hr H]; split; [exact Hr |]; intros sigma.
  destruct (H sigma) as (_ & _ & _ & HB & _); exact HB.
Qed.

(** The part of a glued Glue type whose cofibration holds. *)
Lemma glued_ty_part c0 s1 s2 Delta c T1 f B a A1 g B' rho delta :
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  decide [] c = true -> glued_ty s1 Delta T1 A1 rho delta.
Proof.
  intros [Hr H] Hc; split; [exact Hr |]; intros sigma.
  destruct (H sigma) as (_ & _ & _ & _ & Hp).
  rewrite (decide_dsubst sigma _ Hc) in Hp; exact (proj1 Hp).
Qed.

(** The equivalence of a glued Glue type whose cofibration holds,
    glued to its value. *)
Lemma glued_ty_equiv_all c0 s1 s2 Delta c T1 f B a A1 g B' rho delta n :
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  decide [] c = true ->
  glued (shape_of (equiv T1 B)) Delta (equiv T1 B) f (eval n g rho delta).
Proof.
  intros [Hr H] Hc sigma.
  destruct (H sigma) as (_ & _ & _ & _ & Hp).
  rewrite (decide_dsubst sigma _ Hc) in Hp; destruct Hp as (_ & Hf & _).
  rewrite ty_dsubst_equiv.
  apply (rglued_skel (shape_of (equiv (ty_dsubst sigma T1) (ty_dsubst sigma B))));
    [rewrite <- ty_dsubst_equiv, shape_skel_of_dsubst; reflexivity |].
  eapply rglued_req; [| exact (Hf n)].
  exact (rrel_req _ _ (eval_stage n g rho delta sigma Hr)).
Qed.

(** Its function, glued to the first projection of its value. *)
Lemma glued_ty_equiv c0 s1 s2 Delta c T1 f B a A1 g B' rho delta n :
  shape_skel s1 = shape_skel (shape_of T1) -> shape_skel s2 = shape_skel (shape_of B) ->
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  decide [] c = true ->
  glued (SPi s1 s2) Delta (TPi T1 (ty_ren S B)) (fst f) (fun sigma => vfst (eval n g rho delta sigma)).
Proof.
  intros Hs1 Hs2 G Hc sigma.
  pose proof (glued_ty_equiv_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ n G Hc sigma) as Hf.
  unfold equiv in Hf; cbn [shape_of ty_dsubst] in Hf; destruct Hf as [_ [Hf _]].
  refine (proj1 (rglued_skel _ _ _ _ _ _ _) Hf).
  cbn [shape_of shape_skel]; rewrite shape_of_ren, Hs1, Hs2; reflexivity.
Qed.

(** * Examples *)

(** The domain of a glued type of functions on [bool] is glued. *)
Example glued_ty_dom_bool rho delta :
  glued_ty (SPi SBool SBool) [] (TPi TBool TBool) (TPi TBool TBool) rho delta ->
  glued_ty SBool [] TBool TBool rho delta.
Proof. exact (glued_ty_dom0 true SBool SBool [] TBool TBool TBool TBool rho delta). Qed.
