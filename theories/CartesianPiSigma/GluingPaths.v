(** The rules of path types in the semantic judgments of C1c's gluing
    relation (GluingSemantic.v): formation, abstraction over a
    dimension and application to a dimension term. A glued
    substitution is glued at every stage that extends its own by a
    dimension term, under the shifted context, as a path's body is read;
    an abstraction is glued to the path of its body's values, by path
    β, and an application to the value of the path at the dimension.

    Source: Written here, following C1b's GluingPaths.v
    (CartesianPaths), and through it Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.4 (Definition 7.5, the semantic judgments, p. 36).
    Departure from C1b's: the judgments are shown at the identity stage
    (GluingSemantic.v), so a path's body is read at a stage extending
    the glued substitution's own, not one composed with a later stage.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingSemantic, CartesianPiSigma.ReadingLaws,
    CartesianPiSigma.StageLaws, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.DimStability, CartesianPiSigma.SubstLaws,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianPiSigma Require Export GluingSemantic.
From Loquat.CartesianPiSigma Require Import ReadingLaws StageLaws ContextLaws DimStability
  SubstLaws.
Import ListNotations.

(** * The clauses at path types *)

Lemma rglue_ty_path_intro s1 Delta T1 t0 t1 A1 a0 a1 rho delta :
  wf_ty [] Delta (TPath T1 t0 t1) ->
  (forall r, rglue_ty s1 Delta (ty_dsubst1 r T1) A1 rho (dscons r delta)) ->
  (forall n, glue s1 Delta (ty_dsubst1 d0 T1) t0 (eval n a0 rho delta)) ->
  (forall n, glue s1 Delta (ty_dsubst1 d1 T1) t1 (eval n a1 rho delta)) ->
  rglue_ty (SPath s1) Delta (TPath T1 t0 t1) (TPath A1 a0 a1) rho delta.
Proof. intros HT HL H0 H1; split; [exact HT | exact (conj HL (conj H0 H1))]. Qed.

Lemma rglue_path_intro s1 Delta T1 t0 t1 u a :
  has_ty [] Delta u (TPath T1 t0 t1) ->
  (forall r n, rglue s1 Delta (ty_dsubst1 r T1) (papp u r) (vpapp n a r)) ->
  rglue (SPath s1) Delta (TPath T1 t0 t1) u a.
Proof. intros Hu H; split; [exact Hu | exact H]. Qed.

(** A line of a path type at a glued substitution, read at [r]. *)
Lemma ty_line_inst r tau delta A :
  ty_dsubst1 r (ty_subst (dlift tau) (ty_dsubst (dup delta) A))
  = ty_subst tau (ty_dsubst (dscons r delta) A).
Proof. now rewrite <- ty_subst_dsubst1, ty_dsubst1_dup. Qed.

Lemma tm_line_inst r tau delta t :
  tm_dsubst1 r (tm_subst (dlift tau) (tm_dsubst (dup delta) t))
  = tm_subst tau (tm_dsubst (dscons r delta) t).
Proof. now rewrite <- tm_subst_dsubst1, tm_dsubst1_dup. Qed.

(** * Under the binder of a dimension *)

Lemma glue_env_line r phi Gamma Delta tau rho delta :
  glue_env phi Gamma Delta tau rho delta ->
  glue_env (cshift_ctx phi) (dshift_ctx Gamma) Delta tau rho (dscons r delta).
Proof.
  intros (Hs & HD & Hr & H); split; [exact (Instances.sat_shift _ r _ Hs) |].
  split; [exact HD | split; [exact Hr |]].
  intros n B Hn; apply in_ctx_dshift_inv in Hn as (A & HA & ->).
  unfold ty_dshift at 1; rewrite shape_of_dsubst, ty_dsubst_dscons_dshift; exact (H n A HA).
Qed.

(** * Formation *)

Lemma glued_W_path phi Gamma A a0 a1 :
  wf_ty phi Gamma (TPath A a0 a1) ->
  glued_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  glued_has_ty phi Gamma a0 (ty_dsubst1 d0 A) ->
  glued_has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
  glued_wf_ty phi Gamma (TPath A a0 a1).
Proof.
  intros HW HA H0 H1; apply glued_wf_ty_intro; intros Delta tau rho delta Hg.
  pose proof (glue_env_wf_ty _ _ _ _ _ _ Hg _ HW) as HW'.
  cbn [shape_of ty_dsubst ty_subst] in HW' |- *.
  apply rglue_ty_path_intro; [exact HW' | intros r | intros n | intros n].
  - rewrite ty_line_inst; exact (glue_ty_base _ _ _ _ _ _ (HA _ _ _ _ (glue_env_line r _ _ _ _ _ _ Hg))).
  - pose proof (H0 _ _ _ _ Hg n) as G.
    rewrite shape_of_dsubst1, ty_dsubst_dsubst1, ty_subst_dsubst1 in G; exact G.
  - pose proof (H1 _ _ _ _ Hg n) as G.
    rewrite shape_of_dsubst1, ty_dsubst_dsubst1, ty_subst_dsubst1 in G; exact G.
Qed.

(** * Abstraction and application *)

Lemma glued_T_plam phi Gamma A t a0 a1 :
  has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  glued_has_ty phi Gamma (plam t) (TPath A a0 a1).
Proof.
  intros HT Ht; apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_bot _ _ _ _ _ _ _ _ _ Hg HT) |].
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ HT) as Hp.
  cbn [shape_of ty_dsubst ty_subst tm_dsubst tm_subst] in Hp |- *.
  eapply rglue_req.
  { apply (req_path _ (fun r => eval n t rho (dscons r delta) dvar)); intros r.
    refine (eval_ext _ _ _ _ _ _ _ _ dvar).
    - intros k z; apply rrel_req, (proj1 (proj2 (proj2 Hg))); intros i; reflexivity.
    - intros [| i]; [reflexivity | apply dsubst_id]. }
  apply rglue_path_intro; [exact Hp |]; intros r [| m].
  - apply rglue_bot; [now rewrite shape_of_dsubst1, shape_of_subst, shape_of_dsubst |].
    exact (T_papp _ _ _ _ _ _ r Hp).
  - pose proof (glued_at _ _ _ _ _ _ _ _ n Ht (glue_env_line r _ _ _ _ _ _ Hg)) as G.
    pose proof (T_papp _ _ _ _ _ _ r Hp) as Hpa.
    pose proof (E_path_beta _ _ _ _ _ _ r Hp) as Hb.
    rewrite ty_line_inst in Hpa, Hb |- *; rewrite tm_line_inst in Hb.
    exact (rglue_tm_eq _ _ _ _ _ _ G (E_sym _ _ _ _ _ Hb) Hpa).
Qed.

Lemma glued_T_papp phi Gamma A a0 a1 t r :
  glued_has_ty phi Gamma t (TPath A a0 a1) -> has_ty phi Gamma (papp t r) (ty_dsubst1 r A) ->
  glued_has_ty phi Gamma (papp t r) (ty_dsubst1 r A).
Proof.
  intros Ht Htr; apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_bot _ _ _ _ _ _ _ _ _ Hg Htr) |].
  pose proof (glued_at _ _ _ _ _ _ _ _ n Ht Hg) as Gt.
  cbn [shape_of ty_dsubst ty_subst] in Gt.
  pose proof (proj2 Gt (dsubst delta r) n) as G.
  rewrite shape_of_dsubst1, ty_dsubst_dsubst1, ty_subst_dsubst1; cbn [tm_dsubst tm_subst eval].
  rewrite dsubst_id; exact G.
Qed.
