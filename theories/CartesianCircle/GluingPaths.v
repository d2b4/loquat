(** The rules of path types in the semantic judgments of C3's gluing
    relation (GluingSemantic.v), as in C2: formation, abstraction over
    a dimension and application to a dimension term. A glued
    substitution is glued at every stage that extends its own by a
    dimension term, under the shifted context, as a path's body is read;
    an abstraction is glued to the path of its body's values, by path
    β, and an application to the value of the path at the dimension.
    Part (d6d1) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingPaths.v
    (CartesianGlue), unchanged but for its imports, and through it
    C1c's GluingPaths.v (CartesianPiSigma), after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §7.4
    (Definition 7.5, the semantic judgments, p. 36), with C1c's
    departure: a path's body is read at a stage extending the glued
    substitution's own. Departure from C1c: an endpoint's type is an
    instance of the line, whose shape has the line's skeleton, so the
    endpoints change shape by [rglued_skel].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingSemantic, CartesianCircle.ReadingLaws,
    CartesianCircle.ContextLaws, CartesianCircle.DimStability,
    CartesianCircle.SubstLaws, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export GluingSemantic.
From Loquat.CartesianCircle Require Import ReadingLaws ContextLaws DimStability SubstLaws.
Import ListNotations.

(** The relation at every stage sees a shape only through its
    skeleton. *)
Lemma glued_skel s s' Delta T u v :
  shape_skel s = shape_skel s' -> glued s Delta T u v -> glued s' Delta T u v.
Proof. intros E H sigma; exact (proj1 (rglued_skel _ _ _ _ _ _ E) (H sigma)). Qed.

(** * The clauses at path types *)

Lemma rglued_ty_path_intro s1 Delta T1 t0 t1 A1 a0 a1 rho delta :
  wf_ty [] Delta (TPath T1 t0 t1) ->
  (forall r, rglued_ty s1 Delta (ty_dsubst1 r T1) A1 rho (dscons r delta)) ->
  (forall n, glued s1 Delta (ty_dsubst1 d0 T1) t0 (eval n a0 rho delta)) ->
  (forall n, glued s1 Delta (ty_dsubst1 d1 T1) t1 (eval n a1 rho delta)) ->
  rglued_ty (SPath s1) Delta (TPath T1 t0 t1) (TPath A1 a0 a1) rho delta.
Proof. intros HT HL H0 H1; split; [exact HT | exact (conj HL (conj H0 H1))]. Qed.

Lemma rglued_path_intro s1 Delta T1 t0 t1 u a :
  has_ty [] Delta u (TPath T1 t0 t1) ->
  (forall r n, rglued s1 Delta (ty_dsubst1 r T1) (papp u r) (vpapp n a r)) ->
  rglued (SPath s1) Delta (TPath T1 t0 t1) u a.
Proof. intros Hu H; split; [exact Hu | exact H]. Qed.

(** * Under the binder of a dimension *)

Lemma glued_env_line r phi Gamma Delta tau rho delta :
  glued_env phi Gamma Delta tau rho delta ->
  glued_env (cshift_ctx phi) (dshift_ctx Gamma) Delta tau rho (dscons r delta).
Proof.
  intros (Hs & HD & Hr & H); split; [exact (Instances.sat_shift _ r _ Hs) |].
  split; [exact HD | split; [exact Hr |]].
  intros n B Hn; apply in_ctx_dshift_inv in Hn as (A & HA & ->).
  pose proof (H n A HA) as G; unfold ty_dshift at 1; rewrite ty_dsubst_dscons_dshift.
  refine (glued_skel _ _ _ _ _ _ _ G); unfold ty_dshift; now rewrite shape_skel_of_dsubst.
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
  pose proof (glued_env_wf_ty _ _ _ _ _ _ Hg _ HW) as HW'.
  cbn [shape_of ty_dsubst ty_subst] in HW' |- *.
  apply rglued_ty_path_intro; [exact HW' | intros r | intros n | intros n].
  - rewrite ty_line_inst.
    exact (glued_ty_base _ _ _ _ _ _ (HA _ _ _ _ (glued_env_line r _ _ _ _ _ _ Hg))).
  - pose proof (H0 _ _ _ _ Hg n) as G.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in G.
    refine (glued_skel _ _ _ _ _ _ _ G); unfold ty_dsubst1; now rewrite shape_skel_of_dsubst.
  - pose proof (H1 _ _ _ _ Hg n) as G.
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in G.
    refine (glued_skel _ _ _ _ _ _ _ G); unfold ty_dsubst1; now rewrite shape_skel_of_dsubst.
Qed.

(** * Abstraction and application *)

Lemma glued_T_plam phi Gamma A t a0 a1 :
  has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  glued_has_ty phi Gamma (plam t) (TPath A a0 a1).
Proof.
  intros HT Ht; apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg HT) |].
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ HT) as Hp.
  cbn [shape_of ty_dsubst ty_subst tm_dsubst tm_subst] in Hp |- *.
  eapply rglued_req.
  { apply (req_path _ (fun r => eval n t rho (dscons r delta) dvar)); intros r.
    refine (eval_ext _ _ _ _ _ _ _ _ dvar).
    - intros k z; apply rrel_req, (proj1 (proj2 (proj2 Hg))); intros i; reflexivity.
    - intros [| i]; [reflexivity | apply dsubst_id]. }
  apply rglued_path_intro; [exact Hp |]; intros r [| m].
  - apply rglued_bot; [unfold ty_dsubst1; now rewrite shape_skel_of_dsubst, shape_of_subst,
      shape_skel_of_dsubst |].
    exact (T_papp _ _ _ _ _ _ r Hp).
  - pose proof (glued_at _ _ _ _ _ _ _ _ n Ht (glued_env_line r _ _ _ _ _ _ Hg)) as G.
    pose proof (T_papp _ _ _ _ _ _ r Hp) as Hpa.
    pose proof (E_path_beta _ _ _ _ _ _ r Hp) as Hb.
    rewrite ty_line_inst in Hpa, Hb |- *; rewrite tm_line_inst in Hb.
    refine (rglued_tm_eq _ _ _ _ _ _ _ G (E_sym _ _ _ _ _ Hb) Hpa).
    now rewrite shape_of_subst, shape_skel_of_dsubst.
Qed.

Lemma glued_T_papp phi Gamma A a0 a1 t r :
  glued_has_ty phi Gamma t (TPath A a0 a1) -> has_ty phi Gamma (papp t r) (ty_dsubst1 r A) ->
  glued_has_ty phi Gamma (papp t r) (ty_dsubst1 r A).
Proof.
  intros Ht Htr; apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Htr) |].
  pose proof (glued_at _ _ _ _ _ _ _ _ n Ht Hg) as Gt.
  cbn [shape_of ty_dsubst ty_subst] in Gt.
  pose proof (proj2 Gt (dsubst delta r) n) as G.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1; cbn [tm_dsubst tm_subst eval].
  rewrite dsubst_id; refine (proj1 (rglued_skel _ _ _ _ _ _ _) G).
  unfold ty_dsubst1; now rewrite shape_skel_of_dsubst.
Qed.

(** * Examples *)

(** The constant path at [true] is glued to its value in the empty
    context. *)
Example glued_refl_true n :
  glued (SPath SBool) [] (TPath TBool ttrue ttrue) (plam ttrue)
    (eval n (plam ttrue) (fun _ => vtrue) dvar).
Proof.
  refine (glued_T_plam [] [] TBool ttrue ttrue ttrue _ _ _ _ _ _ glued_env_nil n).
  - apply T_plam; repeat constructor.
  - apply glued_T_true.
Qed.
