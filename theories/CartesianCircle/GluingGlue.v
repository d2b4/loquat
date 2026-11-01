(** The rules of Glue types' elements in the semantic judgments of C3's
    gluing relation (GluingSemantic.v), as in C2: [glue] and [unglue]. The
    relation's clause at a Glue type reads the type's cofibration at
    the stage (Gluing.v). Where it holds, a [glue] is glued as its part
    in [T], which it equals there ([E_glue_face]), and an [unglue] as
    the equivalence's function applied to the element, which the
    element's gluing at [T] and the equivalence's at its type give
    ([E_unglue_face]). Elsewhere a [glue] reads as its base, which its
    [unglue] equals ([E_unglue_beta]), and an [unglue] is what the
    relation asks of its argument. Part (d6d1) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingGlue.v (CartesianGlue),
    unchanged but for its imports and its example, which types its Glue
    type in place, as C3's Examples.v has no Glue types; C2's file
    follows its relation's clause at Glue types (Gluing.v) and the
    rules of Glue in Typing.v, which follow Angiuli,
    Brunerie, Coquand, Harper, Hou and Licata, Syntax and models of
    Cartesian cubical type theory, MSCS 2021, §2.11; the semantic
    judgments after Hu, Jang and Pientka, Normalization by evaluation
    for modal dependent type theory, JFP 33, 2023, §7.4 (Definition
    7.5, p. 36), as in C1c's Gluing*.v (CartesianPiSigma), which has no
    Glue types.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingSemantic,
    CartesianCircle.GluingRenaming, CartesianCircle.GluingTypeParts,
    CartesianCircle.EvalStageExt, CartesianCircle.ComGlueLaws,
    CartesianCircle.GlueTyping, CartesianCircle.Equivalences,
    CartesianCircle.Presupposition, CartesianCircle.GluingCof,
    CartesianCircle.EquivTyping, CartesianCircle.IdentityFibers,
    CartesianInterval.Decision, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Instances InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Export GluingSemantic.
From Loquat.CartesianCircle Require Import GluingRenaming GluingTypeParts EvalStageExt ComGlueLaws
  GlueTyping Equivalences EquivTyping IdentityFibers Presupposition GluingCof.
Import ListNotations.

(** Close a goal that an instance of a type has the type's skeleton. *)
Local Ltac skel := repeat rewrite ?shape_of_subst1, ?shape_of_subst, ?shape_of_ren,
  ?shape_skel_of_dsubst; reflexivity.

(** A term glued at a Glue type whose cofibration holds is glued at
    its [T]. *)
Lemma glued_glue_face c0 s1 s2 Delta c T f B u v :
  decide [] c = true -> glued (SGlue c0 s1 s2) Delta (TGlue c T f B) u v -> glued s1 Delta T u v.
Proof.
  intros Hd H sigma; specialize (H sigma); cbn [ty_dsubst rglued] in H.
  rewrite (decide_dsubst sigma c Hd) in H; exact (proj2 H).
Qed.

(** A glued substitution whose stage satisfies [a]. *)
Lemma glued_env_cof a phi Gamma Delta tau rho delta :
  glued_env phi Gamma Delta tau rho delta -> decide [] (csubst delta a) = true ->
  glued_env (a :: phi) Gamma Delta tau rho delta.
Proof.
  intros (Hs & H) Hd; exact (conj (sat_cons _ _ _ Hs (decide_sound _ _ Hd)) H).
Qed.

(** * The rule of [glue] *)

Lemma glued_T_glue phi Gamma a T f B t u :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
  tm_eq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
  glued_has_ty (a :: phi) Gamma t T -> glued_has_ty phi Gamma u B ->
  glued_has_ty phi Gamma (glue a t u) (TGlue a T f B).
Proof.
  intros HW Hu Ht Htu Gt Gu.
  pose proof (T_glue _ _ _ _ _ _ _ _ HW Hu Ht Htu) as Hg0.
  pose proof (E_unglue_beta _ _ _ _ _ _ _ _ HW Hu Ht Htu) as Eb.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Hg0) |].
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hg0) as Hg'.
  pose proof (glued_env_wf_ty _ _ _ _ _ _ Hg _ HW) as HW'.
  pose proof (glued_env_tm_eq _ _ _ _ _ _ Hg _ _ _ Eb) as Eb'.
  cbn [eval shape_of ty_dsubst ty_subst tm_dsubst tm_subst] in Hg', HW', Eb' |- *.
  rewrite (csubst_ext (dcomp dvar delta) delta a) by (intros i; apply dsubst_id).
  cbn [rglued]; split; [exact Hg' |].
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - (* Where [a] holds, the [glue] is its [T] part. *)
    pose proof (glued_at _ _ _ _ _ _ _ _ n Gt (glued_env_cof _ _ _ _ _ _ _ Hg Ed)) as G.
    pose proof (TE_glue_face _ _ _ _ _ _ HW' (decide_sound _ _ Ed)) as HT.
    pose proof (E_glue_face _ _ _ _ _ _ _ _ Hg' (decide_sound _ _ Ed)) as E.
    refine (rglued_tm_eq _ _ _ _ _ _ _ G (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ E HT))
      (T_conv _ _ _ _ _ Hg' HT)); skel.
  - (* Elsewhere its [unglue] computes to the base. *)
    pose proof (glued_at _ _ _ _ _ _ _ _ n Gu Hg) as G.
    refine (rglued_tm_eq _ _ _ _ _ _ _ G (E_sym _ _ _ _ _ Eb')
      (proj1 (tm_eq_has_ty _ _ _ _ _ Eb'))); skel.
Qed.

(** * The rule of [unglue] *)

Lemma eval_unglue n a f g rho delta :
  eval (S n) (unglue a f g) rho delta =
  vunglue_at n a rho delta (eval n f rho delta) (eval n g rho delta).
Proof. reflexivity. Qed.

Lemma vunglue_at_S n a rho delta wf g sigma :
  vunglue_at (S n) a rho delta wf g sigma =
  if decide [] (csubst (dcomp sigma delta) a) then vapp n (vfst (wf sigma)) (vshift sigma g)
  else vunglue (g sigma).
Proof. reflexivity. Qed.

Lemma glued_T_unglue phi Gamma a T f B g :
  has_ty (a :: phi) Gamma f (equiv T B) -> has_ty phi Gamma g (TGlue a T f B) ->
  glued_has_ty (a :: phi) Gamma f (equiv T B) -> glued_has_ty phi Gamma g (TGlue a T f B) ->
  glued_has_ty phi Gamma (unglue a f g) B.
Proof.
  intros Hf Hg0 Gf Gg.
  pose proof (T_unglue _ _ _ _ _ _ _ Hf Hg0) as Hu0.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| [| n]];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Hu0)
    | apply rglued_bot; [skel | exact (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hu0)] |].
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hg0) as Hg'.
  pose proof (glued_at _ _ _ _ _ _ _ _ (S n) Gg Hg) as G.
  rewrite eval_unglue, vunglue_at_S.
  cbn [shape_of ty_dsubst ty_subst tm_dsubst tm_subst] in Hg', G |- *.
  rewrite (csubst_ext (dcomp dvar delta) delta a) by (intros i; apply dsubst_id).
  destruct G as [_ G].
  destruct (decide [] (csubst delta a)) eqn:Ed; [| exact G].
  (* Where [a] holds, the equivalence's function applied. *)
  pose proof (glued_at _ _ _ _ _ _ _ _ (S n) Gf (glued_env_cof _ _ _ _ _ _ _ Hg Ed)) as F.
  rewrite ty_dsubst_equiv, ty_subst_equiv in F.
  pose proof (Gg _ _ _ _ Hg (S n)) as Gg1; cbn [ty_dsubst ty_subst shape_of] in Gg1.
  pose proof (glued_glue_face _ _ _ _ _ _ _ _ _ _ Ed Gg1) as Gg2.
  pose proof (proj1 (eval_vrel (S n)) g rho rho delta delta (proj1 (proj2 (proj2 Hg)))
    (seq_refl _)) as Hx.
  pose proof (rglued_app _ _ _ _ _ _ _ _ (vshift dvar (eval (S n) g rho delta)) n
    (proj1 (proj2 F)) Hx Gg2) as R.
  rewrite ty_subst1_shift in R.
  pose proof (E_unglue_face _ _ _ _ _ _ _ Hg' (decide_sound _ _ Ed)) as E.
  refine (rglued_tm_eq _ _ _ _ _ _ _ (proj1 (rglued_skel _ (shape_of B) _ _ _ _ _) R)
    (E_sym _ _ _ _ _ E) (proj1 (tm_eq_has_ty _ _ _ _ _ E))); skel.
Qed.

(** * Examples *)

(** [glue [0 = 1 ↦ abort] true] is glued to its value in the empty
    context, at [bool] glued to itself along [0 = 1], as C2's
    [Examples.v] types it. *)
Example glued_glue_true n :
  glued (shape_of (TGlue cbot TBool abort TBool)) [] (TGlue cbot TBool abort TBool)
    (glue cbot abort ttrue) (eval n (glue cbot abort ttrue) (fun _ => vtrue) dvar).
Proof.
  assert (HB : forall phi, wf_ty phi [] TBool) by (intros; apply W_bool, C_nil).
  assert (He : forall phi, has_ty (cbot :: phi) [] abort (equiv TBool TBool)).
  { intros phi; apply T_abort; [apply entails_head |].
    exact (proj1 (ty_eq_wf_ty _ _ _ _ (equiv_eq _ _ _ _ _ _ (HB _) (HB _)
      (TE_refl _ _ _ (HB _)) (TE_refl _ _ _ (HB _))))). }
  assert (Ha : has_ty [cbot] [] abort TBool) by (apply T_abort; [apply entails_head | apply HB]).
  assert (HG : wf_ty [] [] (TGlue cbot TBool abort TBool))
    by (apply W_glue; [apply HB | apply HB | apply He]).
  refine (glued_T_glue [] [] cbot TBool abort TBool abort ttrue HG (T_true _ _ (C_nil _)) Ha _ _
    (glued_T_true _ _) [] var _ _ glued_env_nil n).
  - apply tm_eq_absurd; [apply entails_head | | apply T_true, C_nil].
    eapply app_at; [apply (T_fst _ _ _ _ _ (He [])) | exact Ha | reflexivity].
  - apply glued_T_abort, entails_head.
Qed.
