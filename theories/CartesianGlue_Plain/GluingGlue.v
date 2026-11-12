(** The rules of Glue types, [glue] and [unglue] in the semantic
    judgments of C2-Plain's gluing relation (GluingSemantic.v). A Glue
    type is glued to its closure when its base is, and, at a stage
    where its cofibration holds, its partial type is and each open term
    of its equivalence sends glued arguments to terms glued to its
    values ([open_glued], GluingTypes.v): the glued judgment of an open
    term, at the glued substitution renamed and extended by the
    argument. [glue] is its partial term where the cofibration holds
    and computes to its base under [unglue] elsewhere; [unglue] is
    glued by [glued_unglue_at] (GluingReflection.v). Part (q5) of the
    experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's GluingGlue.v and
    GluingGlueType.v (CartesianGlue) for the fragment, for the Glue
    types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory, MSCS
    31, 2021, published version, §2.11 (p. 447). Departure from the
    paper: its equivalence is a function from [T] to [B] whose fibers
    are contractible; here it is a pair of open terms, one from [T] to
    [B] and one back (Typing.v), and only the first acts, in [unglue]
    and in the boundary of [glue]. Departure from C2: without Π, the
    clause of a Glue type's equivalence asks both open terms glued
    under the binder of their argument, which their own glued
    judgments give at the extended substitution.

    System: CartesianGlue_Plain. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue_Plain Require Export GluingSemantic GluingReflection.
From Loquat.CartesianGlue_Plain Require Import EvalStage.
From Loquat.CartesianGlue Require Import SyntaxLaws SubstLaws.
Import ListNotations.

(** * Open terms *)

(** An open term under a substitution, then at an argument after a
    renaming, is the open term at the renamed substitution extended by
    the argument. *)
Lemma tm_subst_open b xi tau f :
  tm_subst (scons b (fun k => var (xi k))) (tm_subst (up tau) f) =
  tm_subst (scons b (fun k => tm_ren xi (tau k))) f.
Proof.
  rewrite tm_subst_comp; apply tm_subst_ext; intros [| k]; [reflexivity |].
  cbn [up scons]; rewrite tm_subst_ren.
  rewrite <- (tm_subst_id (tau k)) at 2; rewrite tm_ren_subst; reflexivity.
Qed.

Lemma ty_subst_open b xi tau delta B :
  ty_subst (scons b (fun k => tm_ren xi (tau k))) (ty_dsubst delta (ty_ren S B)) =
  ty_ren xi (ty_subst tau (ty_dsubst delta B)).
Proof. now rewrite ty_dsubst_ren, ty_subst_ren, ty_ren_subst. Qed.

(** An open term from [T] to [B], glued under the binder of its
    argument, is glued as the open term of a glued Glue type. *)
Lemma glued_open phi Gamma a T B f Delta tau rho delta :
  glued_env phi Gamma Delta tau rho delta -> decide [] (csubst delta a) = true ->
  glued_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) ->
  open_glued Delta (ty_subst tau (ty_dsubst delta T)) (ty_subst tau (ty_dsubst delta B))
    (tm_subst (up tau) (tm_dsubst delta f)) rho delta f.
Proof.
  intros Hg Hd Gf xi Delta' Hxi HD b x n Hx Hb.
  rewrite ty_ren_subst in Hb.
  pose proof (glued_env_cons _ _ _ _ _ _ T b x
    (glued_env_ren _ _ _ _ _ _ _ _ (glued_env_cof _ _ _ _ _ _ _ Hg Hd) Hxi HD) Hx Hb) as Hg'.
  pose proof (glued_at _ _ _ _ _ _ _ _ n Gf Hg') as G.
  rewrite ty_subst_open in G; rewrite tm_subst_open; exact G.
Qed.

(** * The rule of Glue types *)

Lemma glued_W_glue phi Gamma a T f g B :
  wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
  glued_wf_ty phi Gamma B -> glued_wf_ty (a :: phi) Gamma T ->
  glued_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B) ->
  glued_has_ty (a :: phi) (B :: Gamma) g (ty_ren S T) ->
  glued_wf_ty phi Gamma (TGlue a T (qeqv f g) B).
Proof.
  intros HW GB GT Gf Gg; apply glued_wf_ty_intro; intros Delta tau rho delta Hg.
  split; [exact (glued_env_wf_ty _ _ _ _ _ _ Hg _ HW) |].
  split; [apply entails_head | split; [apply entails_head |]].
  split; [exact (glued_ty_at _ _ _ _ _ _ _ GB Hg) |].
  exists (tm_subst (up tau) (tm_dsubst delta f)), (tm_subst (up tau) (tm_dsubst delta g)), f, g.
  split; [reflexivity | split; [reflexivity |]]; intros Hd.
  split; [exact (glued_ty_at _ _ _ _ _ _ _ GT (glued_env_cof _ _ _ _ _ _ _ Hg Hd)) |].
  exact (conj (glued_open _ _ _ _ _ _ _ _ _ _ Hg Hd Gf) (glued_open _ _ _ _ _ _ _ _ _ _ Hg Hd Gg)).
Qed.

(** * The rule of [glue] *)

Lemma glued_T_glue phi Gamma a T f g B t u :
  wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
  has_ty phi Gamma u B -> has_ty (a :: phi) Gamma t T ->
  tm_eq (a :: phi) Gamma (tm_subst1 t f) u B ->
  glued_has_ty (a :: phi) Gamma t T -> glued_has_ty phi Gamma u B ->
  glued_has_ty phi Gamma (glue a t u) (TGlue a T (qeqv f g) B).
Proof.
  intros HW Hu Ht Htu Gt Gu.
  pose proof (T_glue _ _ _ _ _ _ _ _ _ HW Hu Ht Htu) as Hg0.
  pose proof (E_unglue_beta _ _ _ _ _ _ _ _ _ HW Hu Ht Htu) as Eb.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Hg0) |].
  pose proof (glued_env_has_ty _ _ _ _ _ _ Hg _ _ Hg0) as Hg'.
  pose proof (glued_env_wf_ty _ _ _ _ _ _ Hg _ HW) as HW'.
  pose proof (glued_env_tm_eq _ _ _ _ _ _ Hg _ _ _ Eb) as Eb'.
  cbn [eval ty_dsubst ty_subst tm_dsubst tm_subst] in Hg', HW', Eb' |- *.
  rewrite (csubst_ext (dcomp dvar delta) delta a) by (intros i; apply dsubst_id).
  cbn [rglued]; split; [exact Hg' |].
  destruct (decide [] (csubst delta a)) eqn:Ed.
  - (* Where [a] holds, the [glue] is its [T] part. *)
    pose proof (glued_at _ _ _ _ _ _ _ _ n Gt (glued_env_cof _ _ _ _ _ _ _ Hg Ed)) as G.
    pose proof (TE_glue_face _ _ _ _ _ _ HW' (decide_sound _ _ Ed)) as HT.
    pose proof (E_glue_face _ _ _ _ _ _ _ _ Hg' (decide_sound _ _ Ed)) as E.
    exact (rglued_tm_eq _ _ _ _ _ (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ E HT)) G).
  - (* Elsewhere its [unglue] computes to the base. *)
    exact (rglued_tm_eq _ _ _ _ _ (E_sym _ _ _ _ _ Eb') (glued_at _ _ _ _ _ _ _ _ n Gu Hg)).
Qed.

(** * The rule of [unglue] *)

Lemma glued_T_unglue phi Gamma a T f g B h :
  wf_ty phi Gamma (TGlue a T (qeqv f g) B) -> has_ty phi Gamma h (TGlue a T (qeqv f g) B) ->
  glued_wf_ty phi Gamma (TGlue a T (qeqv f g) B) ->
  glued_has_ty phi Gamma h (TGlue a T (qeqv f g) B) ->
  glued_has_ty phi Gamma (unglue a (qeqv f g) h) B.
Proof.
  intros HW Hh GW Gh Delta tau rho delta Hg [| n].
  - exact (glued_bot _ _ _
      (glued_env_has_ty _ _ _ _ _ _ Hg _ _ (T_unglue _ _ _ _ _ _ _ _ HW Hh))).
  - exact (glued_unglue_at _ _ _ (tm_subst (up tau) (tm_dsubst delta f))
      (tm_subst (up tau) (tm_dsubst delta g)) _ _ _ f g _ _ _ _ _ n (GW _ _ _ _ Hg)
      (Gh _ _ _ _ Hg n)
      (proj1 (eval_vrel n) h rho rho delta delta (proj1 (proj2 (proj2 Hg))) (seq_refl _))).
Qed.

(** * Examples *)

(** [glue [0 = 1 ↦ abort] true], at the Glue type over [bool] along
    [0 = 1] with the identity for both open terms, is glued to its
    value in the empty context. *)
Example glued_glue_true n :
  glued [] (TGlue cbot TBool (qeqv (var 0) (var 0)) TBool) (glue cbot abort ttrue)
    (eval n (glue cbot abort ttrue) (fun _ => vtrue) dvar).
Proof.
  assert (HG : wf_ctx [cbot] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
  assert (Hv : has_ty [cbot] [TBool] (var 0) TBool)
    by (apply T_var; [exact HG | apply (in_here _ TBool)]).
  assert (HW : wf_ty [] [] (TGlue cbot TBool (qeqv (var 0) (var 0)) TBool))
    by (apply W_glue; [apply W_bool, C_nil | apply W_bool, C_nil | exact Hv | exact Hv]).
  pose proof (glued_T_glue [] [] cbot TBool (var 0) (var 0) TBool abort ttrue HW
    (T_true _ _ (C_nil _)) (T_abort _ _ _ (entails_head _ _) (W_bool _ _ (C_nil _)))
    (E_sym _ _ _ _ _ (E_absurd _ _ _ _ (entails_head _ _) (T_true _ _ (C_nil _))))
    (glued_T_abort _ _ _ (entails_head _ _)) (glued_T_true _ _) [] var _ _ glued_env_nil n) as G.
  rewrite ty_dsubst_id, ty_subst_id in G; exact G.
Qed.
