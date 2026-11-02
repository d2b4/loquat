(** Reflection and reification of terms for C2-Plain's gluing relation
    (Gluing.v), at a glued type (GluingTypes.v), stated by C2-Plain's
    normal forms as a relation (NfOf.v): a term related to a neutral
    normal form is glued to the neutral's reflection at the type's
    closure, at one stage, and a term glued to a regular value is
    related to the value's readback at the closure, whenever the
    readback is defined. The two are proved together, by induction on
    the size of the type, since the parts of a Glue type are read at the
    faces' unifiers. At a Glue type whose cofibration holds, both are
    the part's; off it, reflection relates the [unglue] to the neutral
    [unglue] readback writes ([no_unglue]), along the canonical form of
    the closure's cofibration at the stage, and reification relates the
    term to a [glue] ([nf_glue]), whose system's entries are the
    readbacks at the faces' unifiers and whose base is the readback of
    the [unglue], glued through the first open term of the equivalence
    where the cofibration holds ([open_glued]). Part (q4) of the
    experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's GluingReflection.v and
    GluingReflectionLaws.v (CartesianGlue) for the fragment, after Hu,
    Jang and Pientka, Normalization by evaluation for modal dependent
    type theory, JFP 33, 2023, §7.2. Departure: the induction is on the
    size of the type, invariant under substitution of dimensions and
    renaming, not on a shape.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.GluingTypes,
    CartesianGlue_Plain.EvalStage, CartesianGlue_Plain.Stability,
    CartesianGlue.ContextLaws, CartesianGlue.SyntaxLaws,
    CartesianInterval.Faces, CartesianInterval.FacesCanon,
    CartesianInterval.StageDecisions, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Faces FacesCanon StageDecisions Decision.
From Loquat.CartesianGlue_Plain Require Export GluingTypes.
From Loquat.CartesianGlue_Plain Require Import EvalStage Stability.
From Loquat.CartesianGlue Require Import ContextLaws SyntaxLaws.
Import ListNotations.

(** * Sizes *)

Lemma ty_size_dsubst sigma A : ty_size (ty_dsubst sigma A) = ty_size A.
Proof. induction A; cbn; auto. Qed.

Lemma ty_size_ren xi A : ty_size (ty_ren xi A) = ty_size A.
Proof. induction A; cbn; auto. Qed.

(** * Parts of a glued Glue type *)

Section Parts.

Variables (Delta : list ty) (c : cof) (T1 : ty) (e : tm) (B : ty) (a : cof) (A1 : ty)
  (e' : tm) (B' : ty) (rho : nat -> val) (delta : stage).
Hypothesis G : glued_ty Delta (TGlue c T1 e B) (TGlue a A1 e' B') rho delta.

Lemma glued_ty_glue_base : glued_ty Delta B B' rho delta.
Proof.
  split; [exact (proj1 G) |]; intros sigma.
  pose proof (proj2 G sigma) as H; cbn [ty_dsubst rglued_ty] in H.
  exact (proj1 (proj2 (proj2 (proj2 H)))).
Qed.

Lemma glued_ty_part : decide [] c = true -> glued_ty Delta T1 A1 rho delta.
Proof.
  intros Hc; split; [exact (proj1 G) |]; intros sigma.
  pose proof (proj2 G sigma) as H; cbn [ty_dsubst rglued_ty] in H.
  destruct H as (_ & _ & _ & _ & f & g & f' & g' & _ & _ & H).
  exact (proj1 (H (decide_dsubst sigma _ Hc))).
Qed.

End Parts.

(** * Systems read back *)

(** A system read back at the faces' unifiers is related to a term when
    its entries are related to the term's instances. *)
Lemma rbsys_nfsys Gamma T u rb es s :
  (forall e, In e es -> proper e = true) ->
  (forall e n, In e es -> rb e = Some n ->
     nf_of (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) (tm_dsubst (face_mgu e) u) n) ->
  rbsys rb es = Some s -> nfsys_of Gamma T u es s.
Proof.
  revert s; induction es as [| e es IH]; intros s Hp He Hs; cbn [rbsys] in Hs.
  - injection Hs as <-; apply ns_nil.
  - destruct (rb e) as [n |] eqn:Hn; [| discriminate].
    destruct (rbsys rb es) as [s' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply ns_cons; [now apply Hp; left | exact (He e n (or_introl eq_refl) Hn) |].
    apply IH; [intros e' H; apply Hp; now right | intros e' n' H; apply He; now right | reflexivity].
Qed.

(** * The base of a glued element off its cofibration *)

(** The [unglue] of a term glued at a glued Glue type whose cofibration
    does not hold is glued to the value's [unglue] along the closure's
    cofibration: where the cofibration holds, through the first open
    term of the equivalence. *)
Lemma glued_unglue_at Delta c T1 f g B a A1 f' g' B' rho delta u v m :
  glued_ty Delta (TGlue c T1 (qeqv f g) B) (TGlue a A1 (qeqv f' g') B') rho delta ->
  glued Delta (TGlue c T1 (qeqv f g) B) u v -> vrel v v ->
  glued Delta B (unglue c (qeqv f g) u) (vunglue_at m a (qeqv f' g') rho delta v).
Proof.
  intros G Hu Hv sigma.
  pose proof (glued_typed _ _ _ _ Hu) as Hu0.
  pose proof (proj2 G sigma) as Gs; cbn [ty_dsubst rglued_ty] in Gs.
  destruct Gs as (HTs & Hca & Hac & _ & f0 & g0 & f0' & g0' & Ef & Ef' & GT).
  destruct (wf_glue_inv _ _ _ _ _ _ _ (rglued_ty_wf _ _ _ _ _ (glued_ty_base _ _ _ _ _ G)))
    as (_ & _ & Hf & Hg).
  pose proof (has_ty_dsubst sigma _ _ _ _ (T_unglue _ _ _ _ _ _ _ _
    (rglued_ty_wf _ _ _ _ _ (glued_ty_base _ _ _ _ _ G)) Hu0)) as Hug.
  destruct m as [| m]; [exact (rglued_bot _ _ _ Hug) |].
  cbn [vunglue_at]; rewrite <- (decide_agree _ _ Hca Hac).
  destruct (Hu sigma) as [Hus H]; cbn [ty_dsubst rglued_ty] in H, Hus.
  destruct (decide [] (csubst sigma c)) eqn:Hcs; [| exact H].
  unfold qeqv in Ef, Ef'; cbn in Ef; injection Ef as <- <-; injection Ef' as <- <-.
  destruct (GT eq_refl) as (_ & Hop & _).
  assert (Hu1 : glued (dctx sigma Delta) (ty_ren (fun k => k) (ty_dsubst sigma T1))
                  (tm_dsubst sigma u) (vshift sigma v)).
  { rewrite ty_ren_id; intros tau; destruct (glued_dsubst sigma _ _ _ _ Hu tau) as [_ H'].
    cbn [ty_dsubst rglued_ty] in H'; now rewrite (decide_dsubst tau _ Hcs) in H'. }
  pose proof (Hop _ _ (ren_ok_id _) (wf_ty_wf_ctx _ _ _ HTs) _ _ m
    (vrel_shift _ _ _ _ Hv (seq_refl _)) Hu1) as Happ.
  rewrite ty_ren_id in Happ.
  refine (rglued_req _ _ _ _
    (eval m f' (econs (vshift sigma v) (renv (fun k => k) (venv sigma rho))) (dcomp sigma delta)
       dvar) _ _).
  { exact (eval_ext m f' _ _ _ _ (env_req_cons _ _ _ (env_req_sym _ _ (env_req_renv_id _)))
      (seq_refl _) dvar). }
  apply (rglued_tm_eq _ _ (tm_subst1 (tm_dsubst sigma u) (tm_dsubst sigma f))); [| exact Happ].
  exact (E_sym _ _ _ _ _ (E_unglue_face [] (dctx sigma Delta) (csubst sigma c)
    (ty_dsubst sigma T1) (tm_dsubst sigma f) (tm_dsubst sigma g) (ty_dsubst sigma B)
    (tm_dsubst sigma u) Hus (decide_sound _ _ Hcs))).
Qed.

(** * Reflection and reification *)

Theorem glued_reflect_reify m : forall T, ty_size T <= m ->
  (forall Delta A rho delta u e, glued_ty Delta T A rho delta -> ne_of Delta u e T ->
     rglued Delta T u (rreflect A rho delta e)) /\
  (forall Delta A rho delta u v n t, glued_ty Delta T A rho delta -> glued Delta T u v ->
     vrel v v -> readback n A rho delta v = Some t -> nf_of Delta T u t).
Proof.
  induction m as [| m IH]; intros T Hm; [destruct T; cbn in Hm; lia |].
  split; intros Delta A rho delta.
  - intros u e G He.
    pose proof (glued_ty_base _ _ _ _ _ G) as G0.
    destruct T as [| | | | c T1 e0 B], A as [| | | | a A1 e' B']; destruct G0 as [HT G0];
      try contradiction.
    + split; [exact (ne_of_typed _ _ _ _ He) | split; [exact I |]].
      intros t Ht; injection Ht as <-; exact (nf_ne _ _ _ He).
    + destruct G0 as (Hca & Hac & _ & f & g & f' & g' & -> & -> & _).
      cbn [rglued rreflect]; split; [exact (ne_of_typed _ _ _ _ He) |].
      rewrite <- (decide_agree _ _ Hca Hac); destruct (decide [] c) eqn:Hc.
      * pose proof (TE_glue_face _ _ _ _ _ _ HT (decide_sound _ _ Hc)) as EG.
        refine (proj1 (IH T1 ltac:(cbn in Hm; lia)) _ _ _ _ _ _
          (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ G Hc) _).
        exact (no_conv _ _ _ _ _ _ He (E_refl _ _ _ _ (ne_of_typed _ _ _ _ He)) EG).
      * assert (Hx : decide [] (csubst delta a) = false)
          by now rewrite <- (decide_agree _ _ Hca Hac).
        destruct (ccanon_entails _ _ Hca Hac Hx) as [H1 H2].
        cbn [vunglue].
        refine (proj1 (IH B ltac:(cbn in Hm; lia)) _ _ _ _ _ _
          (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ G) _).
        exact (no_unglue _ _ _ _ _ _ _ _ _ He (decide_false_not _ _ Hc) H1 H2).
  - intros u v n t G Hu Hv Hr.
    pose proof (glued_ty_base _ _ _ _ _ G) as G0.
    pose proof (glued_typed _ _ _ _ Hu) as Hu0.
    destruct T as [| | | | c T1 e0 B], A as [| | | | a A1 e' B']; destruct G0 as [HT G0];
      try contradiction; (destruct n as [| n]; [discriminate |]).
    + pose proof (Hu dvar) as H; rewrite dctx_id, tm_dsubst_id in H.
      cbn [readback] in Hr; exact (proj2 (proj2 H) t Hr).
    + destruct G0 as (Hca & Hac & _ & f & g & f' & g' & -> & -> & _).
      cbn [readback] in Hr; rewrite <- (decide_agree _ _ Hca Hac) in Hr.
      destruct (decide [] c) eqn:Hc.
      * assert (Hu1 : glued Delta T1 u v).
        { intros sigma; destruct (Hu sigma) as [_ H]; cbn [ty_dsubst rglued] in H.
          now rewrite (decide_dsubst sigma _ Hc) in H. }
        pose proof (TE_glue_face _ _ _ _ _ _ HT (decide_sound _ _ Hc)) as EG.
        pose proof (proj2 (IH T1 ltac:(cbn in Hm; lia)) _ _ _ _ _ _ _ _
          (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ G Hc) Hu1 Hv Hr) as H1.
        exact (nf_conv _ _ _ _ _ _ H1 (E_refl _ _ _ _ (T_conv _ _ _ _ _ Hu0 EG))
          (TE_sym _ _ _ _ EG)).
      * assert (Hx : decide [] (csubst delta a) = false)
          by now rewrite <- (decide_agree _ _ Hca Hac).
        destruct (rbsys _ _) as [sy |] eqn:Es; [| discriminate].
        destruct (readback n B' _ _ _) as [b |] eqn:Eb; [| discriminate].
        injection Hr as <-.
        destruct (ccanon_entails _ _ Hca Hac Hx) as [H1 H2].
        apply (nf_glue _ _ _ _ _ _ _ _ _ _ Hu0 (decide_false_not _ _ Hc) H1 H2).
        -- refine (rbsys_nfsys _ _ _ _ _ _ (faces_proper _) _ Es).
           intros p k Hp Ek.
           assert (Hcp : decide [] (csubst (face_mgu p) c) = true).
           { exact (decide_complete _ _ (face_holds _ _ _ H2 Hp (faces_proper _ _ Hp))). }
           pose proof (glued_ty_dsubst (face_mgu p) _ _ _ _ _ G) as Gp; cbn [ty_dsubst] in Gp.
           refine (proj2 (IH (ty_dsubst (face_mgu p) T1) _) _ _ _ _ _ _ _ _
             (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ Gp Hcp) _
             (vrel_shift _ _ _ _ Hv (seq_refl _)) Ek).
           ++ rewrite ty_size_dsubst; cbn in Hm; lia.
           ++ intros sigma; destruct (glued_dsubst (face_mgu p) _ _ _ _ Hu sigma) as [_ H].
              cbn [ty_dsubst rglued] in H; now rewrite (decide_dsubst sigma _ Hcp) in H.
        -- refine (proj2 (IH B ltac:(cbn in Hm; lia)) _ _ _ _ _ _ _ _
             (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ G)
             (glued_unglue_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n G Hu Hv) _ Eb).
           apply (proj1 (proj2 (eval_vrel n))); [exact (proj1 G) | apply seq_refl | exact Hv].
Qed.

Corollary rglued_reflect Delta T A rho delta u e :
  glued_ty Delta T A rho delta -> ne_of Delta u e T -> rglued Delta T u (rreflect A rho delta e).
Proof. exact (proj1 (glued_reflect_reify _ T (le_n _)) Delta A rho delta u e). Qed.

(** A variable is glued to its reflection at every stage. *)
Corollary glued_reflect_var Delta T A rho delta k :
  glued_ty Delta T A rho delta -> has_ty [] Delta (var k) T ->
  glued Delta T (var k) (vreflect A rho delta (var k)).
Proof.
  intros G Hk sigma.
  refine (rglued_reflect _ _ _ _ _ _ _ (glued_ty_dsubst sigma _ _ _ _ _ G) _).
  exact (no_var _ _ _ (has_ty_dsubst sigma _ _ _ _ Hk)).
Qed.

Corollary glued_reify Delta T A rho delta u v n t :
  glued_ty Delta T A rho delta -> glued Delta T u v -> vrel v v ->
  readback n A rho delta v = Some t -> nf_of Delta T u t.
Proof. exact (proj2 (glued_reflect_reify _ T (le_n _)) Delta A rho delta u v n t). Qed.
