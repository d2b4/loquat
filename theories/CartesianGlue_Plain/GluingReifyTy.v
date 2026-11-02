(** Reification of types for C2-Plain's gluing relation (Gluing.v): a
    glued type (GluingTypes.v) is related to its readback, whenever
    defined, by the normal forms of types of NfOf.v ([nfty_of]), Glue
    types with their parts included, as (a′)'s readback writes them. At
    a Glue type off its cofibration, its [T] is read at the faces'
    unifiers, where the cofibration holds and [T] is glued; each open
    term of its equivalence is read under the binder of its argument,
    whose variable is reflected and glued ([glued_reflect_var]), so the
    open term is glued to its value there ([open_glued]) and reified
    ([glued_reify]). Part (q4) of the experiment "Soundness of (a′) on
    C2-Plain" (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's GluingReifyTy.v
    (CartesianGlue), and through it C1c's [glue_reify_ty] in its
    GluingReflection.v (CartesianPiSigma). Departure: C2's covers only
    types with no Glue type, whose readback loses a Glue type's parts;
    here the parts are read back and reified, the open terms of the
    equivalence as C1c and C2 read back a family under its domain's
    variable.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.GluingReflection,
    CartesianGlue_Plain.EvalSimilar, CartesianGlue_Plain.EvalStage,
    CartesianGlue_Plain.Stability, CartesianGlue.ContextLaws,
    CartesianGlue.SyntaxLaws, CartesianGlue.SubstLaws,
    CartesianInterval.Faces, CartesianInterval.FacesCanon,
    CartesianInterval.StageDecisions, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Faces FacesCanon StageDecisions Decision.
From Loquat.CartesianGlue_Plain Require Export GluingReflection.
From Loquat.CartesianGlue_Plain Require Import EvalSimilar EvalStage Stability.
From Loquat.CartesianGlue Require Import ContextLaws SyntaxLaws SubstLaws.
Import ListNotations.

(** * The open terms of a glued Glue type *)

Lemma glued_ty_open Delta c T1 f g B a A1 f' g' B' rho delta :
  glued_ty Delta (TGlue c T1 (qeqv f g) B) (TGlue a A1 (qeqv f' g') B') rho delta ->
  decide [] c = true -> forall sigma,
  open_glued (dctx sigma Delta) (ty_dsubst sigma T1) (ty_dsubst sigma B) (tm_dsubst sigma f)
    (venv sigma rho) (dcomp sigma delta) f' /\
  open_glued (dctx sigma Delta) (ty_dsubst sigma B) (ty_dsubst sigma T1) (tm_dsubst sigma g)
    (venv sigma rho) (dcomp sigma delta) g'.
Proof.
  intros G Hc sigma; pose proof (proj2 G sigma) as H; cbn [ty_dsubst rglued_ty] in H.
  destruct H as (_ & _ & _ & _ & f0 & g0 & f0' & g0' & Ef & Ef' & H).
  unfold qeqv in Ef, Ef'; cbn in Ef; injection Ef as <- <-; injection Ef' as <- <-.
  exact (proj2 (H (decide_dsubst sigma _ Hc))).
Qed.

(** An open term glued to its value at every stage is related to its
    readback under the binder of its argument. *)
Lemma glued_reify_open Delta T B f A1 B' f' rho delta n k :
  wf_ty [] Delta T -> glued_ty Delta T A1 rho delta -> glued_ty Delta B B' rho delta ->
  (forall sigma, open_glued (dctx sigma Delta) (ty_dsubst sigma T) (ty_dsubst sigma B)
                   (tm_dsubst sigma f) (venv sigma rho) (dcomp sigma delta) f') ->
  readback_open n A1 B' f' rho delta = Some k -> nf_of (T :: Delta) (ty_ren S B) f k.
Proof.
  intros HT GT GB Hop Hk.
  destruct n as [| n]; [discriminate |]; cbn [readback_open] in Hk; rewrite readback_wk in Hk.
  pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HT) HT) as HD.
  pose proof (glued_ty_ren S _ _ _ _ _ _ (ren_ok_shift _ _) HD GT) as GT'.
  set (x := vreflect A1 (renv S rho) delta (var 0)) in Hk.
  assert (Hx : glued (T :: Delta) (ty_ren S T) (var 0) x).
  { apply glued_reflect_var with (1 := GT'), T_var; [exact HD | constructor]. }
  pose proof (vrel_reflect A1 _ _ delta delta (var 0) (erel_renv S _ _ (proj1 GT)) (seq_refl _))
    as Hxr; fold x in Hxr.
  pose proof (erel_econs _ _ _ _ Hxr (erel_renv S _ _ (proj1 GT))) as Her.
  refine (glued_reify _ _ _ _ _ _ _ _ _ (glued_ty_ren S _ _ _ _ _ _ (ren_ok_shift _ _) HD GB) _
    (proj1 (eval_vrel n) f' _ _ _ _ Her (seq_refl _)) Hk).
  intros sigma.
  assert (Hxs : glued (ty_dsubst sigma T :: dctx sigma Delta) (ty_ren S (ty_dsubst sigma T))
                  (var 0) (vshift sigma x)).
  { pose proof (glued_dsubst sigma _ _ _ _ Hx) as H; rewrite ty_dsubst_ren in H; exact H. }
  pose proof (Hop sigma S _ (ren_ok_shift _ _) (wf_ctx_dsubst0 sigma _ HD) (var 0) (vshift sigma x)
    n (vrel_shift _ _ _ _ Hxr (seq_refl _)) Hxs) as H.
  assert (Ef : forall t, tm_subst (scons (var 0) (fun k => var (S k))) t = t).
  { intros t; rewrite (tm_subst_ext t _ var); [apply tm_subst_id | intros [| j]; reflexivity]. }
  rewrite Ef in H; rewrite ty_dsubst_ren.
  eapply rglued_req; [| exact H].
  apply req_trans with (eval n f' (venv sigma (econs x (renv S rho))) (dcomp sigma delta) dvar).
  - apply rrel_req, eval_stage, Her.
  - apply (eval_ext n f'); [intros [| j] s; apply req_refl | apply seq_refl].
Qed.

(** * Systems of types read back *)

Lemma rbsys_ty_nftysys Gamma T rb es S0 :
  (forall e, In e es -> proper e = true) ->
  (forall e X, In e es -> rb e = Some X ->
     nfty_of (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) X) ->
  rbsys_ty rb es = Some S0 -> nftysys_of Gamma T es S0.
Proof.
  revert S0; induction es as [| e es IH]; intros S0 Hp He Hs; cbn [rbsys_ty] in Hs.
  - injection Hs as <-; apply nts_nil.
  - destruct (rb e) as [X |] eqn:HX; [| discriminate].
    destruct (rbsys_ty rb es) as [S' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply nts_cons; [now apply Hp; left | exact (He e X (or_introl eq_refl) HX) |].
    apply IH; [intros e' H; apply Hp; now right | intros e' X' H; apply He; now right | reflexivity].
Qed.

(** * Reification of types *)

Theorem glued_reify_ty m : forall T, ty_size T <= m ->
  forall Delta A rho delta n T', glued_ty Delta T A rho delta ->
  readback_ty n A rho delta = Some T' -> nfty_of Delta T T'.
Proof.
  induction m as [| m IH]; intros T Hm Delta A rho delta n T' G Hr;
    [destruct T; cbn in Hm; lia |].
  pose proof (glued_ty_base _ _ _ _ _ G) as G0.
  destruct T as [| | | | c T1 e0 B], A as [| | | | a A1 e' B']; destruct G0 as [HT G0];
    try contradiction; (destruct n as [| n]; [discriminate |]).
  - cbn in Hr; injection Hr as <-; exact (nt_bool _ (wf_ty_wf_ctx _ _ _ HT)).
  - destruct G0 as (Hca & Hac & _ & f & g & f' & g' & -> & -> & _).
    cbn [readback_ty] in Hr; rewrite <- (decide_agree _ _ Hca Hac) in Hr.
    destruct (decide [] c) eqn:Hc.
    + pose proof (TE_glue_face _ _ _ _ _ _ HT (decide_sound _ _ Hc)) as EG.
      exact (nt_conv _ _ _ _ (IH T1 ltac:(cbn in Hm; lia) _ _ _ _ _ _
        (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ G Hc) Hr) (TE_sym _ _ _ _ EG)).
    + assert (Hx : decide [] (csubst delta a) = false)
        by now rewrite <- (decide_agree _ _ Hca Hac).
      unfold qeqv in Hr; cbv beta iota in Hr.
      destruct (rbsys_ty _ _) as [T0 |] eqn:ET; [| discriminate].
      destruct (rbsys (fun p => readback_open n A1 B' f' _ _) _) as [f0 |] eqn:Ef;
        [| discriminate].
      destruct (rbsys (fun p => readback_open n B' A1 g' _ _) _) as [g0 |] eqn:Eg;
        [| discriminate].
      destruct (readback_ty n B' _ _) as [B0 |] eqn:EB; [| discriminate].
      injection Hr as <-.
      destruct (ccanon_entails _ _ Hca Hac Hx) as [H1 H2].
      assert (Hcp : forall p, In p (faces (csubst delta a)) ->
                      decide [] (csubst (face_mgu p) c) = true).
      { intros p Hp; exact (decide_complete _ _ (face_holds _ _ _ H2 Hp (faces_proper _ _ Hp))). }
      apply (nt_glue _ _ _ _ _ _ _ _ _ _ _ HT (decide_false_not _ _ Hc) H1 H2).
      * refine (rbsys_ty_nftysys _ _ _ _ _ (faces_proper _) _ ET).
        intros p X Hp EX.
        pose proof (glued_ty_dsubst (face_mgu p) _ _ _ _ _ G) as Gp; cbn [ty_dsubst] in Gp.
        refine (IH (ty_dsubst (face_mgu p) T1) _ _ _ _ _ _ _
          (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ Gp (Hcp p Hp)) EX).
        rewrite ty_size_dsubst; cbn in Hm; lia.
      * refine (rbsys_nfsys _ _ _ _ _ _ (faces_proper _) _ Ef).
        intros p k Hp Ek.
        pose proof (glued_ty_dsubst (face_mgu p) _ _ _ _ _ G) as Gp; cbn [ty_dsubst] in Gp.
        pose proof (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ Gp (Hcp p Hp)) as GTp.
        rewrite ty_dsubst_ren.
        refine (glued_reify_open _ _ _ _ A1 B' f' _ _ _ _
          (rglued_ty_wf _ _ _ _ _ (glued_ty_base _ _ _ _ _ GTp)) GTp
          (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ Gp) _ Ek).
        exact (fun sigma => proj1 (glued_ty_open (dctx (face_mgu p) Delta) (csubst (face_mgu p) c)
          (ty_dsubst (face_mgu p) T1) (tm_dsubst (face_mgu p) f) (tm_dsubst (face_mgu p) g)
          (ty_dsubst (face_mgu p) B) a A1 f' g' B' _ _ Gp (Hcp p Hp) sigma)).
      * refine (rbsys_nfsys _ _ _ _ _ _ (faces_proper _) _ Eg).
        intros p k Hp Ek.
        pose proof (glued_ty_dsubst (face_mgu p) _ _ _ _ _ G) as Gp; cbn [ty_dsubst] in Gp.
        pose proof (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ Gp) as GBp.
        rewrite ty_dsubst_ren.
        refine (glued_reify_open _ _ _ _ B' A1 g' _ _ _ _
          (rglued_ty_wf _ _ _ _ _ (glued_ty_base _ _ _ _ _ GBp)) GBp
          (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ Gp (Hcp p Hp)) _ Ek).
        exact (fun sigma => proj2 (glued_ty_open (dctx (face_mgu p) Delta) (csubst (face_mgu p) c)
          (ty_dsubst (face_mgu p) T1) (tm_dsubst (face_mgu p) f) (tm_dsubst (face_mgu p) g)
          (ty_dsubst (face_mgu p) B) a A1 f' g' B' _ _ Gp (Hcp p Hp) sigma)).
      * exact (IH B ltac:(cbn in Hm; lia) _ _ _ _ _ _
          (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ G) EB).
Qed.

Corollary glued_reify_ty_of Delta T A rho delta n T' :
  glued_ty Delta T A rho delta -> readback_ty n A rho delta = Some T' -> nfty_of Delta T T'.
Proof. exact (glued_reify_ty _ T (le_n _) Delta A rho delta n T'). Qed.
