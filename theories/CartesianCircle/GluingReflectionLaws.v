(** Laws used by reflection and reification for C3's gluing relation
    (GluingReflection.v), beside the laws of the canonical form of a
    cofibration, readback's cofibration of a Glue type, in
    CartesianInterval's FacesCanon.v: a system read back at the faces'
    stages is related to a term ([nfsys_of]) when its entries are
    related to the term's instances; a typed term is glued to the
    reading out of fuel at a glued type's shape, at the circle by
    [gs1_bot]; and the [unglue] of a term glued at a Glue type is glued
    to the reading of [unglue], where the cofibration holds through the
    equivalence's function. Part (d6c5) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingReflectionLaws.v
    (CartesianGlue), with the case at the circle, and beside C1c's
    GluingReflection.v (CartesianPiSigma), which glues readings out of
    fuel by reflecting the term itself, where here reflection needs a
    neutral normal form. The base of an [unglue] ([glued_unglue_at]) is
    moved here from C2's GluingReflection.v, and stated at the stages
    of a property closed under further stages ([rglued_unglue_at]),
    for a composition's tube (part (l4c2a) of
    docs/plans/c3-plainness.md).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingTypeParts, CartesianCircle.NfOf,
    CartesianCircle.EvalStage, CartesianCircle.Presupposition,
    CartesianInterval.FacesCanon, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon InstanceLaws StageDecisions.
From Loquat.CartesianCircle Require Export GluingTypeParts NfOf.
From Loquat.CartesianCircle Require Import EvalStage Presupposition.
Import ListNotations.

(** * Systems read back *)

(** A system read back at the faces' stages is related to a term when
    each of its entries is related to the term's instance at its face. *)
Lemma rbsys_nfsys Gamma T u rb es s :
  (forall e, In e es -> proper e = true) ->
  (forall e n, In e es -> rb e = Some n ->
     nf_of (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T) (tm_dsubst (face_mgu e) u) n) ->
  rbsys rb es = Some s -> nfsys_of Gamma T u (fun c => c) face_mgu es s.
Proof.
  revert s; induction es as [| e es IH]; intros s Hp He Hs; cbn [rbsys] in Hs.
  - injection Hs as <-; apply ns_nil.
  - destruct (rb e) as [n |] eqn:Hn; [| discriminate].
    destruct (rbsys rb es) as [s' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply ns_cons; [now apply Hp; left | exact (He e n (or_introl eq_refl) Hn) |].
    apply IH; [intros e' H; apply Hp; now right | intros e' n' H; apply He; now right | reflexivity].
Qed.

(** * Out of fuel at a glued type *)

(** A typed term is glued to the reading out of fuel at a glued type's
    shape. *)
Lemma rglued_ty_bot s : forall Delta T A rho delta u,
  glued_ty s Delta T A rho delta -> has_ty [] Delta u T -> rglued s Delta T u RBot.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c0 s1 IH1 s2 IH2 |];
    intros Delta T A rho delta u G Hu;
    pose proof (glued_ty_base _ _ _ _ _ _ G) as G0;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | c T1 f B |],
      A as [| A1 A2 | A1 A2 | A1 a0 a1 | a A1 g B' |];
    destruct G0 as [HT G0]; try contradiction; cbn [rglued]; split; try exact Hu.
  - split; [exact I | intros t Ht; discriminate].
  - intros xi Delta' Hxi HD b x Hxr Hx n.
    replace (vapp n (rd_ren xi RBot) x) with RBot by (destruct n; reflexivity).
    apply (IH2 _ _ _ _ _ _ (glued_ty_fam true _ _ _ _ _ _ _ _ _ _ _ _ _ G Hxi HD Hxr Hx)).
    exact (T_app _ _ _ _ _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu) (glued_typed _ _ _ _ _ Hx)).
  - split; [exact (IH1 _ _ _ _ _ _ (glued_ty_dom0 false _ _ _ _ _ _ _ _ _ G) (T_fst _ _ _ _ _ Hu)) |].
    intros xi Delta' Hxi HD x Hxr Hx.
    apply (IH2 _ _ _ _ _ _ (glued_ty_fam false _ _ _ _ _ _ _ _ _ _ _ _ _ G Hxi HD Hxr Hx)).
    exact (T_snd _ _ _ _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu)).
  - intros r n; replace (vpapp n RBot r) with RBot by (destruct n; reflexivity).
    exact (IH1 _ _ _ _ _ _ (glued_ty_at _ _ _ _ _ _ _ _ _ _ r G) (T_papp _ _ _ _ _ _ r Hu)).
  - destruct (decide [] c) eqn:Hc.
    + apply (IH1 _ _ _ _ _ _ (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hc)).
      apply (T_conv _ _ _ _ _ Hu), TE_glue_face; [exact HT | exact (decide_sound _ _ Hc)].
    + apply (IH2 _ _ _ _ _ _ (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)).
      destruct (wf_glue_inv _ _ _ _ _ _ HT) as (_ & _ & Hf).
      exact (T_unglue _ _ _ _ _ _ _ Hf Hu).
  - exact (gs1_bot _ _ Hu).
Qed.

(** * The base of a glued element of a Glue type *)

(** The [unglue] of a term glued at a glued Glue type, at the stages
    of a property closed under further stages, is glued there to the
    reading [unglue] gives where the cofibration does not hold: the
    reading's base, or, where it holds, the equivalence's function
    applied ([glued_ty_equiv]). *)
Lemma rglued_unglue_at (P : stage -> Prop) c0 s1 s2 Delta c T1 f B a A1 g B' rho delta u v m
  sigma :
  (forall tau tau', P tau -> P (dcomp tau' tau)) ->
  shape_skel s1 = shape_skel (shape_of T1) -> shape_skel s2 = shape_skel (shape_of B) ->
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  (forall tau, P tau -> rglued (SGlue c0 s1 s2) (dctx tau Delta) (ty_dsubst tau (TGlue c T1 f B))
     (tm_dsubst tau u) (v tau)) ->
  vrel v v -> P sigma ->
  rglued s2 (dctx sigma Delta) (ty_dsubst sigma B) (tm_dsubst sigma (unglue c f u))
    (vunglue_at m a rho delta (eval m g rho delta) v sigma).
Proof.
  intros HP Hs1 Hs2 G Hu Hv Hps.
  pose proof (glued_ty_dsubst sigma _ _ _ _ _ _ G) as Gs; cbn [ty_dsubst] in Gs.
  destruct (glued_ty_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs) as [Hca' Hac'].
  pose proof (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs) as GBs.
  assert (Hs1' : shape_skel s1 = shape_skel (shape_of (ty_dsubst sigma T1)))
    by (now rewrite shape_skel_of_dsubst).
  assert (Hs2' : shape_skel s2 = shape_skel (shape_of (ty_dsubst sigma B)))
    by (now rewrite shape_skel_of_dsubst).
  destruct (Hu sigma Hps) as [Hus H]; cbn [ty_dsubst] in H, Hus.
  destruct (wf_glue_inv _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Hus)) as (_ & _ & Hf).
  pose proof (T_unglue _ _ _ _ _ _ _ Hf Hus) as Hug.
  destruct m as [| m']; [exact (rglued_ty_bot _ _ _ _ _ _ _ GBs Hug) |].
  cbn [vunglue_at]; rewrite <- (decide_agree _ _ Hca' Hac').
  destruct (decide [] (csubst sigma c)) eqn:Hcs; [| exact H].
  pose proof (glued_ty_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ (S m') Hs1' Hs2' Gs Hcs) as Heq.
  assert (Hu1 : glued s1 (dctx sigma Delta) (ty_dsubst sigma T1) (tm_dsubst sigma u)
                  (vshift sigma v)).
  { intros tau; destruct (Hu _ (HP _ tau Hps)) as [_ H'].
    assert (Hct : decide [] (csubst (dcomp tau sigma) c) = true)
      by (rewrite <- (decide_dsubst tau _ Hcs); unfold dcomp; rewrite csubst_comp; reflexivity).
    rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp; cbn [ty_dsubst] in H'.
    rewrite Hct in H'; exact H'. }
  pose proof (Heq dvar) as Heq0; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Heq0.
  pose proof (rglued_app _ _ _ _ _ _ _ _ _ m' Heq0 (vrel_shift _ _ _ _ Hv (seq_refl _)) Hu1)
    as Happ.
  rewrite ty_subst1_shift in Happ.
  eapply rglued_req.
  { apply rrel_req, (proj1 (proj2 (proj2 (eval_vrel m')))).
    - apply rrel_fst, eval_stage, (proj1 G).
    - apply vrel_shift; [exact Hv | apply seq_refl]. }
  refine (rglued_tm_eq _ _ _ _ _ _ Hs2' Happ _ Hug).
  exact (E_sym _ _ _ _ _ (E_unglue_face _ _ _ _ _ _ _ Hus (decide_sound _ _ Hcs))).
Qed.

(** At every stage. *)
Lemma glued_unglue_at c0 s1 s2 Delta c T1 f B a A1 g B' rho delta u v m :
  shape_skel s1 = shape_skel (shape_of T1) -> shape_skel s2 = shape_skel (shape_of B) ->
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  glued (SGlue c0 s1 s2) Delta (TGlue c T1 f B) u v -> vrel v v ->
  glued s2 Delta B (unglue c f u) (vunglue_at m a rho delta (eval m g rho delta) v).
Proof.
  intros Hs1 Hs2 G Hu Hv sigma.
  exact (rglued_unglue_at (fun _ => True) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m sigma
    (fun _ _ _ => I) Hs1 Hs2 G (fun tau _ => Hu tau) Hv I).
Qed.
