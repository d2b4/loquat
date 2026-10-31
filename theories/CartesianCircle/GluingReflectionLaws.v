(** Laws used by reflection and reification for C3's gluing relation
    (GluingReflection.v): cofibrations that entail each other are
    decided alike, and one that does not hold entails its canonical
    form, readback's cofibration of a Glue type, and is entailed by it;
    a system read back at the faces' stages is related to a term
    ([nfsys_of]) when its entries are related to the term's instances;
    a typed term is glued to the reading out of fuel at a glued type's
    shape, at the circle by [gs1_bot]; and the [unglue] of a term glued
    at a Glue type is glued to the reading of [unglue], where the
    cofibration holds through the equivalence's function. Part (d6c5)
    of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingReflectionLaws.v
    (CartesianGlue), with the case at the circle, and beside C1c's
    GluingReflection.v (CartesianPiSigma), which glues readings out of
    fuel by reflecting the term itself, where here reflection needs a
    neutral normal form. The base of an [unglue] ([glued_unglue_at]) is
    moved here from C2's GluingReflection.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingTypeParts, CartesianCircle.NfOf,
    CartesianCircle.EvalStage, CartesianCircle.Presupposition,
    CartesianInterval.Faces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianCircle Require Export GluingTypeParts NfOf.
From Loquat.CartesianCircle Require Import EvalStage Presupposition.
Import ListNotations.

(** * Cofibrations entailing each other *)

(** Cofibrations that entail each other are decided alike. *)
Lemma decide_agree c x : entails [c] x -> entails [x] c -> decide [] c = decide [] x.
Proof.
  intros H1 H2; destruct (decide [] c) eqn:Hc, (decide [] x) eqn:Hx; try reflexivity; exfalso.
  - rewrite (decide_complete _ _ (entails_cut _ _ _ (decide_sound _ _ Hc) H1)) in Hx; discriminate.
  - rewrite (decide_complete _ _ (entails_cut _ _ _ (decide_sound _ _ Hx) H2)) in Hc; discriminate.
Qed.

(** A cofibration entailing one that does not hold, and entailed by
    it, entails its canonical form and is entailed by it. *)
Lemma ccanon_entails c x : entails [c] x -> entails [x] c -> decide [] x = false ->
  entails [c] (ccanon x) /\ entails [ccanon x] c.
Proof.
  intros Hcx Hxc Hx; split.
  - apply (entails_cut _ _ _ Hcx); apply (entails_weaken _ _ (faces_cover _ Hx)).
    intros y [<- | []]; now left.
  - apply (entails_cut _ x).
    + apply (disj_elim _ _ _ (entails_head _ _)); intros e He.
      apply (entails_weaken _ _ (faces_sound _ _ He)); intros y [<- | []]; now left.
    + apply (entails_weaken _ _ Hxc); intros y [<- | []]; now left.
Qed.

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

(** The [unglue] of a term glued at a glued Glue type is glued to the
    reading [unglue] gives where the cofibration does not hold: the
    reading's base, or, where it holds, the equivalence's function
    applied ([glued_ty_equiv]). *)
Lemma glued_unglue_at c0 s1 s2 Delta c T1 f B a A1 g B' rho delta u v m :
  shape_skel s2 = shape_skel (shape_of B) ->
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  glued (SGlue c0 s1 s2) Delta (TGlue c T1 f B) u v -> vrel v v ->
  glued s2 Delta B (unglue c f u) (vunglue_at m a rho delta (eval m g rho delta) v).
Proof.
  intros Hs2 G Hu Hv sigma.
  pose proof (glued_typed _ _ _ _ _ Hu) as Hu0.
  pose proof (has_ty_wf_ty _ _ _ _ Hu0) as HT.
  pose proof (glued_ty_dsubst sigma _ _ _ _ _ _ G) as Gs; cbn [ty_dsubst] in Gs.
  destruct (glued_ty_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs) as [Hca' Hac'].
  pose proof (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs) as GBs.
  assert (Hs2' : shape_skel s2 = shape_skel (shape_of (ty_dsubst sigma B)))
    by (now rewrite shape_skel_of_dsubst).
  destruct (wf_glue_inv _ _ _ _ _ _ HT) as (_ & _ & Hf).
  pose proof (has_ty_dsubst sigma _ _ _ (T_unglue _ _ _ _ _ _ _ Hf Hu0)) as Hug.
  destruct m as [| m']; [exact (rglued_ty_bot _ _ _ _ _ _ _ GBs Hug) |].
  cbn [vunglue_at]; rewrite <- (decide_agree _ _ Hca' Hac').
  destruct (Hu sigma) as [Hus H]; cbn [ty_dsubst] in H, Hus.
  destruct (decide [] (csubst sigma c)) eqn:Hcs; [| exact H].
  pose proof (glued_ty_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ (S m') Gs Hcs) as Heq.
  assert (Hu1 : glued s1 (dctx sigma Delta) (ty_dsubst sigma T1) (tm_dsubst sigma u)
                  (vshift sigma v)).
  { intros tau; destruct (glued_dsubst sigma _ _ _ _ _ Hu tau) as [_ H'].
    cbn [ty_dsubst] in H'; now rewrite (decide_dsubst tau _ Hcs) in H'. }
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
