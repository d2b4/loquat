(** The gluing of C1b's Kan operation at [bool] at one stage
    (GluingReflection.v's [rglue]): a [com] whose tube is glued where
    its cofibration holds and whose base is glued is glued to its
    value. Evaluation reads it (Evaluation.v's [vcom]) as its base at its boundary, as its tube at
    the target where its cofibration holds, and otherwise as the
    constant of a tube and base that read as one constant, or as a
    stuck [com] whose tube is the system of the tube's readings at the
    unifiers of the faces of its cofibration. The term equals each, by
    the boundary rules of [com], its computation rules at [bool], and
    its congruence, through the equation of the tube and that system
    under the cofibration.

    Source: Written here, toward Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.4, the fundamental theorem, p. 36, whose proof the paper
    leaves to its Agda development), with the case analysis of
    OpenKan.v's [com_bool_nf] and the induction over faces of
    NormalSystems.v's [sys_build]. The paper has no Kan operation.
    Departure from OpenKan.v: the stuck [com]'s tube is the system of
    evaluation, whose branches are read at the unifiers of the faces,
    and not a normal system chosen by computability.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Gluing, CartesianPaths.GluingReflection,
    CartesianPaths.KanTyping, CartesianPaths.VcomNatural,
    CartesianPaths.Restriction, CartesianPaths.CtxConv,
    CartesianPaths.DimConv, CartesianInterval.Faces,
    CartesianInterval.NormalEquiv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Semantics Stability Decision Faces Unify Normal
  NormalEquiv.
From Loquat.CartesianPaths Require Import Gluing GluingReflection KanTyping VcomNatural
  Restriction CtxConv DimConv.
Import ListNotations.

(** * Faces *)

Lemma sat_entails_nil theta a : Semantics.sat theta a -> entails [] (csubst theta a).
Proof. intros H; apply entails_complete; intros sigma _; apply sat_csubst, sat_mono, H. Qed.

(** Under a face of [α], weakened by the direction of composition, the
    face's unifier, which leaves the direction alone, is entailed. *)
Lemma face_unifier_shift a e :
  In e (faces a) -> entails_unifier [cshift (eqc e)] (dup (face_mgu e)).
Proof.
  intros He k; apply entails_complete; intros sigma Hs.
  specialize (Hs _ (or_introl eq_refl)); apply sat_csubst in Hs.
  destruct k as [|k]; cbn; [reflexivity |].
  rewrite dsubst_comp; exact (eq_sym (face_mgu_factor e _ (faces_proper _ _ He) Hs k)).
Qed.

(** Two terms equal on each face of a disjunction weakened by the
    direction of composition are equal. *)
Lemma tm_eq_faces F psi Gamma t u :
  entails psi (cshift (disj F)) -> wf_ctx psi Gamma ->
  has_ty psi Gamma t TBool -> has_ty psi Gamma u TBool ->
  (forall e, In e F -> tm_eq (cshift (eqc e) :: psi) Gamma t u TBool) ->
  tm_eq psi Gamma t u TBool.
Proof.
  intros HF HG Ht Hu H; rewrite cshift_disj in HF.
  apply (tm_eq_disj _ _ _ _ _ _ HF (W_bool _ _ HG) Ht Hu).
  intros e' He'; apply in_map_iff in He' as (e & <- & He); exact (H e He).
Qed.

(** A term equal to [f e] on each face [e] equals the system of the
    [f e]. *)
Lemma tm_eq_rsys F f psi Gamma t :
  entails psi (cshift (disj F)) -> wf_ctx psi Gamma -> has_ty psi Gamma t TBool ->
  (forall e, In e F -> tm_eq (cshift (eqc e) :: psi) Gamma t (f e) TBool) ->
  tm_eq psi Gamma t (rsys F f) TBool.
Proof.
  revert psi; induction F as [| e F IH]; intros psi HF HG Ht H; cbn [rsys disj] in HF |- *.
  - now apply E_absurd.
  - apply (E_trans _ _ _ (tsplit (cshift (eqc e)) t (cshift (disj F)) t));
      [now apply E_split_eta |].
    apply E_split; try (apply E_hyp; now left).
    + apply T_split; [exact HF | now apply W_bool | now apply has_ty_cof_weaken
        | now apply has_ty_cof_weaken |].
      now apply E_refl, has_ty_cof_weaken, has_ty_cof_weaken.
    + apply H, in_eq.
    + apply IH; [apply E_hyp; now left | | now apply has_ty_cof_weaken |].
      * apply (proj1 judg_cof_le _ _ HG), cof_le_incl, incl_tl, incl_refl.
      * intros e' He'; apply (tm_eq_cof_le _ _ _ _ _ _ (H e' (in_cons _ _ _ He'))).
        apply cof_le_incl; intros c [<- | Hc]; [now left | right; now right].
Qed.

(** * One stage *)

Section Stage.

Variables (Delta : list ty) (r r' : dim) (a : cof) (t b : tm) (tv bv : val).
Hypotheses (HD : wf_ctx [] Delta) (HK : kan_ok [] Delta TBool r r' a t b)
  (Ht : forall theta, entails [] (csubst theta (cshift a)) ->
     rglue SBool (dctx theta (dshift_ctx Delta)) TBool (tm_dsubst theta t) (tv theta))
  (Hb : rglue SBool Delta TBool b (bv dvar)).

(** The tube at a face of [α] equals its reading at the face's
    unifier. *)
Lemma tube_face e :
  In e (faces a) ->
  tm_eq [cshift (eqc e); cshift a] (dshift_ctx Delta) t (rnf (tv (dup (face_mgu e)))) TBool.
Proof.
  intros He; set (psi := [cshift (eqc e); cshift a]).
  assert (Hu : entails_unifier psi (dup (face_mgu e))).
  { intros k; apply (entails_weaken _ _ (face_unifier_shift a e He k)).
    intros c [<- | []]; now left. }
  assert (HG : wf_ctx psi (dshift_ctx Delta))
    by exact (proj1 judg_cof_le _ _ (wf_ctx_dshift _ _ HD) psi (cof_le_nil _)).
  destruct HK as (_ & Htt & _); cbn [cshift_ctx map] in Htt.
  assert (Hpt : has_ty psi (dshift_ctx Delta) t TBool) by now apply has_ty_cof_weaken.
  assert (Ha : entails [] (csubst (dup (face_mgu e)) (cshift a))).
  { rewrite csubst_up_shift.
    exact (entails_shift [] _ (sat_entails_nil _ _ (face_mgu_sat_cof _ _ He))). }
  destruct (Ht _ Ha) as [_ E].
  apply E_trans with (tm_dsubst (dup (face_mgu e)) t);
    [exact (tm_eq_dsubst_conv _ _ _ _ _ Hpt Hu) |].
  exact (tm_eq_unifier _ _ _ _ _ _ Hu HG E).
Qed.

Lemma rglue_com_bool T :
  rglue SBool Delta TBool (com TBool r r' a t b) (vcom SBool T r r' a tv bv).
Proof.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TBool) with TBool in Hcom.
  pose proof HK as (_ & Htt & _); cbn [cshift_ctx map] in Htt.
  pose proof (proj2 Hb) as Eb; cbn in Eb.
  split; [exact Hcom |]; cbn [vcom].
  destruct (dim_eqb r r') eqn:Er; [apply dim_eqb_spec in Er; subst r' |].
  { (* The boundary: the base. *)
    apply E_trans with b; [| exact Eb].
    apply (E_com_refl _ _ TBool r r a t b Hcom), Entailment.E_refl. }
  destruct (decide [] a) eqn:Ea.
  { (* The cofibration holds: the tube at the target. *)
    assert (Ha : entails [] (csubst (dscons r' dvar) (cshift a))).
    { change (entails [] (csubst1 r' (cshift a))); rewrite csubst1_shift.
      now apply decide_sound. }
    destruct (Ht _ Ha) as [_ E]; rewrite dctx_dscons_dshift, dctx_id in E.
    apply E_trans with (tm_dsubst1 r' t); [| exact E].
    exact (E_com_tube _ _ TBool r r' a t b Hcom (decide_sound _ _ Ea)). }
  unfold rstuck.
  set (bn := rnf (bv dvar)) in *; set (F := faces a).
  set (f := fun e => rnf (tv (dup (face_mgu e)))).
  assert (Hbe : forall c u, bool_eqb c u = true -> u = c /\ (c = ttrue \/ c = tfalse))
    by (intros [] []; cbn; try discriminate; auto).
  assert (Hcov : entails [cshift a] (cshift (disj F)))
    by exact (entails_shift [a] _ (faces_cover a Ea)).
  assert (HG : wf_ctx [cshift a] (dshift_ctx Delta))
    by exact (proj1 judg_cof_le _ _ (wf_ctx_dshift _ _ HD) _ (cof_le_nil _)).
  assert (Hf : forall e, In e F ->
    tm_eq (cshift (eqc e) :: [cshift a]) (dshift_ctx Delta) t (f e) TBool)
    by (intros e He; exact (tube_face e He)).
  destruct (_ && _) eqn:Ec; cbn [rnf].
  - (* A constant tube and base: the constant. *)
    apply andb_true_iff in Ec as [Ec Ecs]; rewrite forallb_forall in Ecs.
    destruct (Hbe _ _ Ec) as [_ Hc].
    assert (Htc : tm_eq [cshift a] (dshift_ctx Delta) t bn TBool).
    { apply (tm_eq_faces F); [exact Hcov | exact HG | exact Htt | |].
      - destruct Hc as [-> | ->]; constructor; exact HG.
      - intros e He; destruct (Hbe _ _ (Ecs e He)) as [E _].
        unfold f in Hf; rewrite <- E; exact (Hf e He). }
    destruct Hc as [Hc | Hc]; rewrite Hc in Htc, Eb |- *;
      [apply E_com_true | apply E_com_false]; assumption.
  - (* Otherwise the stuck [com], whose tube is the system of the faces. *)
    eapply E_com; try apply Entailment.E_refl;
      [exact Hcom | apply TE_refl, W_bool, wf_ctx_dshift, HD | | | | exact Eb].
    + exact (faces_cover a Ea).
    + apply (disj_elim _ F); [apply E_hyp; now left |].
      intros e He; apply (entails_weaken _ _ (faces_sound _ _ He)).
      intros c [<- | []]; now left.
    + exact (tm_eq_rsys F f _ _ _ Hcov HG Htt Hf).
Qed.

End Stage.
