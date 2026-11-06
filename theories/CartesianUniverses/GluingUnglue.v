(** A term of a Glue type of C4's gluing family (Gluing.v): its [unglue]
    at the parts named at one stage is glued at the base, at every stage,
    as C3's [glued_unglue_at]. Each stage's clause names other parts, which
    no inversion of type equality relates to these. Off the cofibration,
    both parts are related to the closure's reading, given reification at
    its equivalence ([gglue_parts_nf]), so they are equal by the uniqueness
    of NfOfUnique.v; where it holds, [unglue] is the equivalence's function
    (GluingEquivFun.v). Part (n4c4c) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReflectionLaws.v
    (CartesianCircle), whose [rglued_unglue_at] it restates over the clauses
    of GluingClauses.v. Departures: C3 reads an inversion of type equality
    where here the parts' normal forms are compared; and the term is in the
    model, since a family is asked only at arguments of the model.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingEquivFun,
    CartesianUniverses.GluingGlueStage, CartesianUniverses.GluingPartsGlue,
    CartesianUniverses.NbeGlueEval, CartesianUniverses.NbeKanCof,
    CartesianUniverses.NbeShiftCodes, CartesianUniverses.NfOfUnique,
    CartesianUniverses.Presupposition, CartesianInterval.Decision,
    CartesianInterval.Faces, CartesianInterval.FacesCanon,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Faces FacesCanon StageDecisions.
From Loquat.CartesianUniverses Require Export GluingEquivFun GluingGlueStage GluingPartsGlue.
From Loquat.CartesianUniverses Require Import NbeGlueEval NbeKanCof NbeShiftCodes NfOfUnique Presupposition.
Import ListNotations.

(** * Reading a stage *)

(** A term glued at a Glue type at a stage where its cofibration holds is
    glued at its [T]. *)
Lemma gl_glue_on l a T f B rho delta Gamma X u c : decide [] (csubst delta a) = true ->
  gl l (TGlue a T f B) rho delta Gamma X u c -> gl l T rho delta Gamma X u c.
Proof.
  intros Hon H s; destruct (H s) as (P & E & D & He); exists P, E; split; [| exact He].
  destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D) as [[_ D2] | [Hoff _]]; [exact D2 |].
  rewrite (decide_later _ _ _ Hon) in Hoff; discriminate.
Qed.

(** One stage of [gl] at a restaged term. *)
Lemma gl_at l A rho delta sigma Gamma T u c : cereg rho -> creg c ->
  gl l A (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma) (ty_dsubst sigma T) (tm_dsubst sigma u)
    (comp_shift sigma c) ->
  exists P E, glu l A (cenv_shift sigma rho) (dcomp sigma delta) P E /\
    E (dctx sigma Gamma) (ty_dsubst sigma T) (tm_dsubst sigma u) (comp_shift sigma c).
Proof.
  intros Gr Rc H; destruct (H dvar) as (P & E & D & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  pose proof (cereg_shift sigma _ Gr) as Gs; pose proof (creg_shift sigma _ Rc) as Rs.
  exists P, E; split.
  - exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift dvar _ Gs) Gs (ceenv_shift_dvar _ Gs) (dcomp_id_l _) D).
  - exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D (cereg_shift dvar _ Gs) Rs (comp_eq_shift_dvar _ Rs) He).
Qed.

(** * Reification at an equivalence *)

(** What [unglue] asks of reification: at the equivalence, at every stage
    where the cofibration holds. *)
Definition greify (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (rho : cenv) (delta : stage) : Prop :=
  forall s Delta Y w t, decide [] (csubst (dcomp s delta) a) = true ->
    gl l (equiv T B) (cenv_shift s rho) (dcomp s delta) Delta Y w (ceval f (cenv_shift s rho) (dcomp s delta)) ->
    crb (equiv T B) (cenv_shift s rho) (dcomp s delta) (ceval f (cenv_shift s rho) (dcomp s delta)) t ->
    nf_of Delta Y w t.

Lemma greify_stage l a T f B rho delta tau : cereg rho -> greify l a T f B rho delta ->
  greify l a T f B (cenv_shift tau rho) (dcomp tau delta).
Proof.
  intros Gr Hr s Delta Y w t Hon Hg Hc.
  pose proof (cereg_shift s _ (cereg_shift tau _ Gr)) as G1.
  pose proof (cereg_shift (dcomp s tau) _ Gr) as G2.
  pose proof (ceenv_shift_comp s tau rho Gr) as Er.
  pose proof (seq_sym _ _ (dcomp_assoc s tau delta)) as Sd.
  pose proof (comp_eq_eval f _ _ _ _ Er Sd) as Ef.
  apply (Hr (dcomp s tau) Delta Y w t (decide_comp_on _ _ _ _ Hon)).
  - exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ G1 G2 Er Sd (creg_eval _ _ _ G2) Ef Hg).
  - exact (crb_move _ _ _ _ _ _ _ _ Er Sd Ef Hc).
Qed.

(** The equivalence read at the faces of the cofibration. *)
Lemma gglue_parts_faces l a T f B rho delta PB PT PF EF : cereg rho ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     glu l (equiv T B) (cenv_shift s rho) (dcomp s delta) (PF s) (EF s)) ->
  forall Gamma a' T' f' B', greify l a T f B rho delta ->
  gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' ->
  forall e t, In e (faces (csubst delta a)) ->
    crb (equiv T B) (cenv_shift (face_mgu e) rho) (dcomp (face_mgu e) delta)
      (ceval f (cenv_shift (face_mgu e) rho) (dcomp (face_mgu e) delta)) t ->
    nf_of (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) (equiv T' B')) (tm_dsubst (face_mgu e) f') t.
Proof.
  intros Gr HF Gamma a' T' f' B' Hr Hp e t He Hc.
  assert (Hs : decide [] (csubst (dcomp (face_mgu e) delta) a) = true)
    by exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He)).
  exact (Hr _ _ _ _ _ Hs (gglue_parts_equiv _ _ _ _ _ _ _ _ _ _ _ Gr HF _ _ _ _ _ _ Hp Hs) Hc).
Qed.

(** A term glued at a Glue type is glued at its [T], at a stage where the
    cofibration holds, whichever parts name the type. *)
Lemma gl_glue_part l a T f B rho delta Gamma X a' T' f' B' u c s : cereg rho -> creg c ->
  entails [a'] (csubst delta a) -> entails [csubst delta a] a' ->
  ty_eq [] Gamma X (TGlue a' T' f' B') -> decide [] (csubst (dcomp s delta) a) = true ->
  gl l (TGlue a T f B) rho delta Gamma X u c ->
  gl l T (cenv_shift s rho) (dcomp s delta) (dctx s Gamma) (ty_dsubst s T') (tm_dsubst s u) (comp_shift s c).
Proof.
  intros Gr Rc H1 H2 EX Hs Hu.
  pose proof (gl_dsubst _ s _ _ _ _ _ _ _ Gr Rc Hu) as Hus.
  pose proof (ty_eq_dsubst s _ _ _ EX) as EXs; cbn [ty_dsubst] in EXs.
  pose proof (T_conv _ _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Hus) EXs) as uG.
  pose proof (entails_at_stage _ _ _ _ H1 H2 Hs) as Ea.
  pose proof (gl_glue_on _ _ _ _ _ _ _ _ _ _ _ Hs Hus) as Hga.
  pose proof (TE_trans _ _ _ _ _ EXs (TE_glue_face _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ uG) Ea)) as EqT.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ (cereg_shift s _ Gr) Hga EqT (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Hga))).
Qed.

(** * [unglue] *)

(** [unglue] of a term glued at a Glue type, at the parts one stage's clause
    names, is glued at the base, to the computation the model reads. *)
Theorem gl_unglue l a T f B rho delta PB EB PT ET PF EF Gamma X a' T' f' B' u c : cereg rho ->
  (forall s, glu l B (cenv_shift s rho) (dcomp s delta) (PB s) (EB s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     glu l T (cenv_shift s rho) (dcomp s delta) (PT s) (ET s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     glu l (equiv T B) (cenv_shift s rho) (dcomp s delta) (PF s) (EF s)) ->
  greify l a T f B rho delta ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     cper (equiv T B) (cenv_shift s rho) (dcomp s delta) (ceval f (cenv_shift s rho) (dcomp s delta))
       (ceval f (cenv_shift s rho) (dcomp s delta))) ->
  cper (TGlue a T f B) rho delta c c ->
  ty_eq [] Gamma X (TGlue a' T' f' B') ->
  gglue_parts a T f B rho delta PB PT EF Gamma a' T' f' B' ->
  gl l (TGlue a T f B) rho delta Gamma X u c ->
  gl l B rho delta Gamma B' (unglue a' f' u) (cunglue a rho delta (ceval f rho delta) c).
Proof.
  intros Gr HB HT HF Hr Hcf Hc EX Pa Hu sigma.
  pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
  pose proof (cereg_shift sigma _ Gr) as Gs.
  pose proof (creg_shift sigma _ Rc) as Rsc.
  pose proof (gl_dsubst _ sigma _ _ _ _ _ _ _ Gr Rc Hu) as Hus.
  pose proof (ty_eq_dsubst sigma _ _ _ EX) as EXs; cbn [ty_dsubst] in EXs.
  pose proof (T_conv _ _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Hus) EXs) as uG.
  destruct (decide [] (csubst (dcomp sigma delta) a)) eqn:Hs.
  - (* Where the cofibration holds, through the equivalence's function. *)
    apply (gl_at _ _ _ _ _ _ _ _ _ Gr (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) Rc)); cbn [tm_dsubst].
    pose proof Pa as (H1 & H2 & _ & _).
    pose proof (entails_at_stage _ _ _ _ H1 H2 Hs) as Ea.
    pose proof (has_ty_wf_ty _ _ _ _ uG) as Wg.
    pose proof (has_ty_wf_ctx _ _ _ _ uG) as Wd.
    pose proof (gl_glue_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rc H1 H2 EX Hs Hu) as Hgt.
    pose proof (gglue_parts_equiv _ _ _ _ _ _ _ _ _ _ _ Gr HF _ _ _ _ _ sigma Pa Hs) as Hff.
    rewrite ty_dsubst_equiv in Hff.
    pose proof (gty_dsubst _ sigma _ _ _ _ _ Gr (gglue_parts_gty _ _ _ _ _ _ _ _ _ _ _ HB _ _ _ _ _ Pa)) as Hb'.
    pose proof (proj1 (cper_glue_on _ _ _ _ _ _ _ _ Gs Hs) (cper_shift _ _ _ _ _ sigma Gr Hc)) as Hcs.
    pose proof (Hcf _ Hs) as HFc.
    pose proof (creg_eval f _ (dcomp sigma delta) Gs) as Rf.
    assert (HdB : forall s, exists P E, glu l B (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta)) P E).
    { intros s; exists (PB (dcomp s sigma)), (EB (dcomp s sigma)).
      exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gs)
        (ceenv_sym _ _ (ceenv_shift_comp s sigma rho Gr)) (dcomp_assoc _ _ _) (HB _)). }
    pose proof (gl_equiv_app _ _ _ _ _ _ _ _ _ _ _ _ Gs Rf Rsc Wd HFc Hcs HdB Hff Hgt Hb') as Happ.
    pose proof (ccof_cung_shift_on a f rho delta c sigma Gr Rc Hs) as CC.
    pose proof (cper_equiv_app _ _ _ _ _ _ _ _ Gs HFc Hcs) as Hb0.
    pose proof (creg_app _ _ (creg_fst _ Rf) Rsc) as Ra.
    pose proof (creg_shift sigma _ (creg_unglue a rho delta _ _ (creg_eval f _ delta Gr) Rc)) as Ru.
    pose proof (cper_cof _ _ _ _ _ _ _ _ Gs Gs (cenv_cof_refl _) Ra Ru (ccof_refl _) (ccof_sym _ _ CC) Hb0) as Hm.
    destruct Hb0 as (l' & R & DB & _).
    pose proof (gl_along _ l' _ _ _ _ _ _ _ _ _ _ _ Gs Gs (ex_intro _ R DB) Hm HdB Happ) as H5.
    destruct (wf_glue_inv _ _ _ _ _ _ Wg) as (HBw & _).
    exact (gl_conv _ _ _ _ _ _ _ _ _ _ Gs H5 (TE_refl _ _ _ HBw)
      (E_sym _ _ _ _ _ (E_unglue_face _ _ _ _ _ _ _ uG Ea))).
  - (* Elsewhere, the parts of this stage's clause. *)
    destruct (Hu sigma) as (P & E & D & He).
    destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D) as [[Hon _] | [_ (PB1 & EB1 & PT1 & ET1 & PF1 & EF1 & HB1 & HT1 & HF1 & _ & HE1)]];
      [rewrite Hon in Hs; discriminate |].
    apply HE1 in He; destruct He as (Hb & a2 & T2 & f2 & B2 & EX2 & Pa2 & Hun).
    pose proof (gglue_parts_dsubst _ _ _ _ _ _ _ _ _ _ _ _ _ Gr HB HT HF _ _ _ _ _ _ _ HB1 HT1 HF1 _ _ _ _ _ Pa) as Pa1.
    pose proof (greify_stage _ _ _ _ _ _ _ sigma Gr Hr) as Hr'.
    destruct (gglue_parts_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Hs HB1 HT1
      (gglue_parts_faces _ _ _ _ _ _ _ _ _ _ _ Gs HF1 _ _ _ _ _ Hr' Pa2)
      (tyof_conv _ _ _ _ _ _ (proj2 (proj2 Hb)) EX2) Pa2) as (S2 & s2 & X2 & Rd2 & Ng2 & _).
    destruct (gglue_parts_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Hs HB1 HT1
      (gglue_parts_faces _ _ _ _ _ _ _ _ _ _ _ Gs HF1 _ _ _ _ _ Hr' Pa1)
      (tyof_conv _ _ _ _ _ _ (proj2 (proj2 Hb)) EXs) Pa1) as (S1 & s1 & X1 & Rd1 & Ng1 & _).
    pose proof (crbty_unique _ _ _ _ _ Gs Rd1 Rd2) as EN; injection EN as <- <- <-.
    destruct (proj1 (proj2 (proj2 (proj2 nf_of_unique_all))) _ _ _ _ _ _ _ _ _ Ng2 _ _ _ _ Ng1)
      as (Ec & Ec' & EBB & _ & Ef & _).
    pose proof (T_conv _ _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Hus) EX2) as uG2.
    pose proof (E_unglue _ _ _ _ _ _ _ _ _ _ uG2 Ec Ec' Ef (Typing.E_refl _ _ _ _ uG2)) as Eu.
    pose proof (cereg_shift dvar _ Gs) as G0.
    exists (PB1 dvar), (EB1 dvar); split.
    + exact (glu_ext _ _ _ _ _ _ _ _ G0 Gs (ceenv_shift_dvar _ Gs) (dcomp_id_l _) (HB1 dvar)).
    + cbn [tm_dsubst].
      refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ (HB1 dvar) G0
        (creg_shift _ _ (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) Rc))
        (comp_eq_sym _ _ (comp_eq_unglue_shift _ _ _ _ _ _ Gr Rc)) _).
      exact (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ (HB1 dvar) G0 Hun EBB Eu).
Qed.

(** * Examples *)

(** A term glued at a Glue type whose cofibration always holds is glued at
    its [T]. *)
Example gl_glue_top l f B rho delta Gamma X u c :
  gl l (TGlue (ceq d0 d0) TBool f B) rho delta Gamma X u c -> gl l TBool rho delta Gamma X u c.
Proof. apply gl_glue_on; reflexivity. Qed.
