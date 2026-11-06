(** Reflection and reification for C4's gluing family (GluingReflectBase.v)
    at a Glue type off its cofibration, given them at its parts. Reflection of
    a neutral: its [unglue] is the neutral [unglue] readback writes
    ([no_unglue]), reflected at the base, whose parts' normal forms read
    reification at the equivalence ([gglue_parts_nf]). Reification: at the
    faces of the cofibration the term is glued at [T], at the base its
    [unglue] is glued ([gl_unglue]), and the model's readback gives the [glue]
    ([nf_glue]). Part (n4c5d) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReflection.v (CartesianCircle),
    whose cases at Glue types it restates over the clauses of GluingClauses.v.
    Departures: the equivalence's reification and the model's relation at it
    are read from the derivation at the Glue type; and the readback of a term
    is read through the model's ([crb_glue_off], [crb_unique]), not inverted,
    since a computation's readings are by fuel.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingReflectPath,
    CartesianUniverses.GluingUnglue, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbeKanElLeft, CartesianUniverses.NbeNeUnglue,
    CartesianUniverses.NbePerUnfold, CartesianUniverses.NbeRbGlue,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeUnglueCross,
    CartesianUniverses.Presupposition, CartesianUniverses.ReadingLaws,
    CartesianInterval.Decision, CartesianInterval.Faces,
    CartesianInterval.FacesCanon, CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianInterval Require Import Decision Faces FacesCanon StageDecisions.
From Loquat.CartesianUniverses Require Export GluingReflectPath GluingUnglue.
From Loquat.CartesianUniverses Require Import NbeCperStat NbeKanElLeft NbeNeUnglue NbePerUnfold NbeRbGlue NbeSemDsubst
  NbeUnglueCross Presupposition ReadingLaws.
Import ListNotations.

(** * The equivalence *)

(** The relation at a Glue type off its cofibration holds its equivalence's
    relation, at every stage where the cofibration holds. *)
Lemma cper_glue_equiv a T f B rho delta c c' s : cereg rho -> decide [] (csubst delta a) = false ->
  cper (TGlue a T f B) rho delta c c' -> decide [] (csubst (dcomp s delta) a) = true ->
  cper (equiv T B) (cenv_shift s rho) (dcomp s delta) (ceval f (cenv_shift s rho) (dcomp s delta))
    (ceval f (cenv_shift s rho) (dcomp s delta)).
Proof.
  intros _ Hoff (l & R & D & _) Hs.
  inversion D as [| | | | | | ? ? ? ? ? ? ? ? ? ? ? ? RB0 RB RT RT2 ? RE _ _ _ _ _ _ _ _ _ _ _ _ _ HE HF
                 | | | | | ]; subst; try congruence.
  exists l, (RE s); split; [exact (HE s Hs) | exact (HF s Hs)].
Qed.

(** The relation at a Glue type off its cofibration, read from itself. *)
Lemma cper_glue_off_parts a T f B rho delta c c' : cereg rho -> decide [] (csubst delta a) = false ->
  cper (TGlue a T f B) rho delta c c' -> creg c /\ creg c' /\
    cper B rho delta (cunglue a rho delta (ceval f rho delta) c)
      (cunglue a rho delta (ceval f rho delta) c') /\
    forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
      cper T (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c').
Proof.
  intros Gr Hoff Hc; pose proof Hc as (l & R & D & _).
  exact (proj1 (cper_glue_off_iff _ _ _ _ _ _ _ _ _ _ Gr Hoff D) Hc).
Qed.

(** Reification at the equivalence, read from the case's hypotheses. *)
Lemma greify_of_grr l a T f B rho delta PF EF : cereg rho ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     glu l (equiv T B) (cenv_shift s rho) (dcomp s delta) (PF s) (EF s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     grr (equiv T B) (cenv_shift s rho) (dcomp s delta) (PF s) (EF s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     cper (equiv T B) (cenv_shift s rho) (dcomp s delta) (ceval f (cenv_shift s rho) (dcomp s delta))
       (ceval f (cenv_shift s rho) (dcomp s delta))) ->
  greify l a T f B rho delta.
Proof.
  intros Gr HF RF Hcf s Delta Y w t Hs Hg Hc.
  pose proof (cereg_shift s _ Gr) as Gs.
  exact (proj2 (RF s Hs) l _ _ _ _ _ (gl_self _ _ _ _ _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (HF s Hs) Hg) Hg (Hcf s Hs) Hc).
Qed.

(** * At a stage where the cofibration holds *)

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
  assert (Ea : entails [] (csubst s a')).
  { pose proof (entails1_csubst s _ _ H1) as E1; pose proof (entails1_csubst s _ _ H2) as E2.
    rewrite csubst_comp in E1, E2.
    apply decide_sound; rewrite (decide_agree _ _ E1 E2); exact Hs. }
  pose proof (gl_glue_on _ _ _ _ _ _ _ _ _ _ _ Hs Hus) as Hga.
  pose proof (TE_trans _ _ _ _ _ EXs (TE_glue_face _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ uG) Ea)) as EqT.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ (cereg_shift s _ Gr) Hga EqT (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Hga))).
Qed.

(** * The case at a Glue type *)

Lemma grr_glue l a T f B rho delta PB EB PT ET PF EF : cereg rho -> decide [] (csubst delta a) = false ->
  (forall s, glu l B (cenv_shift s rho) (dcomp s delta) (PB s) (EB s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     glu l T (cenv_shift s rho) (dcomp s delta) (PT s) (ET s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     glu l (equiv T B) (cenv_shift s rho) (dcomp s delta) (PF s) (EF s)) ->
  (forall s, grr B (cenv_shift s rho) (dcomp s delta) (PB s) (EB s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     grr T (cenv_shift s rho) (dcomp s delta) (PT s) (ET s)) ->
  (forall s, decide [] (csubst (dcomp s delta) a) = true ->
     grr (equiv T B) (cenv_shift s rho) (dcomp s delta) (PF s) (EF s)) ->
  grr (TGlue a T f B) rho delta (gglue_ty a T f B rho delta PB PT EF) (gglue_tm a T f B rho delta PB EB PT EF).
Proof.
  intros Gr Hoff HB HT HF RB RT RF.
  assert (Gs := fun s => cereg_shift s _ Gr).
  assert (Ce := ceenv_sym _ _ (ceenv_shift_dvar _ Gr)).
  assert (Sd := seq_sym _ _ (dcomp_id_l delta)).
  split.
  - intros Gamma X u e c (Ht & a' & T' & f' & B' & EX & Pa) He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    pose proof (fun s => cper_glue_equiv _ _ _ _ _ _ _ _ s Gr Hoff Hc) as Hcf.
    pose proof (greify_of_grr l _ _ _ _ _ _ _ _ Gr HF RF Hcf) as Hr.
    destruct (gglue_parts_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Hoff HB HT
      (gglue_parts_faces _ _ _ _ _ _ _ _ _ _ _ Gr HF _ _ _ _ _ Hr Pa)
      (tyof_conv _ _ _ _ _ _ Ht EX) Pa) as (S' & s & X' & _ & Ng & Nb).
    destruct (ccanon_entails _ _ (proj1 Pa) (proj1 (proj2 Pa)) Hoff) as [H1 H2].
    split; [exact (conj Rc (conj (ne_of_typed _ _ _ _ He) Ht)) |].
    exists a', T', f', B'; split; [exact EX | split; [exact Pa |]].
    destruct Rc as [Mc _].
    destruct (cper_glue_off_parts _ _ _ _ _ _ _ _ Gr Hoff Hc) as (_ & _ & Cu & _).
    pose proof (proj1 (proj2 (proj2 Pa)) dvar) as Pb; rewrite dctx_id, ty_dsubst_id in Pb.
    refine (proj1 (RB dvar) _ _ _ (unglue (ccanon (csubst delta a)) abort e) _ Pb
      (no_unglue _ _ _ _ _ _ _ _ _ _ _ _ (ne_of_ty _ _ _ _ _ He EX) Ng Nb H1 H2)
      (cper_eenv _ _ _ _ _ _ _ Gr (Gs dvar) Ce Sd Cu) _).
    assert (Hd : decide [] (csubst (dcomp dvar delta) a) = false) by (rewrite (csubst_ext _ _ a (dcomp_id_l delta)); exact Hoff).
    refine (rcof_trans _ _ _ (rcof_cunglue_off _ _ _ _ _ _ Mc Hd) _).
    refine (rcof_trans _ _ _ (rcof_vunglue _ _ (fun m m' Hm => Mc _ _ Hm dvar) _ Hq) _).
    + intros m m' Hm; apply reflect_le; [exact Hm | intros k; apply (cereg_mono _ Gr); lia | apply seq_refl].
    + refine (rcof_trans _ _ _ (rcof_unglue_reflect _ _ _ _ _ _ e (cereg_mono _ Gr) Hoff) _).
      apply rcof_req; intros m; apply req_reflect; [intros k s0; exact (Ce k m s0) | exact Sd].
  - intros l' Gamma X u c t ((Rc & Tu & Ht) & a' & T' & f' & B' & EX & Pa & Hun) Gc Hc Hd.
    pose proof (fun s => cper_glue_equiv _ _ _ _ _ _ _ _ s Gr Hoff Hc) as Hcf.
    destruct (gglue_parts_nf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Hoff HB HT
      (gglue_parts_faces _ _ _ _ _ _ _ _ _ _ _ Gr HF _ _ _ _ _ (greify_of_grr l _ _ _ _ _ _ _ _ Gr HF RF Hcf) Pa)
      (tyof_conv _ _ _ _ _ _ Ht EX) Pa) as (S' & s0 & X' & _ & Ng & Nb).
    set (k := Nat.max l l').
    assert (HBk := fun s => glu_cumu l k _ _ _ _ _ (Nat.le_max_l l l') (HB s)).
    assert (HTk := fun s Hs => glu_cumu l k _ _ _ _ _ (Nat.le_max_l l l') (HT s Hs)).
    assert (HFk := fun s Hs => glu_cumu l k _ _ _ _ _ (Nat.le_max_l l l') (HF s Hs)).
    pose proof (gl_cumu l' k _ _ _ _ _ _ _ (Nat.le_max_r l l') Gc) as Gk.
    destruct (cper_glue_off_parts _ _ _ _ _ _ _ _ Gr Hoff Hc) as (_ & _ & Cu & Ct).
    pose proof (gl_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr HBk HTk HFk
      (greify_of_grr k _ _ _ _ _ _ _ _ Gr HFk RF Hcf) Hcf Hc EX Pa Gk) as Gu.
    destruct (cper_crb_self _ _ _ _ Gr Cu) as (b & Cb).
    pose proof (creg_unglue a rho delta _ _ (creg_eval f _ delta Gr) Rc) as Ru.
    pose proof (proj2 (RB dvar) k _ _ _ _ b Hun (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gr (Gs dvar) Ce Sd Ru (comp_eq_refl _) Gu)
      (cper_eenv _ _ _ _ _ _ _ Gr (Gs dvar) Ce Sd Cu) (crb_move _ _ _ _ _ _ _ _ Ce Sd (comp_eq_refl _) Cb)) as Nu.
    assert (Hfc : forall e, In e (faces (csubst delta a)) -> decide [] (csubst (dcomp (face_mgu e) delta) a) = true)
      by (intros e He; exact (proj2 (decide_stage_sat _ _ _) (face_mgu_sat_cof _ _ He))).
    destruct (crbsys_agree T rho delta T rho delta c c (faces (csubst delta a)) Gr Gr Rc Rc) as (s & Cs & _).
    { intros e He; destruct (cper_crb_self _ _ _ _ (Gs _) (Ct _ (Hfc e He))) as (n & Hn); exists n; exact (conj Hn Hn). }
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Rc) Hd (crb_glue_off _ _ _ _ _ _ _ _ _ Gr Rc Hoff Cs Cb)).
    refine (nf_of_ty _ _ _ _ _ _ (TE_sym _ _ _ _ EX)).
    refine (nf_glue _ _ _ _ _ _ _ _ _ _ _ _ (T_conv _ _ _ _ _ Tu EX) Ng Nb _ Nu).
    destruct Cs as (m & Es).
    refine (rbsys_nfsys _ _ _ _ _ _ (faces_proper _) _ Es).
    intros e n He En.
    pose proof (gl_glue_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rc (proj1 Pa) (proj1 (proj2 Pa)) EX (Hfc e He) Gk) as Ge.
    pose proof (gl_self _ _ _ _ _ _ _ _ _ _ (Gs _) (creg_shift _ _ Rc) (HTk _ (Hfc e He)) Ge) as Ee.
    exact (proj2 (RT _ (Hfc e He)) k _ _ _ _ n Ee Ge (Ct _ (Hfc e He)) (ex_intro _ m En)).
Qed.

(** * Examples *)

(** A term of a Glue type whose cofibration holds nowhere has no parts at [T]:
    no stage's decision holds, so [greify] asks nothing there. *)
Example greify_bot l T f B rho delta : greify l (ceq d0 d1) T f B rho delta.
Proof. intros s Delta Y w t Hs; cbn in Hs; discriminate. Qed.
