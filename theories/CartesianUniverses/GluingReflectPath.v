(** Reflection and reification for C4's gluing family (GluingReflectBase.v)
    at a path type, given them at its line. Reflection of a neutral path: at
    a variable its line is the neutral [papp] ([no_papp]), and at an end it is
    the type's endpoint, by the relation of a path type at its ends.
    Reification: the path at a fresh dimension is reified at the line, through
    [gl_papp], and the model's readback gives the [plam] ([nf_plam]). Part
    (n4c5c2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReflection.v (CartesianCircle),
    whose cases at paths it restates over the clauses of GluingClauses.v.
    Departures: an end moves along the completeness model's relation, not along
    a reading; and the readback of a path is read through the model's
    ([crb_plam], [crb_unique]), not inverted, since a computation's readings are
    by fuel.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingTieLaws,
    CartesianUniverses.GluingReflectVar,
    CartesianUniverses.ContextLaws, CartesianUniverses.GluingAgreeFamily,
    CartesianUniverses.GluingConvParts, CartesianUniverses.GluingPartsElim,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeKanElLeft,
    CartesianUniverses.NbeNePath, CartesianUniverses.NbePathEnds,
    CartesianUniverses.NbeRbPath, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeSubst, CartesianUniverses.Presupposition,
    CartesianUniverses.ReadingLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingReflectVar.
From Loquat.CartesianUniverses Require Import GluingTieLaws ContextLaws GluingAgreeFamily GluingConvParts GluingPartsElim NbeCperStat
  NbeKanElLeft NbeNePath NbePathEnds NbeRbPath NbeSemDsubst NbeSemPath NbeShiftLaws NbeSubst Presupposition ReadingLaws.
Import ListNotations.

(** A derivation's term relation along the completeness model's relation. *)
Lemma glu_tm_cper l A rho delta P E Gamma T u c c' : cereg rho -> glu l A rho delta P E ->
  cper A rho delta c c' -> (E Gamma T u c <-> E Gamma T u c').
Proof.
  intros Gr D (k & R & Dt & H).
  exact (proj2 (glu_agree (max k l) _ _ _ _ _ _ _ _ _ _ _ (teq_cumu_max_l _ l _ _ _ _ _ _ _ Dt) Gr Gr
    (glu_cumu l _ _ _ _ _ _ (Nat.le_max_r k l) D) (glu_cumu l _ _ _ _ _ _ (Nat.le_max_r k l) D)) _ _ _ _ _ H).
Qed.

(** A term glued at a closure is in the relation of any derivation there, at
    any level. *)
Lemma gl_self l l' A rho delta P E Gamma T u c : cereg rho -> creg c -> glu l A rho delta P E ->
  gl l' A rho delta Gamma T u c -> E Gamma T u c.
Proof.
  intros Gr Rc D H.
  destruct (gl_cumu l' (max l l') _ _ _ _ _ _ _ (Nat.le_max_r l l') H dvar) as (P' & E' & D' & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  assert (D2 := glu_ext _ _ _ _ _ _ _ _ (cereg_shift dvar _ Gr) Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l _) D').
  pose proof (glu_cumu l (max l l') _ _ _ _ _ (Nat.le_max_l l l') D) as D1.
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 Gr Rc (comp_eq_shift_dvar _ Rc)
    (proj1 (proj2 (glu_irrel _ _ _ _ _ _ _ _ D2 D1 Gr) _ _ _ _) He)).
Qed.

(** * The case at paths *)

Lemma grr_path l A a0 a1 rho delta PA EA : cereg rho ->
  (forall s r, glu l A (cenv_shift s rho) (dscons r (dcomp s delta)) (PA s r) (EA s r)) ->
  (forall s r, grr A (cenv_shift s rho) (dscons r (dcomp s delta)) (PA s r) (EA s r)) ->
  grr (TPath A a0 a1) rho delta (gpath_ty A a0 a1 rho delta PA EA) (gpath_tm A a0 a1 rho delta PA EA).
Proof.
  intros Gr HA RA.
  assert (Gs := fun s => cereg_shift s _ Gr).
  split.
  - intros Gamma T u e c (Ht & T1 & t0 & t1 & EqT & Hp) He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    pose proof (ne_of_typed _ _ _ _ He) as Tu.
    pose proof (T_conv _ _ _ _ _ Tu EqT) as Tu'.
    (* At an end: the type's endpoint, along the model's relation. *)
    assert (End : forall b, EA dvar (dend b) Gamma (ty_dsubst1 (dend b) T1) (tend b t0 t1) (ceval (tend b a0 a1) rho delta) ->
      tm_eq [] Gamma (papp u (dend b)) (tend b t0 t1) (ty_dsubst1 (dend b) T1) ->
      EA dvar (dend b) Gamma (ty_dsubst1 (dend b) T1) (papp u (dend b)) (cpapp c (dend b))).
    { intros b Hb Eb.
      assert (Ce := cper_eenv _ _ _ _ _ _ _ Gr (Gs dvar) (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))
        (dscons_seq _ _ _ (seq_sym _ _ (dcomp_id_l delta))) (cper_path_end b _ _ _ _ _ _ _ Gr Hc)).
      apply (proj2 (glu_tm_cper _ _ _ _ _ _ _ _ _ _ _ (Gs dvar) (HA dvar (dend b)) Ce)).
      exact (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ (HA dvar _) (Gs dvar) Hb (tm_eq_ty_refl _ _ _ _ Eb) (E_sym _ _ _ _ _ Eb)). }
    split; [exact (conj Rc (conj Tu Ht)) |].
    exists T1, t0, t1; split; [exact EqT | split; [exact Hp |]].
    intros [| | j].
    + exact (End false (proj1 (proj2 Hp)) (E_papp0 _ _ _ _ _ _ Tu')).
    + exact (End true (proj2 (proj2 Hp)) (E_papp1 _ _ _ _ _ _ Tu')).
    + destruct (gpath_parts_nfty l _ A a0 a1 rho delta PA EA Gamma T1 t0 t1 Gr HA (tyof_conv _ _ _ _ _ _ Ht EqT) Hp)
        as (NA & n0 & n1 & _ & Na & Nq).
      pose proof (proj1 Hp dvar (dvar j)) as Pj; rewrite dctx_id in Pj.
      assert (Ec := comp_eq_papp _ _ (dvar j) (comp_eq_shift_dvar _ Rc)).
      pose proof (creg_papp _ (dvar j) Rc) as Rj.
      refine (proj1 (RA dvar (dvar j)) _ _ _ (papp e (dvar j)) _ Pj
        (no_papp _ _ _ _ _ _ _ _ _ _ (ne_of_ty _ _ _ _ _ He EqT) Na Nq)
        (cper_ext _ _ _ _ _ _ _ (Gs dvar) Ec Ec Rj Rj (cper_path_line _ _ _ _ _ c c dvar (dvar j) Gr Hc)) _).
      refine (rcof_trans _ _ _ (rcof_cpapp_ne A a0 a1 rho delta e c dvar (dvar j) j Rc Gr eq_refl
        (rcof_trans _ _ _ Hq (rcof_reflect_path _ _ _ _ _ _ (cereg_mono _ Gr)))) _).
      apply rcof_req; intros m; apply req_reflect; [| exact (dscons_seq _ _ _ (seq_sym _ _ (dcomp_id_l delta)))].
      intros k s; exact (ceenv_sym _ _ (ceenv_shift_dvar _ Gr) k m s).
  - intros l' Gamma T u c t0' ((Rc & Tu & Ht) & T1 & t0 & t1 & EqT & Hp & _) Gc Hy Hc Hd.
    destruct (gpath_parts_nfty l _ A a0 a1 rho delta PA EA Gamma T1 t0 t1 Gr HA (tyof_conv _ _ _ _ _ _ Ht EqT) Hp)
      as (NA & n0 & n1 & _ & Na & Nq).
    assert (HAl := fun s r => glu_cumu l _ _ _ _ _ _ (Nat.le_max_l l l') (HA s r)).
    pose proof (gl_papp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dshift (dvar 0) Gr Rc HAl Hp
      (gl_cumu l' _ _ _ _ _ _ _ _ (Nat.le_max_r l l') Gc)) as Gp.
    pose proof (cper_path_line _ _ _ _ _ c c dshift (dvar 0) Gr Hc) as Cp.
    pose proof (gl_self _ _ _ _ _ _ _ _ _ _ _ (Gs dshift) (proj1 (cper_reg _ _ _ _ _ Cp)) (HAl dshift (dvar 0)) Gp) as Ep.
    destruct (cper_crb_self _ _ _ _ (Gs dshift) Cp) as (t' & Ct).
    pose proof (proj2 (RA dshift (dvar 0)) _ _ _ _ _ _ Ep Gp (gtie_papp_at dshift (dvar 0) _ _ _ _ _ _ _ EqT Rc Hy) Cp Ct) as Nt.
    assert (Et : ty_dsubst (dscons (dvar 0) dshift) T1 = T1).
    { transitivity (ty_dsubst dvar T1); [apply ty_dsubst_ext; intros [| i]; reflexivity | apply ty_dsubst_id]. }
    rewrite Et, dctx_dshift in Nt.
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Rc) Hd (crb_plam _ _ _ _ _ _ _ Gr Rc Ct)).
    refine (nf_of_ty _ _ _ _ _ _ (TE_sym _ _ _ _ EqT)).
    exact (nf_plam _ _ _ _ _ _ _ _ _ (T_conv _ _ _ _ _ Tu EqT) Na Nq Nt).
Qed.

(** * Examples *)

(** Reification at a path type reads the line at a fresh dimension: the
    model's [crb_plam] gives a [plam]. *)
Example crb_plam_shape A a0 a1 rho delta c u : cereg rho -> creg c ->
  crb A (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta))
    (cpapp (comp_shift dshift c) (dvar 0)) u ->
  crb (TPath A a0 a1) rho delta c (plam u).
Proof. apply crb_plam. Qed.
