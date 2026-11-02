(** Uniqueness up to judgmental equality of the terms related to one
    normal form of C3 (NfOf.v): two terms with a normal form in common
    at one type are judgmentally equal, two with a neutral normal form
    in common have equal types, and two types with a normal type in
    common are equal. The proof is by induction on the first
    derivation, inverting the second by the head of the normal form:
    at Π, Σ and path types the eliminations are equal, so the terms
    are, by η; a neutral [unglue]'s equivalence and a Glue type's part,
    which the normal form does not keep, are equal by the injectivity
    of Glue types on a cofibration that does not hold
    ([glue_eq_inv]); the terms related through a system are equal at
    the instance of each face, so under its cofibration
    ([tm_eq_faces], SysFaces.v), which relates the tubes of two stuck
    compositions in the circle as at [bool]; and two neutral [s1ind]s
    are equal by congruence, their branches at [loop] under the
    binder of its dimension. Two normal Glue types have parts [T]
    equal at each face of their cofibration, so under it
    ([ty_eq_faces]), and then equivalences equal likewise (part (l3)
    of docs/plans/c3-plainness.md). Part (d6b) of C3's Dec
    (docs/plans/c3-dec.md): the decision of (d7) compares normal
    forms, and gluing relates each term to its normal form.

    Source: Written here, following C2's NfOfUnique.v (CartesianGlue),
    with the circle's cases.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NfOfInv, CartesianCircle.NfOfCtx,
    CartesianCircle.SysFaces, CartesianCircle.EquivTyping,
    CartesianInterval.Faces, CartesianInterval.Instances,
    CartesianInterval.Entailment, CartesianInterval.FaceSystems,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces FaceSystems.
From Loquat.CartesianInterval Require Instances Entailment.
From Loquat.CartesianCircle Require Export NfOfInv NfOfCtx.
From Loquat.CartesianCircle Require Import SysFaces EquivTyping.
Import ListNotations.

(** * Lemmas *)

(** The last steps of a neutral case: the second term's equality with
    its root, and its type's. *)
Lemma ne_close Gamma u1 w0 u2 A1 A0 A2 :
  tm_eq [] Gamma u1 w0 A1 -> ty_eq [] Gamma A1 A0 -> tm_eq [] Gamma w0 u2 A0 ->
  ty_eq [] Gamma A0 A2 -> tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2.
Proof.
  intros E1 EA E2 EA'; split; [| exact (TE_trans _ _ _ _ _ EA EA')].
  exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E2 (TE_sym _ _ _ _ EA))).
Qed.

(** * Uniqueness *)

Theorem nf_of_unique_all :
  (forall Gamma u1 e A1, ne_of Gamma u1 e A1 -> forall u2 A2, ne_of Gamma u2 e A2 ->
     tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2) /\
  (forall Gamma A u1 t, nf_of Gamma A u1 t -> forall u2, nf_of Gamma A u2 t ->
     tm_eq [] Gamma u1 u2 A) /\
  (forall Gamma C1 C', nfty_of Gamma C1 C' -> forall C2, nfty_of Gamma C2 C' ->
     ty_eq [] Gamma C1 C2) /\
  (forall Gamma T u1 k th es s, nfsys_of Gamma T u1 k th es s -> forall T2 u2,
     nfsys_of Gamma T2 u2 k th es s ->
     (forall e, In e es -> ty_eq [] (dctx (th e) Gamma) (ty_dsubst (th e) T) (ty_dsubst (th e) T2)) ->
     forall e, In e es ->
       tm_eq [] (dctx (th e) Gamma) (tm_dsubst (th e) u1) (tm_dsubst (th e) u2)
         (ty_dsubst (th e) T)) /\
  (forall Gamma T1 es S', nftysys_of Gamma T1 es S' -> forall T2, nftysys_of Gamma T2 es S' ->
     forall e, In e es ->
       ty_eq [] (dctx (face_mgu e) Gamma) (ty_dsubst (face_mgu e) T1) (ty_dsubst (face_mgu e) T2)).
Proof.
  apply nf_of_all_mut.
  (* Neutral normal forms *)
  - intros Gamma n A1 H1 u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2) as (w0 & A0 & [-> Hw] & E & EA).
    destruct (has_ty_inv _ _ _ _ H1) as (X1 & (_ & Hn1) & E1).
    destruct (has_ty_inv _ _ _ _ Hw) as (X0 & (_ & Hn0) & E0).
    rewrite (in_ctx_fun _ _ _ _ Hn1 Hn0) in E1.
    apply (ne_close _ _ _ _ _ _ _ (E_refl _ _ _ _ H1) (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ E1) E0) E EA).
  - intros Gamma u e v t A B _ IHe _ IHt u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2) as (w0 & A0 & (u' & v' & A' & B' & -> & -> & Hu' & Hv') & E & EA).
    destruct (IHe _ _ Hu') as [Eu EP].
    destruct (pi_inj _ _ _ _ _ EP) as [EA' EB].
    pose proof (nf_of_typed _ _ _ _ Hv') as Hv'0.
    pose proof (IHt _ (nf_conv _ _ _ _ _ _ Hv' (E_refl _ _ _ _ Hv'0) (TE_sym _ _ _ _ EA'))) as Ev.
    exact (ne_close _ _ _ _ _ _ _ (E_app _ _ _ _ _ _ _ _ Eu Ev)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EB Ev) E EA).
  - intros Gamma u e A B _ IHe u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2) as (w0 & A0 & (u' & B' & -> & Hu') & E & EA).
    destruct (IHe _ _ Hu') as [Eu EP].
    destruct (sigma_inj _ _ _ _ _ EP) as [EA' _].
    exact (ne_close _ _ _ _ _ _ _ (E_fst _ _ _ _ _ _ Eu) EA' E EA).
  - intros Gamma u e A B _ IHe u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2) as (w0 & A0 & (u' & A' & B' & -> & -> & Hu') & E & EA).
    destruct (IHe _ _ Hu') as [Eu EP].
    destruct (sigma_inj _ _ _ _ _ EP) as [_ EB].
    exact (ne_close _ _ _ _ _ _ _ (E_snd _ _ _ _ _ _ Eu)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EB (E_fst _ _ _ _ _ _ Eu)) E EA).
  - intros Gamma u e A a0 a1 i _ IHe u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2) as (w0 & A0 & (u' & A' & b0 & b1 & j & Hj & -> & -> & Hu') & E & EA).
    injection Hj as <-.
    destruct (IHe _ _ Hu') as [Eu EP].
    destruct (path_eq_inv _ _ _ _ _ _ _ EP) as (EA' & _ & _).
    exact (ne_close _ _ _ _ _ _ _ (E_papp _ _ _ _ _ _ _ _ _ Eu (Entailment.E_refl _ _))
      (ty_eq_dsubst1 [] _ _ _ _ EA') E EA).
  - intros Gamma C C' u e v1 t1 v2 t2 HC IHC _ IHe _ IHv1 _ IHv2 u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (C2 & u' & v1' & v2' & -> & -> & HC2 & Hu' & Hv1 & Hv2) & E & EA).
    pose proof (nfty_of_wf _ _ _ HC) as HCw.
    pose proof (wf_ty_wf_ctx _ _ _ HCw) as HG; inversion HG; subst.
    pose proof (IHC _ HC2) as EC.
    destruct (IHe _ _ Hu') as [Eu _].
    pose proof (nf_of_typed _ _ _ _ Hv1) as Hv1'; pose proof (nf_of_typed _ _ _ _ Hv2) as Hv2'.
    pose proof (IHv1 _ (nf_conv _ _ _ _ _ _ Hv1 (E_refl _ _ _ _ Hv1')
      (ty_eq_subst1 _ _ _ _ _ _ H3 (TE_sym _ _ _ _ EC) (T_true _ _ H3)))) as Ev1.
    pose proof (IHv2 _ (nf_conv _ _ _ _ _ _ Hv2 (E_refl _ _ _ _ Hv2')
      (ty_eq_subst1 _ _ _ _ _ _ H3 (TE_sym _ _ _ _ EC) (T_false _ _ H3)))) as Ev2.
    exact (ne_close _ _ _ _ _ _ _ (E_if _ _ _ _ _ _ _ _ _ _ EC Eu Ev1 Ev2)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EC Eu) E EA).
  - (* A stuck composition: its tubes are equal under the cofibration. *)
    intros Gamma r r' a t b es s bn Hc Ha Ha' Hs IHs Hb IHb u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (es' & a0 & t' & b' & _ & Hes & -> & -> & Hw & Ha0 & Ha0' & Hs' & Hb') & E & EA).
    apply disj_inj in Hes; subst es'.
    assert (Hp : forall e, In e es -> proper e = true).
    { clear -Hs; induction Hs; intros e0 Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; auto. }
    destruct (has_ty_inv _ _ _ _ Hc) as (X & ((HA & Ht & Hb0 & _) & _) & _).
    destruct (has_ty_inv _ _ _ _ Hw) as (X' & ((_ & Ht' & Hb0' & _) & _) & _).
    pose proof (has_ty_wf_ctx _ _ _ _ Hc) as HG.
    assert (Haa0 : entails [a] a0).
    { apply (entails_cut _ _ _ Ha); apply (entails_weaken _ _ Ha0'); intros x [<- | []]; now left. }
    assert (Ha0a : entails [a0] a).
    { apply (entails_cut _ _ _ Ha0); apply (entails_weaken _ _ Ha'); intros x [<- | []]; now left. }
    assert (Ht'' : has_ty [cshift a] (dshift_ctx Gamma) t' TBool).
    { apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht').
      apply cof_le_cons_r; [apply cof_le_nil | exact (entails_shift _ _ Haa0)]. }
    assert (Et : tm_eq [cshift a] (dshift_ctx Gamma) t t' TBool).
    { apply (tm_eq_faces cshift (fun e => dup (face_mgu e)) es); auto.
      - exact sys_ok_tube.
      - apply (IHs _ _ Hs'); intros e _; apply TE_refl, W_bool, wf_ctx_dsubst, (wf_ctx_dshift _ _ HG).
      - exact (entails_shift _ _ Ha). }
    pose proof (IHb _ Hb') as Eb.
    apply (ne_close Gamma _ (com TBool r r' a0 t' b') u2 TBool TBool A2);
      [| exact (TE_refl _ _ _ (W_bool _ _ HG)) | exact E | exact EA].
    apply (E_com [] Gamma TBool TBool r r r' r' a a0 t t' b b'); auto.
    + exact (TE_refl _ _ _ (W_bool _ _ (wf_ctx_dshift _ _ HG))).
    + apply Entailment.E_refl.
    + apply Entailment.E_refl.
  - (* A neutral [s1ind]: by congruence, the branch at [loop] under the
       binder of its dimension. *)
    intros Gamma C C' b tb l tl u e Hs HC IHC _ IHe _ IHb _ IHl u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (C2 & b' & l' & u' & -> & -> & _ & HC2 & Hu' & Hb' & Hl') & E & EA).
    pose proof (has_ty_wf_ctx _ _ _ _ Hs) as HG.
    pose proof (IHC _ HC2) as EC.
    destruct (IHe _ _ Hu') as [Eu _].
    pose proof (IHb _ (nf_conv _ _ _ _ _ _ Hb' (E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hb'))
      (ty_eq_subst1 _ _ _ _ _ _ HG (TE_sym _ _ _ _ EC) (T_base _ _ HG)))) as Eb.
    pose proof (wf_ctx_dshift _ _ HG) as HGd.
    pose proof (IHl _ (nf_conv _ _ _ _ _ _ Hl' (E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hl'))
      (ty_eq_subst1 _ _ _ _ _ _ HGd (TE_sym _ _ _ _ (ty_eq_dshift _ _ _ _ EC))
        (T_loop _ _ _ HGd)))) as El.
    exact (ne_close _ _ _ _ _ _ _ (E_s1ind _ _ _ _ _ _ _ _ _ _ Hs EC Eb El Eu)
      (ty_eq_subst1_both _ _ _ _ _ _ _ EC Eu) E EA).
  - (* A neutral [unglue]: the equivalences are equal on the cofibration. *)
    intros Gamma c T f B u e a Hu IHu Hc Hca Hac u2 A2 H2.
    destruct (ne_of_inv _ _ _ _ H2)
      as (w0 & A0 & (c' & T' & f' & u' & _ & -> & Hu' & Hc' & Hc'a & Hac') & E & EA).
    destruct (IHu _ _ Hu') as [Eu EG].
    destruct (glue_eq_inv _ _ _ _ _ _ _ _ _ Hc Hc' EG) as (Ecc' & Ec'c & EB & _ & _ & Ef).
    pose proof (ne_of_typed _ _ _ _ Hu) as Hu0.
    exact (ne_close _ _ _ _ _ _ _ (E_unglue _ _ _ _ _ _ _ _ _ _ Hu0 Ecc' Ec'c Ef Eu) EB E EA).
  - intros Gamma u u' e A A' _ IH Euu EAA u2 A2 H2.
    destruct (IH _ _ H2) as [E EA].
    split; [| exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EAA) EA)].
    exact (E_conv _ _ _ _ _ _ (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Euu) E) EAA).
  (* Normal forms *)
  - intros Gamma u e He IHe u2 H2.
    destruct (nf_of_ne_inv _ _ _ _ H2 (ne_of_head _ _ _ _ He)) as (w0 & A0 & _ & Hw0 & E & _).
    destruct (IHe _ _ Hw0) as [E1 EA1].
    exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ EA1))).
  - intros Gamma u Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - intros Gamma u Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - intros Gamma A B u t Hu Ht IHt u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (A1 & B1 & -> & Hw & Hb) & E & EA).
    destruct (pi_inj _ _ _ _ _ (TE_sym _ _ _ _ EA)) as [EA1 EB1].
    destruct (ty_eq_wf_ty _ _ _ _ EA1) as [HA _].
    pose proof (nf_of_binder _ _ _ _ _ _ HA EA1 Hb) as Hb1.
    pose proof (IHt _ (nf_conv _ _ _ _ _ _ Hb1 (E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hb1))
      (TE_sym _ _ _ _ EB1))) as Eb.
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    apply (E_trans _ _ _ _ _ _ (E_lam_eta _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ _ _ _ (E_lam _ _ _ _ _ _ HA Eb)).
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_lam_eta _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - intros Gamma A B u t1 t2 Hu Ht1 IH1 Ht2 IH2 u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (A1 & B1 & -> & Hw & Hf & Hs) & E & EA).
    destruct (sigma_inj _ _ _ _ _ (TE_sym _ _ _ _ EA)) as [EA1 EB1].
    destruct (ty_eq_wf_ty _ _ _ _ EA1) as [HA _].
    destruct (ty_eq_wf_ty _ _ _ _ EB1) as [HB _].
    pose proof (IH1 _ (nf_conv _ _ _ _ _ _ Hf (E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hf))
      (TE_sym _ _ _ _ EA1))) as Ef.
    pose proof (IH2 _ (nf_conv _ _ _ _ _ _ Hs (E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hs))
      (TE_sym _ _ _ _ (ty_eq_subst1_both _ _ _ _ _ _ _ EB1 Ef)))) as Es.
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    apply (E_trans _ _ _ _ _ _ (E_pair_eta _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ _ _ _ (E_pair _ _ _ _ _ _ _ _ HA HB Ef Es)).
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_pair_eta _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - intros Gamma A a0 a1 u t Hu Ht IHt u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (A1 & b0 & b1 & -> & Hw & Hb) & E & EA).
    destruct (path_eq_inv _ _ _ _ _ _ _ (TE_sym _ _ _ _ EA)) as (EA1 & _ & _).
    pose proof (IHt _ (nf_conv _ _ _ _ _ _ Hb (E_refl _ _ _ _ (nf_of_typed _ _ _ _ Hb))
      (TE_sym _ _ _ _ EA1))) as Eb.
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    apply (E_trans _ _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ (plam (papp (tm_dshift w0) (dvar 0))));
      [apply E_plam; [exact (proj2 (tm_eq_has_ty _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Hu))) | exact Eb] |].
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - (* A [glue]: the terms are equal on the cofibration by the part's
       system, and their [unglue]s off it by the base. *)
    intros Gamma c T f B u es s b Hu Hc Hces Hesc Hs IHs Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (c2 & T2 & f2 & B2 & es2 & -> & Hes & Hw & Hc2 & Hc2es & Hesc2 & Hs2 & Hb2) & E & EA).
    apply disj_inj in Hes; subst es2.
    destruct (glue_eq_inv _ _ _ _ _ _ _ _ _ Hc2 Hc EA) as (Ec2c & Ecc2 & EB2 & ET2 & _ & Ef2).
    assert (Hp : forall e, In e es -> proper e = true).
    { clear -Hs; induction Hs; intros e0 Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; auto. }
    assert (Hsat : forall e, In e es -> Instances.sat (face_mgu e) [c2]).
    { intros e He x [<- | []]; apply (Instances.sat_entails _ _ _ (face_mgu_inst e (Hp e He))).
      apply (entails_cut _ _ _ (eqc_disj e es He)), (entails_cut _ c).
      - apply (entails_weaken _ _ Hesc); intros y [<- | []]; now left.
      - apply (entails_weaken _ _ Ecc2); intros y [<- | []]; now left. }
    pose proof (T_conv _ _ _ _ _ Hw EA) as Hw'.
    pose proof (has_ty_wf_ty _ _ _ _ Hu) as HG.
    assert (HcT : ty_eq [c] Gamma (TGlue c T f B) T).
    { apply TE_glue_face;
        [exact (has_ty_wf_ty _ _ _ _ (has_ty_cof_weaken _ c _ _ _ Hu)) | apply entails_head]. }
    assert (Eface : tm_eq [c] Gamma u w0 T).
    { apply (tm_eq_faces (fun c => c) face_mgu es); auto.
      - exact sys_ok_glue.
      - apply (IHs _ _ Hs2); intros e He.
        exact (TE_sym _ _ _ _ (ty_eq_inst _ _ _ _ _ ET2 (Hsat e He))).
      - exact (T_conv _ _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Hu) HcT).
      - exact (T_conv _ _ _ _ _ (has_ty_cof_weaken _ _ _ _ _ Hw') HcT). }
    assert (Eb : tm_eq [] Gamma (unglue c f u) (unglue c f w0) B).
    { apply IHb, (nf_conv _ _ _ _ _ _ Hb2); [| exact EB2].
      exact (E_unglue _ _ _ _ _ _ _ _ _ _ Hw Ec2c Ecc2 Ef2 (E_refl _ _ _ _ Hw)). }
    apply (E_trans _ _ _ _ _ _ (E_glue_eta _ _ _ _ _ _ _ Hu)).
    apply (E_trans _ _ _ (glue c w0 (unglue c f w0))).
    { apply E_glue; auto.
      - apply entails_head.
      - apply entails_head.
      - exact (E_sym _ _ _ _ _
          (E_unglue_face _ _ _ T _ _ _ (has_ty_cof_weaken _ c _ _ _ Hu) (entails_head _ _))). }
    apply (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_glue_eta _ _ _ _ _ _ _ Hw'))).
    exact (E_conv _ _ _ _ _ _ E EA).
  - intros Gamma u e He IHe u2 H2.
    destruct (nf_of_ne_inv _ _ _ _ H2 (ne_of_head _ _ _ _ He)) as (w0 & A0 & _ & Hw0 & E & _).
    destruct (IHe _ _ Hw0) as [E1 EA1].
    exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ EA1))).
  - intros Gamma u Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (-> & Ew) & E & _).
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - intros Gamma u i Eu u2 H2.
    destruct (nf_of_inv _ _ _ _ H2) as (w0 & A0 & (j & Hj & -> & Ew) & E & _).
    injection Hj as <-.
    exact (E_trans _ _ _ _ _ _ Eu (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Ew) E)).
  - (* A stuck composition in the circle: its tubes are equal under the
       cofibration, as at [bool]. *)
    intros Gamma r r' a t b es s bn Hc Ha Ha' Hs IHs Hb IHb u2 H2.
    destruct (nf_of_inv _ _ _ _ H2)
      as (w0 & A0 & (es' & a0 & t' & b' & Hes & -> & -> & Hw & Ha0 & Ha0' & Hs' & Hb') & E & _).
    apply disj_inj in Hes; subst es'.
    assert (Hp : forall e, In e es -> proper e = true).
    { clear -Hs; induction Hs; intros e0 Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; auto. }
    destruct (has_ty_inv _ _ _ _ Hc) as (X & ((HA & Ht & Hb0 & _) & _) & _).
    destruct (has_ty_inv _ _ _ _ Hw) as (X' & ((_ & Ht' & Hb0' & _) & _) & _).
    pose proof (has_ty_wf_ctx _ _ _ _ Hc) as HG.
    assert (Haa0 : entails [a] a0).
    { apply (entails_cut _ _ _ Ha); apply (entails_weaken _ _ Ha0'); intros x [<- | []]; now left. }
    assert (Ha0a : entails [a0] a).
    { apply (entails_cut _ _ _ Ha0); apply (entails_weaken _ _ Ha'); intros x [<- | []]; now left. }
    assert (Ht'' : has_ty [cshift a] (dshift_ctx Gamma) t' TS1).
    { apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht').
      apply cof_le_cons_r; [apply cof_le_nil | exact (entails_shift _ _ Haa0)]. }
    assert (Et : tm_eq [cshift a] (dshift_ctx Gamma) t t' TS1).
    { apply (tm_eq_faces cshift (fun e => dup (face_mgu e)) es); auto.
      - exact sys_ok_tube.
      - apply (IHs _ _ Hs'); intros e _; apply TE_refl, W_s1, wf_ctx_dsubst, (wf_ctx_dshift _ _ HG).
      - exact (entails_shift _ _ Ha). }
    pose proof (IHb _ Hb') as Eb.
    apply (E_trans _ _ _ (com TS1 r r' a0 t' b')); [| exact E].
    apply (E_com [] Gamma TS1 TS1 r r r' r' a a0 t t' b b'); auto.
    + exact (TE_refl _ _ _ (W_s1 _ _ (wf_ctx_dshift _ _ HG))).
    + apply Entailment.E_refl.
    + apply Entailment.E_refl.
  - intros Gamma A A' u u' t _ IH Euu EAA u2 H2.
    pose proof (IH _ (nf_conv _ _ _ _ _ _ H2 (E_refl _ _ _ _ (nf_of_typed _ _ _ _ H2))
      (TE_sym _ _ _ _ EAA))) as E.
    exact (E_conv _ _ _ _ _ _ (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Euu) E) EAA).
  (* Normal types *)
  - intros Gamma HG C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (-> & _) & E); exact E.
  - intros Gamma HG C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (-> & _) & E); exact E.
  - intros Gamma A A' B B' HA IHA HB IHB C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (A2 & B2 & -> & HA2 & HB2) & E).
    pose proof (IHA _ HA2) as EA; pose proof (nfty_of_wf _ _ _ HA) as HAw.
    pose proof (IHB _ (nfty_of_binder _ _ _ _ _ HAw EA HB2)) as EB.
    exact (TE_trans _ _ _ _ _ (TE_pi _ _ _ _ _ _ HAw EA EB) E).
  - intros Gamma A A' B B' HA IHA HB IHB C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (A2 & B2 & -> & HA2 & HB2) & E).
    pose proof (IHA _ HA2) as EA; pose proof (nfty_of_wf _ _ _ HA) as HAw.
    pose proof (IHB _ (nfty_of_binder _ _ _ _ _ HAw EA HB2)) as EB.
    exact (TE_trans _ _ _ _ _ (TE_sigma _ _ _ _ _ _ HAw EA EB) E).
  - intros Gamma A A' a0 t0 a1 t1 HA IHA H0 IH0 H1 IH1 C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (A2 & b0 & b1 & -> & HA2 & H02 & H12) & E).
    pose proof (IHA _ HA2) as EA.
    pose proof (IH0 _ (nf_conv _ _ _ _ _ _ H02 (E_refl _ _ _ _ (nf_of_typed _ _ _ _ H02))
      (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d0 EA)))) as E0.
    pose proof (IH1 _ (nf_conv _ _ _ _ _ _ H12 (E_refl _ _ _ _ (nf_of_typed _ _ _ _ H12))
      (TE_sym _ _ _ _ (ty_eq_dsubst1 [] _ _ _ d1 EA)))) as E1.
    apply (TE_trans _ _ _ (TPath A2 b0 b1)); [apply TE_path; [exact EA | exact E0 | exact E1] | exact E].
  - (* A Glue type: the parts [T] are equal at each face, so under the
       cofibration, and the equivalences then likewise. *)
    intros Gamma c T f B es T' f' B' Hw Hc Hces Hesc HT IHT Hf IHf HB IHB C2 H2.
    destruct (nfty_of_inv _ _ _ H2) as (C0 & (c2 & T2 & f2 & B2 & es2 & -> & Hes & Hw2 & Hc2
      & Hc2es & Hesc2 & HT2 & Hf2 & HB2) & E).
    apply disj_inj in Hes; subst es2.
    pose proof (IHB _ HB2) as EB.
    destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (HBw & HTw & Hfw).
    destruct (wf_glue_inv _ _ _ _ _ _ Hw2) as (_ & HT2w & Hf2w).
    assert (Hcc2 : entails [c] c2).
    { apply (entails_cut_all _ _ Hesc2); intros x [<- | []]; exact Hces. }
    assert (Hc2c : entails [c2] c).
    { apply (entails_cut_all _ _ Hesc); intros x [<- | []]; exact Hc2es. }
    assert (Hle : cof_le [c] [c2]) by (intros x [<- | []]; exact Hcc2).
    assert (Hle0 : cof_le [c] []) by (intros x []).
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HT2w _ Hle) as HT2c.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf2w _ Hle) as Hf2c.
    pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EB _ Hle0) as EBc.
    assert (Hp : forall e, In e es -> proper e = true).
    { clear -HT; induction HT; intros e0 Hin; [destruct Hin |].
      destruct Hin as [<- | Hin]; auto. }
    pose proof (IHT _ HT2) as ETe.
    pose proof (ty_eq_faces es _ _ _ _ Hp ETe Hces HTw HT2c) as ET.
    pose proof (equiv_eq _ _ _ _ _ _ HTw (wf_ty_cof_cons _ _ _ _ HBw) ET EBc) as Eeq.
    assert (Ef : tm_eq [c] Gamma f f2 (equiv T B)).
    { apply (tm_eq_faces (fun c => c) face_mgu es); auto.
      - exact sys_ok_glue.
      - apply (IHf _ _ Hf2); intros e He; rewrite !ty_dsubst_equiv.
        apply equiv_eq; [exact (proj1 (ty_eq_wf_ty _ _ _ _ (ETe e He))) |
          exact (wf_ty_dsubst _ _ _ HBw) | exact (ETe e He) | exact (ty_eq_dsubst _ _ _ _ EB)].
      - exact (T_conv _ _ _ _ _ Hf2c (TE_sym _ _ _ _ Eeq)). }
    exact (TE_trans _ _ _ _ _ (TE_glue _ _ _ _ _ _ _ _ _ _ Hw Hcc2 Hc2c ET Ef EB) E).
  - intros Gamma C C2 C' _ IH EC C3 H3.
    exact (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EC) (IH _ H3)).
  (* Systems *)
  - intros Gamma T u k th T2 u2 H2 HT e [].
  - intros Gamma T u k th e es n s Hpe Hn IHn Hs IHs T2 u2 H2 HT e0 Hin.
    inversion H2; subst.
    destruct Hin as [<- | Hin].
    + apply IHn, (nf_conv _ _ _ _ _ _ H10 (E_refl _ _ _ _ (nf_of_typed _ _ _ _ H10))).
      exact (TE_sym _ _ _ _ (HT e (or_introl eq_refl))).
    + apply (IHs _ _ H11); [| exact Hin].
      intros e1 He1; apply HT; now right.
  - intros Gamma T T2 H2 e [].
  - intros Gamma T e es T0 S0 Hp HT0 IHT0 HS0 IHS0 T2 H2 e0 Hin.
    inversion H2; subst; destruct Hin as [<- | Hin]; eauto.
Qed.

Corollary ne_of_unique Gamma u1 u2 e A1 A2 :
  ne_of Gamma u1 e A1 -> ne_of Gamma u2 e A2 ->
  tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2.
Proof. intros H1 H2; exact (proj1 nf_of_unique_all _ _ _ _ H1 _ _ H2). Qed.

Corollary nf_of_unique Gamma A u1 u2 t :
  nf_of Gamma A u1 t -> nf_of Gamma A u2 t -> tm_eq [] Gamma u1 u2 A.
Proof. intros H1 H2; exact (proj1 (proj2 nf_of_unique_all) _ _ _ _ H1 _ H2). Qed.

Corollary nfty_of_unique Gamma C1 C2 C' :
  nfty_of Gamma C1 C' -> nfty_of Gamma C2 C' -> ty_eq [] Gamma C1 C2.
Proof. intros H1 H2; exact (proj1 (proj2 (proj2 nf_of_unique_all)) _ _ _ H1 _ H2). Qed.

(** * Examples *)

(** A term with the normal form [true] is [true]. *)
Example nf_of_true_unique u : nf_of [] TBool u ttrue -> tm_eq [] [] u ttrue TBool.
Proof. intros H; exact (nf_of_unique _ _ _ _ _ H nf_of_true). Qed.

(** A term with the normal form [base] is [base]. *)
Example nf_of_base_unique u : nf_of [] TS1 u tbase -> tm_eq [] [] u tbase TS1.
Proof. intros H; exact (nf_of_unique _ _ _ _ _ H nf_of_base). Qed.
