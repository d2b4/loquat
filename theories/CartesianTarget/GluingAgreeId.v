(** The cases at identity types of the agreement of C5's gluing family
    (GluingAgreeFamily.v): two derivations at identity types related in
    the completeness model define the same relation on types and agree
    on related computations. Related computations read, at the identity
    stage, pairs with equivalent cofibrations and related paths, or one
    neutral; a pair excludes a neutral on a monotone computation, and
    its cofibration is unique (NbeSumIdLaws.v). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following the case at Π of C4's
    GluingAgreeFamily.v (CartesianUniverses), for the clause of
    GluingClauses.v at identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingAgreeSum.
From Loquat.CartesianTarget Require Import NbeRbSum.
Import ListNotations.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

  (** A part's relations agree on a pair related at the identity renaming
      and stage, read along the move of a computation to that stage. *)
  (** * Identity types *)

  Lemma gid_family_agree A a0 a1 rho delta A' a0' a1' rho' delta' RA RP R PA EA PP EP PA' EA' PP' EP' :
    cereg rho -> cereg rho' ->
    (forall xi s, glu_ l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
    (forall xi s, glu_ l G A' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') (PA' xi s) (EA' xi s)) ->
    (forall xi s, glu_ l G (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)
       (PP xi s) (EP xi s)) ->
    (forall xi s, glu_ l G (TPath (ty_dshift A') a0' a1') (cenv_ren xi (cenv_shift s rho')) (dcomp s delta')
       (PP' xi s) (EP' xi s)) ->
    (forall xi s, gagree (RA xi s) (PA xi s) (EA xi s) (PA' xi s) (EA' xi s)) ->
    (forall xi s, gagree (RP xi s) (PP xi s) (EP xi s) (PP' xi s) (EP' xi s)) ->
    (forall Gamma T, gty_rel Gamma T A rho delta <-> gty_rel Gamma T A' rho' delta') ->
    gty_same (tyof (TId A a0 a1) rho delta) (tyof (TId A' a0' a1') rho' delta') ->
    RA (fun n => n) dvar (ceval a0 (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta))
      (ceval a0' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta')) ->
    RA (fun n => n) dvar (ceval a1 (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta))
      (ceval a1' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta')) ->
    (forall c c', R c c' -> creg c /\ creg c' /\
       id_at (RP (fun n => n) dvar) (cren (fun n => n) (comp_shift dvar c)) (cren (fun n => n) (comp_shift dvar c'))) ->
    gagree R (gid_ty A a0 a1 rho delta PA EA PP) (gid_tm A a0 a1 rho delta PA EA PP EP)
      (gid_ty A' a0' a1' rho' delta' PA' EA' PP') (gid_tm A' a0' a1' rho' delta' PA' EA' PP' EP').
  Proof.
    intros Gr Gr' DA DA' DP DP' SA SP GA St H0 H1 HR.
    assert (Gi := cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)).
    assert (Gi' := cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr')).
    (* An endpoint's relation agrees along the move of its value to the
       identity stage. *)
    assert (Se : forall a a', RA (fun n => n) dvar
        (ceval a (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta))
        (ceval a' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta')) ->
      forall Gamma T t, EA (fun n => n) dvar Gamma T t (ceval a rho delta) <->
        EA' (fun n => n) dvar Gamma T t (ceval a' rho' delta')).
    { intros a a' Ra Gamma T t.
      exact (gagree_along l G Gext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gamma T t (DA _ _) (DA' _ _) Gi Gi' (SA _ _) Ra
        (creg_eval _ _ _ Gr) (creg_eval _ _ _ Gr') (creg_eval _ _ _ Gi) (creg_eval _ _ _ Gi')
        (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr)) (seq_sym _ _ (dcomp_id_l _)))
        (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr')) (seq_sym _ _ (dcomp_id_l _)))). }
    assert (Sp : forall Gamma T1 t0 t1,
      gid_parts A a0 a1 rho delta PA EA PP Gamma T1 t0 t1 <-> gid_parts A' a0' a1' rho' delta' PA' EA' PP' Gamma T1 t0 t1).
    { intros Gamma T1 t0 t1; split; intros (G1 & H & K0 & K1); (split; [apply GA; exact G1 |]).
      - split; [| exact (Logic.conj (proj1 (Se _ _ H0 _ _ _) K0) (proj1 (Se _ _ H1 _ _ _) K1))].
        intros s xi Delta Hxi HD; destruct (H s xi Delta Hxi HD) as [K2 K3].
        exact (Logic.conj (proj1 (proj1 (SA xi s) _ _) K2) (proj1 (proj1 (SP xi s) _ _) K3)).
      - split; [| exact (Logic.conj (proj2 (Se _ _ H0 _ _ _) K0) (proj2 (Se _ _ H1 _ _ _) K1))].
        intros s xi Delta Hxi HD; destruct (H s xi Delta Hxi HD) as [K2 K3].
        exact (Logic.conj (proj2 (proj1 (SA xi s) _ _) K2) (proj2 (proj1 (SP xi s) _ _) K3)). }
    split.
    - intros Gamma T; split; intros (Ht & T1 & t0 & t1 & E1 & Hp);
        (split; [apply St; exact Ht | exists T1, t0, t1; split; [exact E1 | apply Sp; exact Hp]]).
    - intros Gamma T u c c' Hc; destruct (HR c c' Hc) as (Rc & Rc' & _ & _ & Hs).
      assert (Mc := creg_mono _ Rc); assert (Mc' := creg_mono _ Rc').
      assert (Ex := comp_eq_ren_id_dvar _ Rc); assert (Ex' := comp_eq_ren_id_dvar _ Rc').
      assert (Pp := gpart_agree_dvar l G Gext _ _ _ _ _ _ _ _ _ _ _ cidpath c c' Gr Gr' (DP _ _) (DP' _ _) (SP _ _)
        creg_idpath comp_eq_idpath Rc Rc').
      assert (Hs2 : (exists k k', cidp c k /\ cidp c' k' /\ entails [k] k' /\ entails [k'] k /\
          forall Delta X p, EP (fun n => n) dvar Delta X p (cidpath c) <-> EP' (fun n => n) dvar Delta X p (cidpath c')) \/
        (exists e, cneut_id c e /\ cneut_id c' e)).
      { destruct Hs as [(k & k' & L & L' & Hk & Ro) | (e & N & N')].
        - left; exists k, k'; split; [exact (cidp_ext _ _ _ Ex L) | split; [exact (cidp_ext _ _ _ Ex' L') |]].
          split; [| split; [| exact (Pp Ro)]]; apply entails_complete; intros s Hs; apply Hk; apply Hs; now left.
        - right; exists e; exact (Logic.conj (cneut_id_ext _ _ _ Ex N) (cneut_id_ext _ _ _ Ex' N')). }
      clear Hs Pp.
      split; intros (Hb & T1 & t0 & t1 & E1 & Hp & H);
        (split; [first [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb)
                       | exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb)] |]);
        exists T1, t0, t1; (split; [exact E1 | split; [apply Sp; exact Hp |]]);
        destruct H as [(cf & cf' & p & Hcf & F1 & F2 & Eu & Ep & Hw) | (e & Hn & Hf)];
        destruct Hs2 as [(k & k' & L & L' & K1 & K2 & Q) | (e' & N & N')].
      (* from the left *)
      + rewrite <- (cidp_unique _ Mc _ _ Hcf L) in K1, K2.
        left; exists cf, k', p; split; [exact L' |].
        split; [exact (entails_one_trans _ _ _ F1 K1) | split; [exact (entails_one_trans _ _ _ K2 F2) |]].
        exact (Logic.conj Eu (Logic.conj Ep (proj1 (Q _ _ _) Hw))).
      + destruct (cidp_cneut _ Mc _ _ Hcf (cneut_id_cneut _ _ N)).
      + destruct (cidp_cneut _ Mc _ _ L (cneut_id_cneut _ _ Hn)).
      + right; exists e; split; [| exact Hf].
        rewrite (cneut_unique _ Mc _ _ (cneut_id_cneut _ _ Hn) (cneut_id_cneut _ _ N)); exact N'.
      (* from the right *)
      + rewrite <- (cidp_unique _ Mc' _ _ Hcf L') in K1, K2.
        left; exists cf, k, p; split; [exact L |].
        split; [exact (entails_one_trans _ _ _ F1 K2) | split; [exact (entails_one_trans _ _ _ K1 F2) |]].
        exact (Logic.conj Eu (Logic.conj Ep (proj2 (Q _ _ _) Hw))).
      + destruct (cidp_cneut _ Mc' _ _ Hcf (cneut_id_cneut _ _ N')).
      + destruct (cidp_cneut _ Mc' _ _ L' (cneut_id_cneut _ _ Hn)).
      + right; exists e; split; [| exact Hf].
        rewrite (cneut_unique _ Mc' _ _ (cneut_id_cneut _ _ Hn) (cneut_id_cneut _ _ N')); exact N.
  Qed.
  Lemma glu_id_agree A a0 a1 rho delta A' a0' a1' rho' delta' RA RP R P E P' E' : cereg rho -> cereg rho' ->
    (forall xi s P E P' E', glu_ l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) P E ->
       glu_ l G A' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') P' E' -> gagree (RA xi s) P E P' E') ->
    (forall xi s P E P' E', glu_ l G (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) P E ->
       glu_ l G (TPath (ty_dshift A') a0' a1') (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') P' E' ->
       gagree (RP xi s) P E P' E') ->
    (forall Gamma T, gty_rel Gamma T A rho delta <-> gty_rel Gamma T A' rho' delta') ->
    gty_same (tyof (TId A a0 a1) rho delta) (tyof (TId A' a0' a1') rho' delta') ->
    RA (fun n => n) dvar (ceval a0 (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta))
      (ceval a0' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta')) ->
    RA (fun n => n) dvar (ceval a1 (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta))
      (ceval a1' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta')) ->
    (forall c c', R c c' -> creg c /\ creg c' /\
       id_at (RP (fun n => n) dvar) (cren (fun n => n) (comp_shift dvar c)) (cren (fun n => n) (comp_shift dvar c'))) ->
    glu_ l G (TId A a0 a1) rho delta P E -> glu_ l G (TId A' a0' a1') rho' delta' P' E' -> gagree R P E P' E'.
  Proof.
    intros Gr Gr' IA IP GA St H0 H1 HR D1 D2.
    destruct (glu_id_inv _ _ _ _ _ _ _ _ _ D1) as (PA & EA & PP & EP & DA & DP & HP1 & HE1).
    destruct (glu_id_inv _ _ _ _ _ _ _ _ _ D2) as (PA' & EA' & PP' & EP' & DA' & DP' & HP2 & HE2).
    destruct (gid_family_agree _ _ _ _ _ _ _ _ _ _ _ _ R _ _ _ _ _ _ _ _ Gr Gr' DA DA' DP DP'
      (fun xi s => IA _ _ _ _ _ _ (DA xi s) (DA' xi s)) (fun xi s => IP _ _ _ _ _ _ (DP xi s) (DP' xi s))
      GA St H0 H1 HR) as [S1 S2].
    exact (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 S1 S2).
  Qed.
End Family.

(** * Examples *)

(** A computation reading a pair reads no neutral. *)
Example cidp_no_cneut_id c cf e : creg c -> cidp c cf -> cneut_id c e -> False.
Proof. intros Rc L N; exact (cidp_cneut _ (creg_mono _ Rc) _ _ L (cneut_id_cneut _ _ N)). Qed.
