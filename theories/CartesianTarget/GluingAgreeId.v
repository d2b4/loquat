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
From Loquat.CartesianTarget Require Import NbeRbSum NbeGlueCodes NbeRenLaws.
Import ListNotations.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

  (** * Identity types *)

  (** A value at a later stage is equal to the value at the renamed move
      of its closure there. *)
  Lemma comp_eq_later_eval tau a rho delta : cereg rho ->
    comp_eq (comp_shift tau (ceval a rho delta))
      (ceval a (cenv_ren (fun n => n) (cenv_shift (dcomp tau dvar) rho)) (dcomp (dcomp tau dvar) delta)).
  Proof.
    intros Gr; refine (comp_eq_trans _ _ _ (comp_eq_later_move tau _ (creg_eval _ _ _ Gr)) _).
    refine (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_eval _ _ _ _ Gr)) _).
    exact (comp_eq_ren_eval _ _ _ _).
  Qed.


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
    (forall s, RA (fun n => n) s (ceval a0 (cenv_ren (fun n => n) (cenv_shift s rho)) (dcomp s delta))
      (ceval a0' (cenv_ren (fun n => n) (cenv_shift s rho')) (dcomp s delta'))) ->
    (forall s, RA (fun n => n) s (ceval a1 (cenv_ren (fun n => n) (cenv_shift s rho)) (dcomp s delta))
      (ceval a1' (cenv_ren (fun n => n) (cenv_shift s rho')) (dcomp s delta'))) ->
    (forall Gamma T t, gty_rel Gamma T A rho delta ->
       (gtie Gamma T t (ceval a0 rho delta) <-> gtie Gamma T t (ceval a0' rho' delta'))) ->
    (forall Gamma T t, gty_rel Gamma T A rho delta ->
       (gtie Gamma T t (ceval a1 rho delta) <-> gtie Gamma T t (ceval a1' rho' delta'))) ->
    (forall c c', R c c' -> creg c /\ creg c' /\ forall s,
       id_at (RP (fun n => n) s) (cren (fun n => n) (comp_shift s c)) (cren (fun n => n) (comp_shift s c'))) ->
    gagree R (gid_ty A a0 a1 rho delta PA EA PP) (gid_tm A a0 a1 rho delta PA EA PP EP)
      (gid_ty A' a0' a1' rho' delta' PA' EA' PP') (gid_tm A' a0' a1' rho' delta' PA' EA' PP' EP').
  Proof.
    intros Gr Gr' DA DA' DP DP' SA SP GA St H0 H1 Y0 Y1 HR.
    (* An endpoint's relation agrees, at each later stage, along the move
       of its value there. *)
    assert (Se : forall a a', (forall s, RA (fun n => n) s
        (ceval a (cenv_ren (fun n => n) (cenv_shift s rho)) (dcomp s delta))
        (ceval a' (cenv_ren (fun n => n) (cenv_shift s rho')) (dcomp s delta'))) ->
      (forall Gamma T t, gty_rel Gamma T A rho delta ->
         (gtie Gamma T t (ceval a rho delta) <-> gtie Gamma T t (ceval a' rho' delta'))) ->
      forall Gamma T t, gty_rel Gamma T A rho delta ->
        gend EA Gamma T t (ceval a rho delta) <-> gend EA' Gamma T t (ceval a' rho' delta')).
    { intros a a' Ra Ta Gamma T t Gt.
      assert (Gs := fun s => cereg_ren (fun n => n) _ (cereg_shift s _ Gr)).
      assert (Gs' := fun s => cereg_ren (fun n => n) _ (cereg_shift s _ Gr')).
      split; intros [H Y]; split; [| exact (proj1 (Ta _ _ _ Gt) Y) | | exact (proj2 (Ta _ _ _ Gt) Y)]; intros tau.
      - refine (proj1 (gagree_along l G Gext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (DA _ _) (DA' _ _) (Gs _) (Gs' _)
          (SA _ _) (Ra _) (creg_shift _ _ (creg_eval _ _ _ Gr)) (creg_shift _ _ (creg_eval _ _ _ Gr'))
          (creg_eval _ _ _ (Gs _)) (creg_eval _ _ _ (Gs' _)) (comp_eq_later_eval tau a _ _ Gr)
          (comp_eq_later_eval tau a' _ _ Gr')) (H tau)).
      - refine (proj2 (gagree_along l G Gext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (DA _ _) (DA' _ _) (Gs _) (Gs' _)
          (SA _ _) (Ra _) (creg_shift _ _ (creg_eval _ _ _ Gr)) (creg_shift _ _ (creg_eval _ _ _ Gr'))
          (creg_eval _ _ _ (Gs _)) (creg_eval _ _ _ (Gs' _)) (comp_eq_later_eval tau a _ _ Gr)
          (comp_eq_later_eval tau a' _ _ Gr')) (H tau)). }
    assert (Sp : forall Gamma T1 t0 t1,
      gid_parts A a0 a1 rho delta PA EA PP Gamma T1 t0 t1 <-> gid_parts A' a0' a1' rho' delta' PA' EA' PP' Gamma T1 t0 t1).
    { intros Gamma T1 t0 t1; split; intros (G1 & H & K0 & K1).
      - split; [apply GA; exact G1 |].
        split; [| exact (Logic.conj (proj1 (Se _ _ H0 Y0 _ _ _ G1) K0) (proj1 (Se _ _ H1 Y1 _ _ _ G1) K1))].
        intros s xi Delta Hxi HD; destruct (H s xi Delta Hxi HD) as [K2 K3].
        exact (Logic.conj (proj1 (proj1 (SA xi s) _ _) K2) (proj1 (proj1 (SP xi s) _ _) K3)).
      - pose proof (proj2 (GA _ _) G1) as G0; split; [exact G0 |].
        split; [| exact (Logic.conj (proj2 (Se _ _ H0 Y0 _ _ _ G0) K0) (proj2 (Se _ _ H1 Y1 _ _ _ G0) K1))].
        intros s xi Delta Hxi HD; destruct (H s xi Delta Hxi HD) as [K2 K3].
        exact (Logic.conj (proj2 (proj1 (SA xi s) _ _) K2) (proj2 (proj1 (SP xi s) _ _) K3)). }
    split.
    - intros Gamma T; split; intros (Ht & T1 & t0 & t1 & E1 & Hp);
        (split; [apply St; exact Ht | exists T1, t0, t1; split; [exact E1 | apply Sp; exact Hp]]).
    - intros Gamma T u c c' Hc; destruct (HR c c' Hc) as (Rc & Rc' & Hs).
      assert (Mc := creg_mono _ Rc); assert (Mc' := creg_mono _ Rc').
      assert (Ex := comp_eq_ren_id_dvar _ Rc); assert (Ex' := comp_eq_ren_id_dvar _ Rc').
      assert (Ms := fun s => creg_mono _ (creg_ren (fun n => n) _ (creg_shift s _ Rc))).
      destruct (Hs dvar) as (Sc & _ & Hs0); apply (cstab_ext _ _ Ex) in Sc.
      (* At a later stage, the computation still reads a pair, and the
         paths are related there. *)
      assert (Pp : forall k, cidp c k -> forall tau Delta X p,
          EP (fun n => n) (dcomp tau dvar) Delta X p (cidpath (comp_shift tau c)) <->
          EP' (fun n => n) (dcomp tau dvar) Delta X p (cidpath (comp_shift tau c'))).
      { intros k L tau; apply (gpart_agree_later l G Gext _ _ _ _ _ _ _ _ _ _ _ cidpath c c' tau Gr Gr'
          (DP _ _) (DP' _ _) (SP _ _) creg_idpath comp_eq_idpath Rc Rc').
        destruct (proj2 (proj2 (Sc (dcomp tau dvar))) k L) as (k2 & L2 & _).
        apply (cidp_ext _ _ _ (comp_eq_sym _ _ (comp_eq_ren_id _))) in L2.
        destruct (Hs (dcomp tau dvar)) as (_ & _ & [(? & ? & _ & _ & _ & Ro) | (e & N & _)]); [exact Ro |].
        destruct (cidp_cneut _ (Ms _) _ _ L2 (cneut_id_cneut _ _ N)). }
      assert (Hs2 : (exists k k', cidp c k /\ cidp c' k' /\ entails [k] k' /\ entails [k'] k /\
          forall tau Delta X p, EP (fun n => n) (dcomp tau dvar) Delta X p (cidpath (comp_shift tau c)) <->
            EP' (fun n => n) (dcomp tau dvar) Delta X p (cidpath (comp_shift tau c'))) \/
        (exists e, cneut_id c e /\ cneut_id c' e)).
      { destruct Hs0 as [(k & k' & L & L' & Hk & _) | (e & N & N')].
        - apply (cidp_ext _ _ _ Ex) in L; apply (cidp_ext _ _ _ Ex') in L'.
          left; exists k, k'; split; [exact L | split; [exact L' |]].
          split; [| split; [| exact (Pp _ L)]]; apply entails_complete; intros s Hs1; apply Hk; apply Hs1; now left.
        - right; exists e; exact (Logic.conj (cneut_id_ext _ _ _ Ex N) (cneut_id_ext _ _ _ Ex' N')). }
      clear Hs Hs0 Pp.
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
        exact (Logic.conj Eu (Logic.conj Ep (fun tau => proj1 (Q tau _ _ _) (Hw tau)))).
      + destruct (cidp_cneut _ Mc _ _ Hcf (cneut_id_cneut _ _ N)).
      + destruct (cidp_cneut _ Mc _ _ L (cneut_id_cneut _ _ Hn)).
      + right; exists e; split; [| exact Hf].
        rewrite (cneut_unique _ Mc _ _ (cneut_id_cneut _ _ Hn) (cneut_id_cneut _ _ N)); exact N'.
      (* from the right *)
      + rewrite <- (cidp_unique _ Mc' _ _ Hcf L') in K1, K2.
        left; exists cf, k, p; split; [exact L |].
        split; [exact (entails_one_trans _ _ _ F1 K2) | split; [exact (entails_one_trans _ _ _ K1 F2) |]].
        exact (Logic.conj Eu (Logic.conj Ep (fun tau => proj2 (Q tau _ _ _) (Hw tau)))).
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
    (forall s, RA (fun n => n) s (ceval a0 (cenv_ren (fun n => n) (cenv_shift s rho)) (dcomp s delta))
      (ceval a0' (cenv_ren (fun n => n) (cenv_shift s rho')) (dcomp s delta'))) ->
    (forall s, RA (fun n => n) s (ceval a1 (cenv_ren (fun n => n) (cenv_shift s rho)) (dcomp s delta))
      (ceval a1' (cenv_ren (fun n => n) (cenv_shift s rho')) (dcomp s delta'))) ->
    (forall Gamma T t, gty_rel Gamma T A rho delta ->
       (gtie Gamma T t (ceval a0 rho delta) <-> gtie Gamma T t (ceval a0' rho' delta'))) ->
    (forall Gamma T t, gty_rel Gamma T A rho delta ->
       (gtie Gamma T t (ceval a1 rho delta) <-> gtie Gamma T t (ceval a1' rho' delta'))) ->
    (forall c c', R c c' -> creg c /\ creg c' /\ forall s,
       id_at (RP (fun n => n) s) (cren (fun n => n) (comp_shift s c)) (cren (fun n => n) (comp_shift s c'))) ->
    glu_ l G (TId A a0 a1) rho delta P E -> glu_ l G (TId A' a0' a1') rho' delta' P' E' -> gagree R P E P' E'.
  Proof.
    intros Gr Gr' IA IP GA St H0 H1 Y0 Y1 HR D1 D2.
    destruct (glu_id_inv _ _ _ _ _ _ _ _ _ D1) as (PA & EA & PP & EP & DA & DP & HP1 & HE1).
    destruct (glu_id_inv _ _ _ _ _ _ _ _ _ D2) as (PA' & EA' & PP' & EP' & DA' & DP' & HP2 & HE2).
    destruct (gid_family_agree _ _ _ _ _ _ _ _ _ _ _ _ R _ _ _ _ _ _ _ _ Gr Gr' DA DA' DP DP'
      (fun xi s => IA _ _ _ _ _ _ (DA xi s) (DA' xi s)) (fun xi s => IP _ _ _ _ _ _ (DP xi s) (DP' xi s))
      GA St H0 H1 Y0 Y1 HR) as [S1 S2].
    exact (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 S1 S2).
  Qed.
End Family.

(** * Examples *)

(** A computation reading a pair reads no neutral. *)
Example cidp_no_cneut_id c cf e : creg c -> cidp c cf -> cneut_id c e -> False.
Proof. intros Rc L N; exact (cidp_cneut _ (creg_mono _ Rc) _ _ L (cneut_id_cneut _ _ N)). Qed.
