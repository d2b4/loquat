(** The agreement of C4's gluing family (Gluing.v) at a Σ type, from the
    agreement at its parts: the case of [glu_agree_] (GluingAgreeFamily.v) that
    moves the first and second projections from the relations at the closures of
    one stage to those of every later stage. Part (n4c3) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, for the clause of GluingClauses.v, moved from
    GluingAgreeFamily.v by the fix of a finding of a review of section 7.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingAgreeParts,
    CartesianUniverses.GluingInversion, CartesianUniverses.GluingTeq,
    CartesianUniverses.GluingTieMove, CartesianUniverses.NbePerIrrel,
    CartesianUniverses.NbePerLaws, CartesianUniverses.NbeRbPi,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeSubstWk,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export GluingAgreeParts.
From Loquat.CartesianUniverses Require Import GluingInversion GluingTeq GluingTieMove NbePerIrrel NbePerLaws NbeRbPi
  NbeRegular NbeSubstWk.
Import ListNotations.

Lemma gsigma_family_agree l A B rho delta A' B' rho' delta' RA0 RB0 RA RB R P0 E0 P0' E0' :
  teq_ l (uels l) (TSigma A B) rho delta (TSigma A' B') rho' delta' R ->
  teq_ l (uels l) A rho delta A' rho' delta' RA0 ->
  (forall a a', RA0 a a' ->
     teq_ l (uels l) B (ccons a rho) delta B' (ccons a' rho') delta' (RB0 a a')) ->
  (forall xi s,
     teq_ l (uels l) A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)
       A' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') (RA xi s)) ->
  (forall xi s a a', RA xi s a a' ->
     teq_ l (uels l) B (ccons a (cenv_ren xi (cenv_shift s rho))) (dcomp s delta)
       B' (ccons a' (cenv_ren xi (cenv_shift s rho'))) (dcomp s delta') (RB xi s a a')) ->
  (forall xi s, cereg (cenv_ren xi (cenv_shift s rho)) -> cereg (cenv_ren xi (cenv_shift s rho')) ->
     forall P E P' E',
     glu_ l (gels l) A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) P E ->
     glu_ l (gels l) A' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') P' E' ->
     gagree (RA xi s) P E P' E') ->
  (forall xi s a a', RA xi s a a' ->
     cereg (ccons a (cenv_ren xi (cenv_shift s rho))) -> cereg (ccons a' (cenv_ren xi (cenv_shift s rho'))) ->
     forall P E P' E',
     glu_ l (gels l) B (ccons a (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) P E ->
     glu_ l (gels l) B' (ccons a' (cenv_ren xi (cenv_shift s rho'))) (dcomp s delta') P' E' ->
     gagree (RB xi s a a') P E P' E') ->
  (forall c c', R c c' ->
     creg c /\ creg c' /\ RA0 (cfst c) (cfst c') /\ RB0 (cfst c) (cfst c') (csnd c) (csnd c')) ->
  cereg rho -> cereg rho' ->
  glu_ l (gels l) (TSigma A B) rho delta P0 E0 -> glu_ l (gels l) (TSigma A' B') rho' delta' P0' E0' ->
  gagree R P0 E0 P0' E0'.
Proof.
  intros D0 HA0 HB0 HA HB IHA IHB HR Gr Gr' D1 D2.
  assert (St := tyof_teq l _ _ _ _ _ _ Gr Gr' (ex_intro _ _ D0)).
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D1) as (PA & EA & PB & EB & DA & DB & HP1 & HE1).
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D2) as (PA' & EA' & PB' & EB' & DA' & DB' & HP2 & HE2).
  assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
  assert (Rr' := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr')).
  assert (CL := parts_cl l A A' rho rho' delta delta' RA Gr Gr' HA).
  assert (CR := parts_cr l A A' rho rho' delta delta' RA Gr Gr' HA).
  assert (SA : forall xi s, gagree (RA xi s) (PA xi s) (EA xi s) (PA' xi s) (EA' xi s))
    by (intros xi s; exact (IHA xi s (Rr xi s) (Rr' xi s) _ _ _ _ (DA xi s) (DA' xi s))).
  assert (DBl := fun xi s x (Rx : RA xi s x x) => DB xi s x (proj1 (CL _ _ _) Rx)).
  assert (DBr := fun xi s x (Rx : RA xi s x x) => DB' xi s x (proj1 (CR _ _ _) Rx)).
  assert (SB := parts_agree l A A' B B' rho rho' delta delta' PB PB' EB EB' RA RB Gr Gr' HA DBl DBr
    (fun xi s a a' Ra G1 G2 => IHB xi s a a' Ra G1 G2)).
  assert (FA : cteq_fam l A rho delta A' rho' delta') by (intros xi s; exact (ex_intro _ _ (HA xi s))).
  assert (SG := fun Gamma T => gty_rel_agree l Gamma T A rho delta A' rho' delta' Gr Gr' FA).
  assert (Em : ceenv rho (cenv_ren (fun n => n) (cenv_shift dvar rho))) by exact (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr)).
  assert (Em' : ceenv rho' (cenv_ren (fun n => n) (cenv_shift dvar rho'))) by exact (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr')).
  assert (Sd := seq_sym _ _ (dcomp_id_l delta)).
  assert (Sd' := seq_sym _ _ (dcomp_id_l delta')).
  assert (Em0 := ceenv_sym _ _ (ceenv_shift_dvar _ Gr)).
  assert (Em0' := ceenv_sym _ _ (ceenv_shift_dvar _ Gr')).
  refine (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 _ _).
  + exact (gpair_agree _ _ _ _ _ _ _ _ _ _ _ _ RA Gr CL CR SA (fun xi s x Rx => proj1 (SB xi s x x Rx)) SG _ _ _ St).
  + intros Gamma T u c c' Hc; destruct (HR _ _ Hc) as (Rc & Rc' & Rf0 & Rs0).
    pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ HA0 (cereg_mono _ Gr) (cereg_mono _ Gr'))) as HA0'.
    destruct (proj2 (teq_sym_lvl _ _ _ _ _ _ _ _ HA0 (cereg_mono _ Gr) (cereg_mono _ Gr'))) as [Sy Tr].
    assert (Rf : RA (fun n => n) dvar (cfst c) (cfst c')) by
      exact (teq_rel_move l _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA0 (HA _ _) Gr Gr' (Rr _ _) (Rr' _ _) Em Sd Rf0).
    assert (Eshift : forall xi, ceenv (cenv_ren xi rho) (cenv_ren xi (cenv_shift dvar rho)))
      by (intros xi; exact (ceenv_ren _ _ _ Em0)).
    assert (Eshift' : forall xi, ceenv (cenv_ren xi rho') (cenv_ren xi (cenv_shift dvar rho')))
      by (intros xi; exact (ceenv_ren _ _ _ Em0')).
    assert (Rx : forall xi x y, creg x -> creg y -> comp_eq x (cren xi (cfst c)) -> comp_eq y (cren xi (cfst c')) ->
      RA xi dvar x y).
    { intros xi x y Rg Rg' Ex Ey.
      refine (proj2 (teq_ext_lvl _ _ _ _ _ _ _ _ (HA xi dvar) (Rr _ _) (Rr' _ _)) _ _ _ _ _
        (comp_eq_sym _ _ Ex) (comp_eq_sym _ _ Ey) Rg Rg').
      exact (teq_rel_ren_move l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA0 (HA _ _) Gr Gr' (Rr _ _) (Rr' _ _) (Eshift _) Sd (Eshift' _) Sd' Rf0). }
    refine (gsigma_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA Gr CL CR SA (fun xi s x Rx => proj1 (SB xi s x x Rx)) SG _ _ _ _ _ _ _ St Rc Rc' _ _ _ Rf Rx _ _).
    * intros xi s t x y Rxy.
      apply (proj1 (cper_iff l _ _ _ _ _ _ _ _ _ (Rr _ _) (Rr' _ _) (HA _ _))).
      exact (cper_later _ _ _ _ _ _ _ _ Gr (proj2 (cper_iff l _ _ _ _ _ _ _ _ _ (Rr _ _) (Rr' _ _) (HA _ _)) Rxy)).
    * exact (cper_every_dvar l _ _ _ _ _ _ _ _ Gr Gr' FA (proj2 (cper_iff l _ _ _ _ _ _ _ _ _ Gr Gr' HA0) (Tr _ _ _ Rf0 (Sy _ _ Rf0)))).
    * exact (cper_every_dvar l _ _ _ _ _ _ _ _ Gr' Gr (cteq_fam_sym _ _ _ _ _ _ _ Gr Gr' FA)
        (proj2 (cper_iff_r l _ _ _ _ _ _ _ _ _ Gr Gr' HA0) (Tr _ _ _ (Sy _ _ Rf0) Rf0))).
    * intros xi x y Rg Rg' Ex Ey Delta X t.
      assert (Rxy := Rx _ _ _ Rg Rg' Ex Ey).
      assert (Rf1 := proj1 (cper_reg _ _ _ _ _ (proj2 (cper_iff l _ _ _ _ _ _ _ _ _ Gr Gr' HA0) Rf0))).
      assert (Rf2 := proj2 (cper_reg _ _ _ _ _ (proj2 (cper_iff l _ _ _ _ _ _ _ _ _ Gr Gr' HA0) Rf0))).
      refine (proj2 (SB _ _ _ _ Rxy) _ _ _ _ _ _).
      refine (teq_rel_ren_move l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HB0 _ _ Rf0) (HB _ _ _ _ Rxy) (cereg_ccons _ _ Rf1 Gr) (cereg_ccons _ _ Rf2 Gr')
        (cereg_ccons _ _ Rg (Rr _ _)) (cereg_ccons _ _ Rg' (Rr' _ _)) _ Sd _ Sd' Rs0).
      -- intros [| k]; [exact (comp_eq_sym _ _ Ex) | exact (Eshift xi k)].
      -- intros [| k]; [exact (comp_eq_sym _ _ Ey) | exact (Eshift' xi k)].
    * intros xi x y Rg Rg' Ex Ey Delta X t Ht.
      assert (Pxy := proj2 (cper_iff l _ _ _ _ _ _ _ _ _ (Rr _ _) (Rr' _ _) (HA _ _)) (Rx _ _ _ Rg Rg' Ex Ey)).
      split.
      -- exact (gtie_part_move l _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr' FA Pxy Ht).
      -- exact (gtie_part_move l _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr' FA (cper_sym _ _ _ _ _ (Rr _ _) Pxy) Ht).
Qed.
