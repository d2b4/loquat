(** The relations of two derivations of C4's gluing family (Gluing.v) at
    closures the completeness model relates agree: the types are the same,
    and the terms are at pairs the model relates. By induction on the
    model's derivation, and on the level for the universe. A clause that
    reads a closure's parts, a path's endpoints or a Glue type's [unglue]
    reads them through its own closure; this relates the two closures.
    Part (n4c3) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after McTT, theories/Core/Soundness/LogicalRelation/
    Lemmas.v at commit 2643df3 (MIT), whose [glu_univ_elem_per_univ_typ_iff]
    gives related closures the same relations; here the term relations
    are the same only at pairs the model relates, since a Glue clause
    reads [unglue] through its own closure.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingAgreeGlue,
    CartesianUniverses.GluingAgreeParts, CartesianUniverses.GluingInversion,
    CartesianUniverses.GluingTeq, CartesianUniverses.GluingTieMove,
    CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeKanBool, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbePer, CartesianUniverses.NbePerIrrel,
    CartesianUniverses.NbePerLaws, CartesianUniverses.NbeRbPi,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeS1Laws,
    CartesianUniverses.NbeSubstWk, CartesianInterval.Decision,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Wf_nat.
From Loquat.CartesianInterval Require Import Decision Stages.
From Loquat.CartesianUniverses Require Export GluingAgreeGlue GluingAgreeParts.
From Loquat.CartesianUniverses Require Import GluingInversion GluingTeq GluingTieMove NbeCtx NbeKanBool NbeNeApp NbePer
  NbePerIrrel NbePerLaws NbeRbPi NbeRegular NbeS1Laws NbeSubstWk.
Import ListNotations.

(** * At a level *)

Section Family.
  Variable l : nat.
  Hypothesis Gagree : forall j, j < l -> forall A rho delta A' rho' delta' R,
    teq j A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
    forall Gamma T, gels l j A rho delta Gamma T <-> gels l j A' rho' delta' Gamma T.

  Let Gx := fun j (_ : j < l) => gels_ext l j.

  Theorem glu_agree_ A rho delta A' rho' delta' R :
    teq_ l (uels l) A rho delta A' rho' delta' R ->
    teq_ l (uels l) A rho delta A' rho' delta' R ->
    cereg rho -> cereg rho' ->
    forall P E P' E', glu_ l (gels l) A rho delta P E -> glu_ l (gels l) A' rho' delta' P' E' ->
    gagree R P E P' E'.
  Proof.
    induction 1 as
      [ rho delta rho' delta' R HR | rho delta rho' delta' R HR | j rho delta rho' delta' R Hj HR
      | A B rho delta A' B' rho' delta' RA RB R HA IHA HB IHB HR
      | A B rho delta A' B' rho' delta' RA0 RB0 RA RB R HA0 IHA0 HB0 IHB0 HA IHA HB IHB HF HR
      | A a0 a1 rho delta A' a0' a1' rho' delta' RA RA0 RA1 R HA IHA HA0 IHA0 HA1 IHA1 H0 H1 HR
      | a T f B rho delta a' T' f' B' rho' delta' RB0 RB RT RT2 R RE Hoff Hoff' Hdec HB0 IHB0 HB IHB
          HT IHT HT2 IHT2 Hm H1 H2 H3 H4 HR HE IHE Hf
      | a T f B rho delta A' rho' delta' R Hon HT IHT
      | A rho delta a' T' f' B' rho' delta' R Hl Hon HT IHT
      | t rho delta A' rho' delta' Rn R Hc HD IHD HN IHN HM IHM Hh
      | A rho delta t' rho' delta' Rn R Hl Hc HD IHD HN IHN HM IHM Hh
      | t rho delta t' rho' delta' Rs R Rq Rq' He Hs Hr IHr HR Hc1 Hq IHq Hc2 Hq' IHq' Hn IHn Hn' IHn' Hh Hh' ];
      intros D0 Gr Gr' P0 E0 P0' E0' D1 D2;
      assert (St := tyof_teq l _ _ _ _ _ _ Gr Gr' (ex_intro _ _ D0)).
    (* bool *)
    - destruct (glu_bool_inv _ _ _ _ _ _ D1) as [HP1 HE1]; destruct (glu_bool_inv _ _ _ _ _ _ D2) as [HP2 HE2].
      refine (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 St _).
      intros Gamma T u c c' Hc; apply HR in Hc; destruct Hc as (Rc & Rc' & _ & _ & Hn).
      destruct (Hn dvar) as (x & Hx & Hx'); exact (gbase_gnf_agree _ _ _ _ _ _ _ _ _ _ _ _ _ St Rc Rc' Hx Hx').
    (* the circle *)
    - destruct (glu_s1_inv _ _ _ _ _ _ D1) as [HP1 HE1]; destruct (glu_s1_inv _ _ _ _ _ _ D2) as [HP2 HE2].
      refine (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 St _).
      intros Gamma T u c c' Hc; apply HR in Hc; destruct Hc as (Rc & Rc' & Hs).
      assert (Hp : s1per c c') by exact (s1per_ext _ _ (Hs dvar) _ _ (comp_eq_shift_dvar _ Rc) (comp_eq_shift_dvar _ Rc')).
      split; intros [Hb Hg]; split.
      + exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb).
      + exact (gs1_per _ _ Hp Rc Rc' _ _ Hg).
      + exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb).
      + exact (gs1_per _ _ (s1per_sym _ _ Hp) Rc' Rc _ _ Hg).
    (* the universe *)
    - destruct (glu_univ_inv _ _ _ _ _ _ _ D1) as [HP1 HE1]; destruct (glu_univ_inv _ _ _ _ _ _ _ D2) as [HP2 HE2].
      refine (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 St _).
      intros Gamma T u c c' Hc; pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D0 (cereg_mono _ Gr) (cereg_mono _ Gr'))) as D0'.
      pose proof (proj1 (proj2 (teq_sym_lvl _ _ _ _ _ _ _ _ D0 (cereg_mono _ Gr) (cereg_mono _ Gr'))) _ _ Hc) as Hc'.
      split.
      + exact (guniv_dir l Gagree _ _ _ _ _ _ _ _ _ _ _ Hj D0 HR Gr Gr' Hc).
      + exact (guniv_dir l Gagree _ _ _ _ _ _ _ _ _ _ _ Hj D0' HR Gr' Gr Hc').
    (* Π *)
    - destruct (glu_pi_inv _ _ _ _ _ _ _ _ D1) as (PA & EA & PB & EB & DA & DB & HP1 & HE1).
      destruct (glu_pi_inv _ _ _ _ _ _ _ _ D2) as (PA' & EA' & PB' & EB' & DA' & DB' & HP2 & HE2).
      assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
      assert (Rr' := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr')).
      assert (CL := parts_cl l A A' rho rho' delta delta' RA Gr Gr' HA).
      assert (CR := parts_cr l A A' rho rho' delta delta' RA Gr Gr' HA).
      assert (SA : forall xi s, gagree (RA xi s) (PA xi s) (EA xi s) (PA' xi s) (EA' xi s))
        by (intros xi s; exact (IHA xi s (HA xi s) (Rr xi s) (Rr' xi s) _ _ _ _ (DA xi s) (DA' xi s))).
      assert (DBl := fun xi s x (Rx : RA xi s x x) => DB xi s x (proj1 (CL _ _ _) Rx)).
      assert (DBr := fun xi s x (Rx : RA xi s x x) => DB' xi s x (proj1 (CR _ _ _) Rx)).
      assert (SB := parts_agree l A A' B B' rho rho' delta delta' PB PB' EB EB' RA RB Gr Gr' HA DBl DBr
        (fun xi s a a' Ra G1 G2 => IHB xi s a a' Ra (HB xi s a a' Ra) G1 G2)).
      assert (SG := fun Gamma T => gty_rel_agree l Gamma T A rho delta A' rho' delta' Gr Gr' (fun xi s => ex_intro _ _ (HA xi s))).
      refine (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 _ _).
      + exact (gpair_agree _ _ _ _ _ _ _ _ _ _ _ _ RA Gr CL CR SA (fun xi s x Rx => proj1 (SB xi s x x Rx)) SG _ _ _ St).
      + intros Gamma T u c c' Hc; apply HR in Hc; destruct Hc as (Rc & Rc' & Hc).
        refine (gpi_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ RA Gr CL CR SA (fun xi s x Rx => proj1 (SB xi s x x Rx)) SG _ _ _ _ _ _ _ St Rc Rc' _).
        intros xi x Rx Delta X t.
        assert (Rg := proj1 (cper_reg _ _ _ _ _ (proj1 (CL _ _ _) Rx))).
        refine (gagree_along l _ Gx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (DBl _ _ _ Rx) (DBr _ _ _ Rx)
          (cereg_ccons _ _ Rg (Rr _ _)) (cereg_ccons _ _ Rg (Rr' _ _)) (SB _ _ _ _ Rx) (Hc _ _ _ _ Rx) _ _ _ _ _ _).
        * exact (creg_app _ _ (creg_ren _ _ Rc) Rg).
        * exact (creg_app _ _ (creg_ren _ _ Rc') Rg).
        * exact (creg_app _ _ (creg_ren _ _ (creg_shift _ _ Rc)) Rg).
        * exact (creg_app _ _ (creg_ren _ _ (creg_shift _ _ Rc')) Rg).
        * exact (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rc))) (comp_eq_refl _)).
        * exact (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rc'))) (comp_eq_refl _)).
    (* Σ *)
    - destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D1) as (PA & EA & PB & EB & DA & DB & HP1 & HE1).
      destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D2) as (PA' & EA' & PB' & EB' & DA' & DB' & HP2 & HE2).
      assert (Rr := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr)).
      assert (Rr' := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr')).
      assert (CL := parts_cl l A A' rho rho' delta delta' RA Gr Gr' HA).
      assert (CR := parts_cr l A A' rho rho' delta delta' RA Gr Gr' HA).
      assert (SA : forall xi s, gagree (RA xi s) (PA xi s) (EA xi s) (PA' xi s) (EA' xi s))
        by (intros xi s; exact (IHA xi s (HA xi s) (Rr xi s) (Rr' xi s) _ _ _ _ (DA xi s) (DA' xi s))).
      assert (DBl := fun xi s x (Rx : RA xi s x x) => DB xi s x (proj1 (CL _ _ _) Rx)).
      assert (DBr := fun xi s x (Rx : RA xi s x x) => DB' xi s x (proj1 (CR _ _ _) Rx)).
      assert (SB := parts_agree l A A' B B' rho rho' delta delta' PB PB' EB EB' RA RB Gr Gr' HA DBl DBr
        (fun xi s a a' Ra G1 G2 => IHB xi s a a' Ra (HB xi s a a' Ra) G1 G2)).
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
      + intros Gamma T u c c' Hc; apply HR in Hc; destruct Hc as (Rc & Rc' & Rf0 & Rs0 & _ & _).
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
    (* paths *)
    - destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D1) as (PA & EA & DA & HP1 & HE1).
      destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D2) as (PA' & EA' & DA' & HP2 & HE2).
      assert (Gs := fun s => cereg_shift s _ Gr); assert (Gs' := fun s => cereg_shift s _ Gr').
      assert (SA : forall s r, gagree (RA s r) (PA s r) (EA s r) (PA' s r) (EA' s r))
        by (intros s r; exact (IHA s r (HA s r) (Gs s) (Gs' s) _ _ _ _ (DA s r) (DA' s r))).
      assert (Em := ceenv_sym _ _ (ceenv_shift_dvar _ Gr)); assert (Em' := ceenv_sym _ _ (ceenv_shift_dvar _ Gr')).
      assert (R0 : RA dvar d0 (ceval a0 rho delta) (ceval a0' rho' delta')) by
        exact (teq_rel_move l _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA0 (HA _ _) Gr Gr' (Gs _) (Gs' _) Em (seq_sym _ _ (seq_dvar_cons _ _)) H0).
      assert (R1 : RA dvar d1 (ceval a1 rho delta) (ceval a1' rho' delta')) by
        exact (teq_rel_move l _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA1 (HA _ _) Gr Gr' (Gs _) (Gs' _) Em (seq_sym _ _ (seq_dvar_cons _ _)) H1).
      assert (SP := fun s r => proj1 (SA s r)).
      assert (Sa0 := fun Gamma T t => proj2 (SA dvar d0) Gamma T t _ _ R0).
      assert (Sa1 := fun Gamma T t => proj2 (SA dvar d1) Gamma T t _ _ R1).
      refine (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 (gpath_ty_agree _ _ _ _ _ _ _ _ _ _ _ _ SP Sa0 Sa1 _ _ St) _).
      intros Gamma T u c c' Hc; apply HR in Hc; destruct Hc as (Rc & Rc' & Hc & _).
      refine (gpath_tm_agree _ _ _ _ _ _ _ _ _ _ _ _ SP Sa0 Sa1 _ _ _ _ _ _ _ St Rc Rc' _).
      intros r Delta X t.
      refine (gagree_along l _ Gx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (DA dvar r) (DA' dvar r) (Gs _) (Gs' _) (SA _ _) (Hc _ _) _ _ _ _ _ _).
      + exact (creg_papp _ _ Rc).
      + exact (creg_papp _ _ Rc').
      + exact (creg_papp _ _ (creg_shift _ _ Rc)).
      + exact (creg_papp _ _ (creg_shift _ _ Rc')).
      + exact (comp_eq_papp _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rc))).
      + exact (comp_eq_papp _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rc'))).
    (* a Glue type off its cofibration *)
    - destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D1) as [[Hon _] | [_ (PB & EB & PT & ET & PF & EF & DB & DT & DF & HP1 & HE1)]]; [congruence |].
      destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D2) as [[Hon _] | [_ (PB' & EB' & PT' & ET' & PF' & EF' & DB' & DT' & DF' & HP2 & HE2)]]; [congruence |].
      assert (Gs := fun s => cereg_shift s _ Gr); assert (Gs' := fun s => cereg_shift s _ Gr').
      assert (On := fun s (Hs : decide [] (csubst (dcomp s delta) a) = true) => eq_trans (eq_sym (Hdec s)) Hs).
      assert (SB : forall s, gagree (RB s) (PB s) (EB s) (PB' s) (EB' s))
        by (intros s; exact (IHB s (HB s) (Gs s) (Gs' s) _ _ _ _ (DB s) (DB' s))).
      assert (ST : forall s, decide [] (csubst (dcomp s delta) a) = true -> gty_same (PT s) (PT' s))
        by (intros s Hs; exact (proj1 (IHT s Hs (HT s Hs) (Gs s) (Gs' s) _ _ _ _ (DT s Hs) (DT' s (On s Hs))))).
      assert (SF : forall s, decide [] (csubst (dcomp s delta) a) = true -> forall Gamma X u,
        EF s Gamma X u (ceval f (cenv_shift s rho) (dcomp s delta)) <->
        EF' s Gamma X u (ceval f' (cenv_shift s rho') (dcomp s delta')))
        by (intros s Hs Gamma X u; exact (proj2 (IHE s Hs (HE s Hs) (Gs s) (Gs' s) _ _ _ _ (DF s Hs) (DF' s (On s Hs))) _ _ _ _ _ (Hf s Hs))).
      assert (SG : forall s, decide [] (csubst (dcomp s delta) a) = true -> forall Gamma X u,
        gfun_tie T f B (cenv_shift s rho) (dcomp s delta) Gamma X u <->
        gfun_tie T' f' B' (cenv_shift s rho') (dcomp s delta') Gamma X u)
        by (intros s Hs Gamma X u; exact (gequiv_fun_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs s) (Gs' s) (HE s Hs) (Hf s Hs))).
      assert (SN : forall s, decide [] (csubst (dcomp s delta) a) = true -> forall Gamma X u,
        gequiv_nf T f B (cenv_shift s rho) (dcomp s delta) Gamma X u <->
        gequiv_nf T' f' B' (cenv_shift s rho') (dcomp s delta') Gamma X u)
        by (intros s Hs Gamma X u; exact (gequiv_nf_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Gs s) (Gs' s) (HE s Hs) (Hf s Hs))).
      assert (SP := fun s => proj1 (SB s)).
      refine (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 _ _).
      + exact (gglue_ty_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hdec SP ST SF SG SN St).
      + intros Gamma X u c c' Hc; apply HR in Hc; destruct Hc as (Rc & Rc' & Hu & Hc).
        refine (gglue_tm_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hdec SP ST SF SG SN _ _ _ _ _ St Rc Rc' _).
        intros Delta Y t; refine (proj2 (SB dvar) _ _ _ _ _ _).
        exact (teq_rel_move l _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB0 (HB _) Gr Gr' (Gs _) (Gs' _)
          (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) (seq_sym _ _ (dcomp_id_l _)) (H1 _ _ Rc Rc' Hu Hc)).
    (* a Glue type on its cofibration, on the left *)
    - destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D1) as [[_ D3] | [Hoff _]]; [| congruence].
      exact (IHT HT Gr Gr' _ _ _ _ D3 D2).
    (* on the right *)
    - destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D2) as [[_ D3] | [Hoff _]]; [| congruence].
      exact (IHT HT Gr Gr' _ _ _ _ D1 D3).
    (* a code on the left *)
    - destruct (glu_el_inv _ _ _ _ _ _ _ D1) as [(A2 & d2 & Hc2 & D3) | (e & He & _)].
      + exact (IHD A2 d2 Hc2 (HD A2 d2 Hc2) (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr' _ _ _ _ D3 D2).
      + destruct Hc as ((A3 & d3 & Hc3) & _).
        exfalso; exact (ccne_ccode _ _ _ _ _ (proj1 (creg_eval t rho delta Gr)) He Hc3).
    (* on the right *)
    - destruct (glu_el_inv _ _ _ _ _ _ _ D2) as [(A2 & d2 & Hc2 & D3) | (e & He & _)].
      + exact (IHD A2 d2 Hc2 (HD A2 d2 Hc2) Gr (cereg_code _ _ (creg_eval _ _ _ Gr')) _ _ _ _ D1 D3).
      + destruct Hc as ((A3 & d3 & Hc3) & _).
        exfalso; exact (ccne_ccode _ _ _ _ _ (proj1 (creg_eval t' rho' delta' Gr')) He Hc3).
    (* a neutral code *)
    - destruct He as (e & e' & He & He' & _).
      destruct (glu_el_inv _ _ _ _ _ _ _ D1) as [(A2 & d2 & Hk & _) | (e2 & _ & HP1 & HE1)].
      { exfalso; exact (ccne_ccode _ _ _ _ _ (proj1 (creg_eval t rho delta Gr)) He Hk). }
      destruct (glu_el_inv _ _ _ _ _ _ _ D2) as [(A2 & d2 & Hk & _) | (e3 & _ & HP2 & HE2)].
      { exfalso; exact (ccne_ccode _ _ _ _ _ (proj1 (creg_eval t' rho' delta' Gr')) He' Hk). }
      refine (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 St _).
      intros Gamma T u c c' Hc; apply HR in Hc; destruct Hc as (Rc & Rc' & Hc).
      destruct (proj1 (Hc dvar) (ex_intro _ e He)) as (x & Hx & Hx').
      exact (gbase_gnf_agree _ _ _ _ _ _ _ _ _ _ _ _ _ St Rc Rc' Hx Hx').
  Qed.
End Family.

(** * At every level *)

Theorem glu_agree l A rho delta A' rho' delta' R P E P' E' :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  glu l A rho delta P E -> glu l A' rho' delta' P' E' -> gagree R P E P' E'.
Proof.
  revert A rho delta A' rho' delta' R P E P' E'.
  induction l as [l IH] using lt_wf_ind; intros A rho delta A' rho' delta' R P E P' E' D Gr Gr' D1 D2.
  refine (glu_agree_ l _ _ _ _ _ _ _ _ D D Gr Gr' _ _ _ _ D1 D2).
  intros j Hj A1 r1 d1 A2 r2 d2 R1 D3 G1 G2 Gamma T.
  rewrite (gels_lt l j Hj A1 r1 d1 Gamma T), (gels_lt l j Hj A2 r2 d2 Gamma T).
  pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D3 (cereg_mono _ G1) (cereg_mono _ G2))) as D3'.
  destruct (glu_of_teq j _ _ _ _ _ _ _ D3 G1 G2) as (P1 & E1 & F1).
  destruct (glu_of_teq j _ _ _ _ _ _ _ D3' G2 G1) as (P2 & E2 & F2).
  split; intros (P3 & E3 & F3 & H).
  - exists P2, E2; split; [exact F2 |].
    exact (proj1 (proj1 (IH j Hj _ _ _ _ _ _ _ _ _ _ _ D3 G1 G2 F3 F2) _ _) H).
  - exists P1, E1; split; [exact F1 |].
    exact (proj2 (proj1 (IH j Hj _ _ _ _ _ _ _ _ _ _ _ D3 G1 G2 F1 F3) _ _) H).
Qed.

(** A closure's glued type is the same at every closure it is equal to, in
    particular [bool] at two environments. *)
Example glu_agree_bool l rho delta rho' delta' P E P' E' : cereg rho -> cereg rho' ->
  glu l TBool rho delta P E -> glu l TBool rho' delta' P' E' -> gty_same P P'.
Proof.
  intros Gr Gr' D D'; exact (proj1 (glu_agree l _ _ _ _ _ _ _ _ _ _ _ (teq_bool_any l _ _ _ _) Gr Gr' D D')).
Qed.
