(** The laws of C4's gluing family (GluingExt.v) at a Π and at a Σ
    closure: the family's cases there, given the laws at their parts. Part
    (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbePerExt.v ([teq_ext]) and
    NbePerIrrel.v ([teq_irrel]), for the family's own clauses, after McTT,
    theories/Core/Soundness/LogicalRelation/Lemmas.v at commit 2643df3
    (MIT), whose [glu_univ_elem_per_univ_typ_iff] gives related closures
    the same relations.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingMove, CartesianUniverses.NbeSubstWk.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export GluingMove.
From Loquat.CartesianUniverses Require Import NbeSubstWk.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).

  (** A derivation's relations are those of any other, at a closure
      pointwise equal to its own. *)
  Definition glu_law A rho delta (P : gtype) (E : gterm) : Prop :=
    forall rho' delta' P' E', cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    glu_ l G A rho' delta' P' E' -> gty_same P P' /\ gtm_same E E'.

  (** The relations at the parts of a Π or a Σ closure are the same. *)
  Lemma gpair_parts A B rho rho' delta delta' PA EA PB EB PA' EA' PB' EB' :
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    (forall xi s, cereg (cenv_ren xi (cenv_shift s rho)) ->
       glu_law A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       cereg (ccons x (cenv_ren xi (cenv_shift s rho))) ->
       glu_law B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta)
         (PB xi s x) (EB xi s x)) ->
    (forall xi s, glu_ l G A (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') (PA' xi s) (EA' xi s)) ->
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') x x ->
       glu_ l G B (ccons x (cenv_ren xi (cenv_shift s rho'))) (dcomp s delta') (PB' xi s x) (EB' xi s x)) ->
    (forall xi s, gty_same (PA xi s) (PA' xi s) /\ gtm_same (EA xi s) (EA' xi s)) /\
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       gty_same (PB xi s x) (PB' xi s x) /\ gtm_same (EB xi s x) (EB' xi s x)).
  Proof.
    intros Gr Gr' Er Ed IHA IHB HA' HB'.
    assert (Sr : forall xi s, ceenv (cenv_ren xi (cenv_shift s rho)) (cenv_ren xi (cenv_shift s rho')))
      by (intros; exact (ceenv_ren _ _ _ (ceenv_shift _ _ _ Er))).
    assert (Sd : forall s, seq (dcomp s delta) (dcomp s delta'))
      by (intros; exact (dcomp_seq _ _ _ _ (seq_refl _) Ed)).
    split.
    - intros xi s; exact (IHA xi s (cereg_ren _ _ (cereg_shift _ _ Gr)) _ _ _ _
        (cereg_ren _ _ (cereg_shift _ _ Gr')) (Sr xi s) (Sd s) (HA' xi s)).
    - intros xi s x Hx; pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
      exact (IHB xi s x Hx (cereg_ccons _ _ Rx (cereg_ren _ _ (cereg_shift _ _ Gr))) _ _ _ _
        (cereg_ccons _ _ Rx (cereg_ren _ _ (cereg_shift _ _ Gr')))
        (ceenv_ccons _ _ _ _ (comp_eq_refl x) (Sr _ _)) (Sd _)
        (HB' xi s x (cper_part _ _ _ _ Gr Gr' Er Ed _ _ _ _ Hx))).
  Qed.

  (** Both laws of a derivation: its term relation holds along equal
      computations, and its relations are those of any other. *)
  Definition glu_laws_at A rho delta (P : gtype) (E : gterm) : Prop :=
    (forall Gamma T u c c', creg c' -> comp_eq c c' -> E Gamma T u c -> E Gamma T u c') /\
    glu_law A rho delta P E.

  Lemma glu_pi_laws A B rho delta PA EA PB EB P E : cereg rho ->
    (forall xi s, cereg (cenv_ren xi (cenv_shift s rho)) ->
       glu_laws_at A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       cereg (ccons x (cenv_ren xi (cenv_shift s rho))) ->
       glu_laws_at B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
    gty_same P (gpair_ty TPi A rho delta PA EA PB (TPi A B)) ->
    gtm_same E (gpi_tm A B rho delta PA EA PB EB) ->
    glu_laws_at (TPi A B) rho delta P E.
  Proof.
    intros Gr IHA IHB HP HE; split.
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & T1 & T2 & E1 & Hf & H).
      split; [split; [exact Rc' | split; assumption] |].
      exists T1, T2; split; [exact E1 | split; [exact Hf |]].
      intros xi Delta Hxi HD b x Hx Hb.
      refine (proj1 (IHB xi dvar x Hx (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) (cereg_ren _ _ (cereg_shift _ _ Gr))))
                _ _ _ _ _ _ _ (H xi Delta Hxi HD b x Hx Hb)).
      + exact (creg_app _ _ (creg_ren _ _ Rc') (proj1 (cper_reg _ _ _ _ _ Hx))).
      + exact (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ Ec) (comp_eq_refl _)).
    - intros rho' delta' P' E' Gr' Er Ed D'.
      destruct (glu_pi_inv _ _ _ _ _ _ _ _ D') as (PA' & EA' & PB' & EB' & HA' & HB' & HP' & HE').
      destruct (gpair_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr' Er Ed (fun xi s R => proj2 (IHA xi s R))
        (fun xi s x Hx R => proj2 (IHB xi s x Hx R)) HA' HB') as [SA SB].
      assert (Bk := fun A xi s x => cper_part _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) A xi s x).
      split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; split.
        * exact (gpair_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ (fun xi s => proj1 (SA xi s))
                   (fun xi s => proj2 (SA xi s)) (fun xi s x H => proj1 (SB xi s x H))).
        * exact (gpair_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _
                   (fun xi s => gty_same_sym _ _ (proj1 (SA xi s)))
                   (fun xi s => gtm_same_sym _ _ (proj2 (SA xi s)))
                   (fun xi s x H => gty_same_sym _ _ (proj1 (SB xi s x (Bk _ _ _ _ H))))).
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split.
        * exact (gpi_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun xi s => proj1 (SA xi s))
                   (fun xi s => proj2 (SA xi s)) (fun xi s x H => proj1 (SB xi s x H)) (fun xi x H => proj2 (SB xi dvar x H))).
        * exact (gpi_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ _ _ _
                   (fun xi s => gty_same_sym _ _ (proj1 (SA xi s)))
                   (fun xi s => gtm_same_sym _ _ (proj2 (SA xi s)))
                   (fun xi s x H => gty_same_sym _ _ (proj1 (SB xi s x (Bk _ _ _ _ H))))
                   (fun xi x H => gtm_same_sym _ _ (proj2 (SB xi dvar x (Bk _ _ _ _ H))))).
  Qed.

  Lemma glu_sigma_laws A B rho delta PA EA PB EB P E : cereg rho ->
    (forall xi s, cereg (cenv_ren xi (cenv_shift s rho)) ->
       glu_laws_at A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       cereg (ccons x (cenv_ren xi (cenv_shift s rho))) ->
       glu_laws_at B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
       glu_ l G B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
    gty_same P (gpair_ty TSigma A rho delta PA EA PB (TSigma A B)) ->
    gtm_same E (gsigma_tm A B rho delta PA EA PB EB) ->
    glu_laws_at (TSigma A B) rho delta P E.
  Proof.
    intros Gr IHA IHB HB HP HE; split.
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & T1 & T2 & E1 & Hf & Hx & H1 & H2).
      assert (Gi := cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)).
      assert (Hy : forall xi, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta)
                     (cren xi (cfst c')) (cren xi (cfst c'))).
      { intros xi; assert (Fc := comp_eq_ren xi _ _ (comp_eq_fst _ _ Ec)).
        exact (cper_ext _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) Fc Fc
          (creg_ren _ _ (creg_fst _ Rc')) (creg_ren _ _ (creg_fst _ Rc')) (Hx xi)). }
      pose proof (gsigma_guard _ _ _ _ Gr Rc Hx) as Hx0.
      pose proof (gsigma_guard _ _ _ _ Gr Rc' Hy) as Hx'.
      split; [split; [exact Rc' | split; assumption] |].
      exists T1, T2; split; [exact E1 | split; [exact Hf | split; [exact Hy | split]]].
      + exact (proj1 (IHA _ _ Gi) _ _ _ _ _ (creg_fst _ Rc') (comp_eq_fst _ _ Ec) H1).
      + pose proof (proj1 (cper_reg _ _ _ _ _ Hx0)) as Rx; pose proof (proj1 (cper_reg _ _ _ _ _ Hx')) as Rx'.
        apply (proj1 (proj2 (proj2 (IHB _ _ _ Hx0 (cereg_ccons _ _ Rx Gi)) _ _ _ _ (cereg_ccons _ _ Rx' Gi)
          (ceenv_ccons _ _ _ _ (comp_eq_fst _ _ Ec) (ceenv_refl _)) (seq_refl _) (HB _ _ _ Hx')) _ _ _ _)).
        exact (proj1 (IHB _ _ _ Hx0 (cereg_ccons _ _ Rx Gi)) _ _ _ _ _ (creg_snd _ Rc') (comp_eq_snd _ _ Ec) H2).
    - intros rho' delta' P' E' Gr' Er Ed D'.
      destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D') as (PA' & EA' & PB' & EB' & HA' & HB' & HP' & HE').
      destruct (gpair_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr' Er Ed (fun xi s R => proj2 (IHA xi s R))
        (fun xi s x Hx R => proj2 (IHB xi s x Hx R)) HA' HB') as [SA SB].
      assert (Bk := fun A xi s x => cper_part _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) A xi s x).
      split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; split.
        * exact (gpair_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ (fun xi s => proj1 (SA xi s))
                   (fun xi s => proj2 (SA xi s)) (fun xi s x H => proj1 (SB xi s x H))).
        * exact (gpair_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _
                   (fun xi s => gty_same_sym _ _ (proj1 (SA xi s)))
                   (fun xi s => gtm_same_sym _ _ (proj2 (SA xi s)))
                   (fun xi s x H => gty_same_sym _ _ (proj1 (SB xi s x (Bk _ _ _ _ H))))).
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split.
        * exact (gsigma_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun xi s => proj1 (SA xi s))
                   (fun xi s => proj2 (SA xi s)) (fun xi s x H => proj1 (SB xi s x H)) (fun xi x H => proj2 (SB xi dvar x H))).
        * exact (gsigma_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ _ _ _
                   (fun xi s => gty_same_sym _ _ (proj1 (SA xi s)))
                   (fun xi s => gtm_same_sym _ _ (proj2 (SA xi s)))
                   (fun xi s x H => gty_same_sym _ _ (proj1 (SB xi s x (Bk _ _ _ _ H))))
                   (fun xi x H => gtm_same_sym _ _ (proj2 (SB xi dvar x (Bk _ _ _ _ H))))).
  Qed.
End Family.
