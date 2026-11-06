(** The laws of C4's gluing family (Gluing.v), proved together by
    induction on a derivation: a glued term's relation holds along
    pointwise equal computations, and two derivations at pointwise equal
    environments and equal stages define the same relations. They come
    together, since a Σ closure's clause reads the family at the first
    projection, so equal computations ask equal family members, and a
    path closure's reads its endpoints at the environment. Part (n4b) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbePerExt.v ([teq_ext]) and
    NbePerIrrel.v ([teq_irrel]), for the family's own clauses, after McTT,
    theories/Core/Soundness/LogicalRelation/Lemmas.v at commit 2643df3
    (MIT), whose [glu_univ_elem_per_univ_typ_iff] gives related closures
    the same relations. C3's
    Gluing.v has a reading's definedness ([rglued_le]) in place of
    equality of computations, which read at every fuel.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingMove, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeExtReadings, CartesianUniverses.NbePerIrrel,
    CartesianUniverses.NbePerLaws, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.ReadingLaws, CartesianUniverses.NfOf,
    CartesianUniverses.NbePer, CartesianUniverses.NbeCtx,
    CartesianInterval.Decision, CartesianInterval.Stages,
    CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision Stages Syntax.
From Loquat.CartesianUniverses Require Export GluingMove.
From Loquat.CartesianUniverses Require Import NbeRegular NbeExtReadings NbePerIrrel NbePerLaws
  NbeSubstWk ReadingLaws NfOf NbePer NbeCtx.
Import ListNotations.

(** * The laws *)

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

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
    (forall xi x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       cereg (ccons x (cenv_ren xi (cenv_shift dvar rho))) ->
       glu_law B (ccons x (cenv_ren xi (cenv_shift dvar rho))) (dcomp dvar delta)
         (PB xi dvar x) (EB xi dvar x)) ->
    (forall xi s, glu_ l G A (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') (PA' xi s) (EA' xi s)) ->
    (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') x x ->
       glu_ l G B (ccons x (cenv_ren xi (cenv_shift s rho'))) (dcomp s delta') (PB' xi s x) (EB' xi s x)) ->
    (forall xi s, gty_same (PA xi s) (PA' xi s) /\ gtm_same (EA xi s) (EA' xi s)) /\
    (forall xi x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
       gty_same (PB xi dvar x) (PB' xi dvar x) /\ gtm_same (EB xi dvar x) (EB' xi dvar x)).
  Proof.
    intros Gr Gr' Er Ed IHA IHB HA' HB'.
    assert (Sr : forall xi s, ceenv (cenv_ren xi (cenv_shift s rho)) (cenv_ren xi (cenv_shift s rho')))
      by (intros; exact (ceenv_ren _ _ _ (ceenv_shift _ _ _ Er))).
    assert (Sd : forall s, seq (dcomp s delta) (dcomp s delta'))
      by (intros; exact (dcomp_seq _ _ _ _ (seq_refl _) Ed)).
    split.
    - intros xi s; exact (IHA xi s (cereg_ren _ _ (cereg_shift _ _ Gr)) _ _ _ _
        (cereg_ren _ _ (cereg_shift _ _ Gr')) (Sr xi s) (Sd s) (HA' xi s)).
    - intros xi x Hx; pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
      exact (IHB xi x Hx (cereg_ccons _ _ Rx (cereg_ren _ _ (cereg_shift _ _ Gr))) _ _ _ _
        (cereg_ccons _ _ Rx (cereg_ren _ _ (cereg_shift _ _ Gr')))
        (ceenv_ccons _ _ _ _ (comp_eq_refl x) (Sr _ _)) (Sd _)
        (HB' xi dvar x (cper_part _ _ _ _ Gr Gr' Er Ed _ _ _ Hx))).
  Qed.

  Theorem glu_laws A rho delta P E : glu_ l G A rho delta P E -> cereg rho ->
    (forall Gamma T u c c', creg c' -> comp_eq c c' -> E Gamma T u c -> E Gamma T u c') /\
    glu_law A rho delta P E.
  Proof.
    induction 1 as
      [ rho delta P E HP HE | rho delta P E HP HE | j rho delta P E Hj HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A a0 a1 rho delta PA EA P E HA IHA HP HE
      | a T f B rho delta PB EB PT ET PF EF P E Hoff HB IHB HT IHT HF IHF HP HE
      | a T f B rho delta P E Hon HT IHT | t rho delta A1 delta1 P E Hc HD IHD
      | t rho delta e P E Hn HP HE ]; intros Gr; split.
    (* bool *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & Hn); split; [split; [exact Rc' | split; assumption] |].
      exact (gnf_ext _ _ _ _ _ Ec Hn).
    - intros rho' delta' P' E' Gr' Er Ed D'; inversion D'; subst; split.
      + refine (gty_same_by _ _ _ _ HP H _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE H0 _); intros Gamma T u c; split; intros [Hb Hn]; (split; [| exact Hn]).
        * exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
        * exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
    (* the circle *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & Hn); split; [split; [exact Rc' | split; assumption] |].
      intros m; exact (gs1_le _ _ _ (Hn m) _ (proj2 (Ec m dvar))).
    - intros rho' delta' P' E' Gr' Er Ed D'; inversion D'; subst; split.
      + refine (gty_same_by _ _ _ _ HP H _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE H0 _); intros Gamma T u c; split; intros [Hb Hn]; (split; [| exact Hn]).
        * exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
        * exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
    (* universes *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & H1 & H2 & H3).
      split; [split; [exact Rc' | split; assumption] | split; [| split]].
      + intros m t Er; apply (H1 m t); rewrite <- Er; apply readback_ext.
        * intros k s; apply req_refl.
        * apply seq_refl.
        * intros s; apply Ec.
      + intros A' delta1 Hc.
        destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ Ec) Hc) as (delta2 & Hd & S).
        exact (Gext j Hj _ _ _ _ _ _ _ (cereg_code _ _ Rc) (cereg_code _ _ Rc') (ceenv_code _ _ _ Ec)
                 (seq_sym _ _ S) (H2 _ _ Hd)).
      + intros e He; exact (H3 e (ccne_ext _ _ _ _ (comp_eq_sym _ _ Ec) He)).
    - intros rho' delta' P' E' Gr' Er Ed D'; inversion D'; subst; split.
      + refine (gty_same_by _ _ _ _ HP H1 _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE H2 _); intros Gamma T u c; split;
          [exact (guniv_move _ _ _ _ Er Ed _ _ _ _ _ _) |
           exact (guniv_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _)].
    (* Π *)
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
        (fun xi x Hx R => proj2 (IHB xi dvar x Hx R)) HA' HB') as [SA SB].
      assert (Bk := fun A xi x => cper_part _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) A xi x).
      split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; split.
        * exact (gpair_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ (fun xi => proj1 (SA xi dvar))
                   (fun xi s => proj2 (SA xi s)) (fun xi x H => proj1 (SB xi x H))).
        * exact (gpair_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _
                   (fun xi => gty_same_sym _ _ (proj1 (SA xi dvar)))
                   (fun xi s => gtm_same_sym _ _ (proj2 (SA xi s)))
                   (fun xi x H => gty_same_sym _ _ (proj1 (SB xi x (Bk _ _ _ H))))).
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split.
        * exact (gpi_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun xi => proj1 (SA xi dvar))
                   (fun xi s => proj2 (SA xi s)) (fun xi x H => proj1 (SB xi x H)) (fun xi x H => proj2 (SB xi x H))).
        * exact (gpi_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ _ _ _
                   (fun xi => gty_same_sym _ _ (proj1 (SA xi dvar)))
                   (fun xi s => gtm_same_sym _ _ (proj2 (SA xi s)))
                   (fun xi x H => gty_same_sym _ _ (proj1 (SB xi x (Bk _ _ _ H))))
                   (fun xi x H => gtm_same_sym _ _ (proj2 (SB xi x (Bk _ _ _ H))))).
    (* Σ *)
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
        (fun xi x Hx R => proj2 (IHB xi dvar x Hx R)) HA' HB') as [SA SB].
      assert (Bk := fun A xi x => cper_part _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) A xi x).
      split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; split.
        * exact (gpair_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ (fun xi => proj1 (SA xi dvar))
                   (fun xi s => proj2 (SA xi s)) (fun xi x H => proj1 (SB xi x H))).
        * exact (gpair_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _
                   (fun xi => gty_same_sym _ _ (proj1 (SA xi dvar)))
                   (fun xi s => gtm_same_sym _ _ (proj2 (SA xi s)))
                   (fun xi x H => gty_same_sym _ _ (proj1 (SB xi x (Bk _ _ _ H))))).
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split.
        * exact (gsigma_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun xi => proj1 (SA xi dvar))
                   (fun xi s => proj2 (SA xi s)) (fun xi x H => proj1 (SB xi x H)) (fun xi x H => proj2 (SB xi x H))).
        * exact (gsigma_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ _ _ _
                   (fun xi => gty_same_sym _ _ (proj1 (SA xi dvar)))
                   (fun xi s => gtm_same_sym _ _ (proj2 (SA xi s)))
                   (fun xi x H => gty_same_sym _ _ (proj1 (SB xi x (Bk _ _ _ H))))
                   (fun xi x H => gtm_same_sym _ _ (proj2 (SB xi x (Bk _ _ _ H))))).
    (* paths *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & T1 & t0 & t1 & E1 & Hp & H).
      split; [split; [exact Rc' | split; assumption] |].
      exists T1, t0, t1; split; [exact E1 | split; [exact Hp |]].
      intros r; exact (proj1 (IHA _ _ (cereg_shift _ _ Gr)) _ _ _ _ _ (creg_papp _ _ Rc')
                         (comp_eq_papp _ _ _ Ec) (H r)).
    - intros rho' delta' P' E' Gr' Er Ed D'.
      destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D') as (PA' & EA' & HA' & HP' & HE').
      assert (Gs := fun s => cereg_shift s _ Gr).
      assert (SA : forall s r, gty_same (PA s r) (PA' s r) /\ gtm_same (EA s r) (EA' s r)).
      { intros s r; exact (proj2 (IHA s r (Gs s)) _ _ _ _ (cereg_shift _ _ Gr') (ceenv_shift _ _ _ Er)
          (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Ed)) (HA' s r)). }
      assert (Ev : forall t, comp_eq (ceval t rho delta) (ceval t rho' delta'))
        by (intros t; exact (comp_eq_eval _ _ _ _ _ Er Ed)).
      assert (S0 : forall e t Gamma T w, EA dvar e Gamma T w (ceval t rho delta) ->
        EA' dvar e Gamma T w (ceval t rho' delta')).
      { intros e t Gamma T w H; apply (proj2 (SA dvar e)).
        exact (proj1 (IHA _ _ (Gs dvar)) _ _ _ _ _ (creg_eval _ _ _ Gr') (Ev t) H). }
      assert (S1 : forall e t Gamma T w, EA' dvar e Gamma T w (ceval t rho' delta') ->
        EA dvar e Gamma T w (ceval t rho delta)).
      { intros e t Gamma T w H; apply (proj2 (SA dvar e)) in H.
        exact (proj1 (IHA _ _ (Gs dvar)) _ _ _ _ _ (creg_eval _ _ _ Gr) (comp_eq_sym _ _ (Ev t)) H). }
      assert (Mv : forall Gamma T1 t0 t1, gpath_parts a0 a1 rho delta PA EA Gamma T1 t0 t1 <->
        gpath_parts a0 a1 rho' delta' PA' EA' Gamma T1 t0 t1).
      { intros Gamma T1 t0 t1; split; apply gpath_parts_move;
          first [ intros r; exact (proj1 (SA dvar r))
                | intros r; exact (gty_same_sym _ _ (proj1 (SA dvar r)))
                | apply S0 | apply S1 ]. }
      split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; split;
          intros (Ht & T1 & t0 & t1 & E1 & Hp); (split; [apply (tyof_iff _ _ _ _ _ _ _ Er Ed); exact Ht |]);
          exists T1, t0, t1; (split; [exact E1 | apply (Mv _ _ _ _); exact Hp]).
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split;
          intros (Hb & T1 & t0 & t1 & E1 & Hp & H); (split; [| exists T1, t0, t1; split; [exact E1 | split; [apply (Mv _ _ _ _); exact Hp | intros r; apply (proj2 (SA dvar r)), H]]]).
        * exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
        * exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
    (* a Glue type off its cofibration *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & a' & T' & f' & B' & E1 & Hp & H).
      split; [split; [exact Rc' | split; assumption] |].
      exists a', T', f', B'; split; [exact E1 | split; [exact Hp |]].
      refine (proj1 (IHB Gr) _ _ _ _ _ (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) Rc') _ H).
      exact (comp_eq_unglue _ _ _ _ _ _ _ _ _ (seq_refl _) (comp_eq_refl _) Ec).
    - intros rho' delta' P' E' Gr' Er Ed D'.
      destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D') as [[Hon' _] | [_ (PB' & EB' & PT' & ET' & PF' & EF' & HB' & HT' & HF' & HP' & HE')]].
      { rewrite <- (csubst_ext _ _ a Ed) in Hon'; congruence. }
      destruct (proj2 (IHB Gr) _ _ _ _ Gr' Er Ed HB') as [SB SE].
      assert (Sd : forall s, seq (dcomp s delta) (dcomp s delta'))
        by (intros; exact (dcomp_seq _ _ _ _ (seq_refl _) Ed)).
      assert (Gu : forall s, decide [] (csubst (dcomp s delta) a) = decide [] (csubst (dcomp s delta') a))
        by (intros s; rewrite (csubst_ext _ _ a (Sd s)); reflexivity).
      assert (Gs := fun s => cereg_shift s _ Gr); assert (Gs' := fun s => cereg_shift s _ Gr').
      assert (Sv := fun s => ceenv_shift s _ _ Er).
      assert (ST : forall s (Hs : decide [] (csubst (dcomp s delta) a) = true), gty_same (PT s) (PT' s)).
      { intros s Hs; exact (proj1 (proj2 (IHT s Hs (Gs s)) _ _ _ _ (Gs' s) (Sv s) (Sd s)
          (HT' s ltac:(rewrite <- Gu; exact Hs)))). }
      assert (SF : forall s (Hs : decide [] (csubst (dcomp s delta) a) = true), gtm_same (EF s) (EF' s)).
      { intros s Hs; exact (proj2 (proj2 (IHF s Hs (Gs s)) _ _ _ _ (Gs' s) (Sv s) (Sd s)
          (HF' s ltac:(rewrite <- Gu; exact Hs)))). }
      assert (Ev : forall s, comp_eq (ceval f (cenv_shift s rho) (dcomp s delta))
                                     (ceval f (cenv_shift s rho') (dcomp s delta')))
        by (intros s; exact (comp_eq_eval _ _ _ _ _ (Sv s) (Sd s))).
      assert (Mv1 : forall Gamma T' f' B', gglue_parts a f rho delta PB PT EF Gamma T' f' B' ->
        gglue_parts a f rho' delta' PB' PT' EF' Gamma T' f' B').
      { intros Gamma T' f' B'; apply (gglue_parts_move _ _ _ _ Ed _ _ _ _ _ _ _ _ _ _ _ _ SB ST).
        intros s Hs Gamma1 T1 w H; apply (SF s Hs).
        exact (proj1 (IHF s Hs (Gs s)) _ _ _ _ _ (creg_eval _ _ _ (Gs' s)) (Ev s) H). }
      assert (Mv2 : forall Gamma T' f' B', gglue_parts a f rho' delta' PB' PT' EF' Gamma T' f' B' ->
        gglue_parts a f rho delta PB PT EF Gamma T' f' B').
      { intros Gamma T' f' B'; apply (gglue_parts_move _ _ _ _ (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ SB)).
        - intros s Hs; rewrite <- Gu in Hs; exact (gty_same_sym _ _ (ST s Hs)).
        - intros s Hs Gamma1 T1 w H; rewrite <- Gu in Hs; apply (SF s Hs) in H.
          exact (proj1 (IHF s Hs (Gs s)) _ _ _ _ _ (creg_eval _ _ _ (Gs s)) (comp_eq_sym _ _ (Ev s)) H). }
      split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma X; split;
          intros (Ht & a' & T' & f' & B' & E1 & Hp); (split; [apply (tyof_iff _ _ _ _ _ _ _ Er Ed); exact Ht |]);
          exists a', T', f', B'; split; first [exact E1 | apply Mv1; exact Hp | apply Mv2; exact Hp].
      + assert (Eu : forall c, comp_eq (cunglue a rho delta (ceval f rho delta) c)
                                       (cunglue a rho' delta' (ceval f rho' delta') c))
          by (intros c; exact (comp_eq_unglue _ _ _ _ _ _ _ _ _ Ed (comp_eq_eval _ _ _ _ _ Er Ed) (comp_eq_refl _))).
        refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma X u c; split;
          intros (Hb & a' & T' & f' & B' & E1 & Hp & H).
        * split; [exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb) |].
          exists a', T', f', B'; split; [exact E1 | split; [apply Mv1; exact Hp |]].
          apply SE; refine (proj1 (IHB Gr) _ _ _ _ _ _ (Eu c) H).
          exact (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr') (proj1 Hb)).
        * split; [exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb) |].
          exists a', T', f', B'; split; [exact E1 | split; [apply Mv2; exact Hp |]].
          apply SE in H; refine (proj1 (IHB Gr) _ _ _ _ _ _ (comp_eq_sym _ _ (Eu c)) H).
          exact (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) (proj1 Hb)).
    (* a Glue type on its cofibration *)
    - exact (proj1 (IHT Gr)).
    - intros rho' delta' P' E' Gr' Er Ed D'.
      destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D') as [[_ D2] | [Hoff' _]].
      + exact (proj2 (IHT Gr) _ _ _ _ Gr' Er Ed D2).
      + rewrite <- (csubst_ext _ _ a Ed) in Hoff'; congruence.
    (* a code *)
    - exact (proj1 (IHD (cereg_code _ _ (creg_eval _ _ _ Gr)))).
    - intros rho' delta' P' E' Gr' Er Ed D'.
      assert (Ee : comp_eq (ceval t rho delta) (ceval t rho' delta')) by exact (comp_eq_eval _ _ _ _ _ Er Ed).
      assert (Me := proj1 (creg_eval t rho' delta' Gr')).
      destruct (ccode_ext _ _ _ _ _ Ee Hc) as (delta3 & Hc3 & S).
      destruct (glu_el_inv _ _ _ _ _ _ _ D') as [(A2 & delta2 & Hc2 & D2) | (e & Hn & _)].
      + destruct (ccode_unique _ _ _ _ _ _ Me Hc3 Hc2) as [<- S2].
        exact (proj2 (IHD (cereg_code _ _ (creg_eval _ _ _ Gr))) _ _ _ _ (cereg_code _ _ (creg_eval _ _ _ Gr'))
          (ceenv_code _ _ _ Ee) (seq_trans _ _ _ S S2) D2).
      + exfalso; exact (ccne_ccode _ _ _ _ _ Me Hn Hc3).
    (* a neutral code *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & Hg); split; [split; [exact Rc' | split; assumption] |].
      exact (gnf_ext _ _ _ _ _ Ec Hg).
    - intros rho' delta' P' E' Gr' Er Ed D'.
      assert (Ee : comp_eq (ceval t rho delta) (ceval t rho' delta')) by exact (comp_eq_eval _ _ _ _ _ Er Ed).
      destruct (glu_el_inv _ _ _ _ _ _ _ D') as [(A2 & delta2 & Hc2 & _) | (e2 & _ & HP' & HE')].
      + exfalso; exact (ccne_ccode _ _ _ _ _ (proj1 (creg_eval t rho' delta' Gr'))
          (ccne_ext _ _ _ _ Ee Hn) Hc2).
      + split.
        * refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; apply tyof_iff; assumption.
        * refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split; intros [Hb Hg]; (split; [| exact Hg]).
          -- exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
          -- exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
  Qed.

  (** A term's relation along an equality of computations, at any [G]. *)
  Lemma glu_tm_eq A rho delta P E Gamma T u c c' : glu_ l G A rho delta P E -> cereg rho ->
    creg c' -> comp_eq c c' -> E Gamma T u c -> E Gamma T u c'.
  Proof. intros D Gr; exact (proj1 (glu_laws _ _ _ _ _ D Gr) _ _ _ _ _). Qed.
End Family.
