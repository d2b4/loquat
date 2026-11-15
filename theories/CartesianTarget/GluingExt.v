(** The laws of C5's gluing family (Gluing.v), proved together by induction on a
    derivation: a glued term's relation holds along pointwise equal
    computations, and two derivations at pointwise equal environments and
    equal stages define the same relations. They come together, since a Σ
    closure's clause reads the family at the first projection, so equal
    computations ask equal family members, and a path closure's reads its
    endpoints at the environment. The cases at Π and Σ are in
    GluingPairExt.v, those at paths and Glue types in GluingPathGlueExt.v.
    Part (n5d2) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingExt.v (CartesianUniverses),
    with the cases of C5's new clauses: the natural numbers, the empty type
    and unit as [bool]'s, and sums and identity types by GluingSumIdExt.v.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingSumIdExt.
From Loquat.CartesianTarget Require Import NbeRegularRead.

(** * The laws *)

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

  Theorem glu_laws A rho delta P E : glu_ l G A rho delta P E -> cereg rho ->
    (forall Gamma T u c c', creg c' -> comp_eq c c' -> E Gamma T u c -> E Gamma T u c') /\
    glu_law l G A rho delta P E.
  Proof.
    induction 1 as
      [ rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | j rho delta P E Hj HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A a0 a1 rho delta PA EA P E HA IHA HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A a0 a1 rho delta PA EA PP EP P E HA IHA HPP IHP HP HE
      | a T f B rho delta PB EB PT ET PF EF P E Hoff HB IHB HT IHT HF IHF HP HE
      | a T f B rho delta P E Hon HT IHT | t rho delta A1 delta1 P E Hc HD IHD
      | t rho delta e P E Hn HP HE ]; intros Gr;
      [split | split | split | split | split | split | | | | | | | split | split | split].
    (* bool *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & Hn); split; [split; [exact Rc' | split; assumption] |].
      exact (gnf_ext _ _ _ _ _ Ec Hn).
    - intros rho' delta' P' E' Gr' Er Ed D'; destruct (glu_bool_inv _ _ _ _ _ _ D') as [HP' HE']; split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split; intros [Hb Hn]; (split; [| exact Hn]).
        * exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
        * exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
    (* the circle *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & Hn); split; [split; [exact Rc' | split; assumption] |].
      exact (gs1_ext _ _ _ Hn _ Ec).
    - intros rho' delta' P' E' Gr' Er Ed D'; destruct (glu_s1_inv _ _ _ _ _ _ D') as [HP' HE']; split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split; intros [Hb Hn]; (split; [| exact Hn]).
        * exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
        * exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
    (* the natural numbers *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & Hn); split; [split; [exact Rc' | split; assumption] |].
      exact (gnf_ext _ _ _ _ _ Ec Hn).
    - intros rho' delta' P' E' Gr' Er Ed D'; destruct (glu_nat_inv _ _ _ _ _ _ D') as [HP' HE']; split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split; intros [Hb Hn]; (split; [| exact Hn]).
        * exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
        * exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
    (* the empty type *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & Hn); split; [split; [exact Rc' | split; assumption] |].
      exact (gnf_ext _ _ _ _ _ Ec Hn).
    - intros rho' delta' P' E' Gr' Er Ed D'; destruct (glu_empty_inv _ _ _ _ _ _ D') as [HP' HE']; split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split; intros [Hb Hn]; (split; [| exact Hn]).
        * exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
        * exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
    (* unit *)
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & Hn); split; [split; [exact Rc' | split; assumption] |].
      exact (gnf_ext _ _ _ _ _ Ec Hn).
    - intros rho' delta' P' E' Gr' Er Ed D'; destruct (glu_unit_inv _ _ _ _ _ _ D') as [HP' HE']; split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split; intros [Hb Hn]; (split; [| exact Hn]).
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
    - intros rho' delta' P' E' Gr' Er Ed D'; destruct (glu_univ_inv _ _ _ _ _ _ _ D') as [HP' HE']; split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split;
          [exact (guniv_move _ _ _ _ Er Ed _ _ _ _ _ _) |
           exact (guniv_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _)].
    (* Π, Σ, paths, sums, identity types and a Glue type off its cofibration *)
    - exact (glu_pi_laws l G _ _ _ _ _ _ _ _ _ _ Gr IHA IHB HP HE).
    - exact (glu_sigma_laws l G _ _ _ _ _ _ _ _ _ _ Gr IHA IHB HP HE).
    - exact (glu_path_laws l G _ _ _ _ _ _ _ _ _ Gr IHA HP HE).
    - exact (glu_sum_laws l G _ _ _ _ _ _ _ _ _ _ Gr IHA IHB HP HE).
    - exact (glu_id_laws l G _ _ _ _ _ _ _ _ _ _ _ Gr IHA IHP HP HE).
    - exact (glu_glue_laws l G _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Hoff IHB IHT IHF HP HE).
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
