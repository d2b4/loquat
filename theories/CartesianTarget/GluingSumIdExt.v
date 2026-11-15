(** The laws of C5's gluing family (Gluing.v) at sums and identity types,
    the cases of [glu_laws] (GluingExt.v) at C5's new clauses with parts:
    a glued term's relation holds along pointwise equal computations, and
    two derivations at pointwise equal environments and equal stages
    define the same relations. A sum's term is an injection, whose payload
    moves at its part at every stage, or a neutral; an identity type's is
    a pair, whose path moves at the path type at every stage, or a neutral, and its endpoints move at
    the type along the equal values of their terms. Part (n5d2) of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following the cases at Π and Σ of C4's
    GluingPairExt.v (CartesianUniverses), for the clauses of
    GluingClauses.v at sums and identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingPathGlueExt.
Import ListNotations.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).

  (** * Sums *)

  Lemma glu_sum_laws A B rho delta PA EA PB EB P E : cereg rho ->
    (forall xi s, cereg (cenv_ren xi (cenv_shift s rho)) ->
       glu_laws_at l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
    (forall xi s, cereg (cenv_ren xi (cenv_shift s rho)) ->
       glu_laws_at l G B (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PB xi s) (EB xi s)) ->
    gty_same P (gsum_ty A B rho delta PA PB) ->
    gtm_same E (gsum_tm A B rho delta PA EA PB EB) ->
    glu_laws_at l G (TSum A B) rho delta P E.
  Proof.
    intros Gr IHA IHB HP HE.
    assert (Gs := fun tau => cereg_ren (fun n => n) _ (cereg_shift (dcomp tau dvar) _ Gr)).
    split.
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & T1 & T2 & E1 & Hp & H).
      split; [split; [exact Rc' | split; assumption] |].
      exists T1, T2; split; [exact E1 | split; [exact Hp |]].
      destruct H as [(Hl & v & Ev & Hv) | [(Hl & v & Ev & Hv) | (e & Hn & Hf)]].
      + left; split; [exact (cinl_ext _ _ Ec Hl) |]; exists v; split; [exact Ev |].
        intros tau; exact (proj1 (IHA _ _ (Gs tau)) _ _ _ _ _ (creg_shift _ _ (creg_out _ Rc'))
                             (comp_eq_shift _ _ _ (comp_eq_out _ _ Ec)) (Hv tau)).
      + right; left; split; [exact (cinr_ext _ _ Ec Hl) |]; exists v; split; [exact Ev |].
        intros tau; exact (proj1 (IHB _ _ (Gs tau)) _ _ _ _ _ (creg_shift _ _ (creg_out _ Rc'))
                             (comp_eq_shift _ _ _ (comp_eq_out _ _ Ec)) (Hv tau)).
      + right; right; exists e; split; [exact (cneut_sum_ext _ _ _ Ec Hn) | exact Hf].
    - intros rho' delta' P' E' Gr' Er Ed D'.
      destruct (glu_sum_inv _ _ _ _ _ _ _ _ D') as (PA' & EA' & PB' & EB' & HA' & HB' & HP' & HE').
      assert (Sr : forall xi s, ceenv (cenv_ren xi (cenv_shift s rho)) (cenv_ren xi (cenv_shift s rho')))
        by (intros; exact (ceenv_ren _ _ _ (ceenv_shift _ _ _ Er))).
      assert (Sd : forall s, seq (dcomp s delta) (dcomp s delta'))
        by (intros; exact (dcomp_seq _ _ _ _ (seq_refl _) Ed)).
      assert (Gr2 := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr')).
      assert (SA : forall xi s, gty_same (PA xi s) (PA' xi s) /\ gtm_same (EA xi s) (EA' xi s))
        by (intros xi s; exact (proj2 (IHA xi s (cereg_ren _ _ (cereg_shift _ _ Gr))) _ _ _ _
                                   (Gr2 xi s) (Sr xi s) (Sd s) (HA' xi s))).
      assert (SB : forall xi s, gty_same (PB xi s) (PB' xi s) /\ gtm_same (EB xi s) (EB' xi s))
        by (intros xi s; exact (proj2 (IHB xi s (cereg_ren _ _ (cereg_shift _ _ Gr))) _ _ _ _
                                   (Gr2 xi s) (Sr xi s) (Sd s) (HB' xi s))).
      assert (Sp : forall Gamma T1 T2,
        gsum_parts A B rho delta PA PB Gamma T1 T2 <-> gsum_parts A B rho' delta' PA' PB' Gamma T1 T2).
      { intros Gamma T1 T2; split; intros (G1 & G2 & H).
        - split; [exact (gty_rel_eenv _ _ _ _ _ _ _ Gr Gr' Er Ed G1) |].
          split; [exact (gty_rel_eenv _ _ _ _ _ _ _ Gr Gr' Er Ed G2) |].
          intros sigma xi Delta Hxi HD; destruct (H sigma xi Delta Hxi HD) as [H1 H2].
          exact (Logic.conj (proj1 (proj1 (SA _ _) _ _) H1) (proj1 (proj1 (SB _ _) _ _) H2)).
        - split; [exact (gty_rel_eenv _ _ _ _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) G1) |].
          split; [exact (gty_rel_eenv _ _ _ _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) G2) |].
          intros sigma xi Delta Hxi HD; destruct (H sigma xi Delta Hxi HD) as [H1 H2].
          exact (Logic.conj (proj2 (proj1 (SA _ _) _ _) H1) (proj2 (proj1 (SB _ _) _ _) H2)). }
      split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; split; intros (Ht & T1 & T2 & E1 & Hp).
        * split; [exact (proj1 (tyof_iff _ _ _ _ _ _ _ Er Ed) Ht) |].
          exists T1, T2; exact (Logic.conj E1 (proj1 (Sp _ _ _) Hp)).
        * split; [exact (proj2 (tyof_iff _ _ _ _ _ _ _ Er Ed) Ht) |].
          exists T1, T2; exact (Logic.conj E1 (proj2 (Sp _ _ _) Hp)).
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split; intros (Hb & T1 & T2 & E1 & Hp & H).
        * split; [exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb) |].
          exists T1, T2; split; [exact E1 | split; [exact (proj1 (Sp _ _ _) Hp) |]].
          destruct H as [(Hl & v & Ev & Hv) | [(Hl & v & Ev & Hv) | Hn]].
          -- left; split; [exact Hl |]; exists v; exact (Logic.conj Ev (fun tau => proj1 (proj2 (SA _ _) _ _ _ _) (Hv tau))).
          -- right; left; split; [exact Hl |]; exists v; exact (Logic.conj Ev (fun tau => proj1 (proj2 (SB _ _) _ _ _ _) (Hv tau))).
          -- right; right; exact Hn.
        * split; [exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb) |].
          exists T1, T2; split; [exact E1 | split; [exact (proj2 (Sp _ _ _) Hp) |]].
          destruct H as [(Hl & v & Ev & Hv) | [(Hl & v & Ev & Hv) | Hn]].
          -- left; split; [exact Hl |]; exists v; exact (Logic.conj Ev (fun tau => proj2 (proj2 (SA _ _) _ _ _ _) (Hv tau))).
          -- right; left; split; [exact Hl |]; exists v; exact (Logic.conj Ev (fun tau => proj2 (proj2 (SB _ _) _ _ _ _) (Hv tau))).
          -- right; right; exact Hn.
  Qed.

  (** * Identity types *)

  Lemma glu_id_laws A a0 a1 rho delta PA EA PP EP P E : cereg rho ->
    (forall xi s, cereg (cenv_ren xi (cenv_shift s rho)) ->
       glu_laws_at l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
    (forall xi s, cereg (cenv_ren xi (cenv_shift s rho)) ->
       glu_laws_at l G (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)
         (PP xi s) (EP xi s)) ->
    gty_same P (gid_ty A a0 a1 rho delta PA EA PP) ->
    gtm_same E (gid_tm A a0 a1 rho delta PA EA PP EP) ->
    glu_laws_at l G (TId A a0 a1) rho delta P E.
  Proof.
    intros Gr IHA IHP HP HE.
    assert (Gs := fun tau => cereg_ren (fun n => n) _ (cereg_shift (dcomp tau dvar) _ Gr)).
    split.
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & T1 & t0 & t1 & E1 & Hp & H).
      split; [split; [exact Rc' | split; assumption] |].
      exists T1, t0, t1; split; [exact E1 | split; [exact Hp |]].
      destruct H as [(cf & cf' & p & Hc & F1 & F2 & Eu & Ep & Hw) | (e & Hn & Hf)].
      + left; exists cf, cf', p; split; [exact (cidp_ext _ _ _ Ec Hc) |].
        do 4 (split; [assumption |]).
        intros tau; exact (proj1 (IHP _ _ (Gs tau)) _ _ _ _ _ (creg_shift _ _ (creg_idpath _ Rc'))
                             (comp_eq_shift _ _ _ (comp_eq_idpath _ _ Ec)) (Hw tau)).
      + right; exists e; split; [exact (cneut_id_ext _ _ _ Ec Hn) | exact Hf].
    - intros rho' delta' P' E' Gr' Er Ed D'.
      destruct (glu_id_inv _ _ _ _ _ _ _ _ _ D') as (PA' & EA' & PP' & EP' & HA' & HP2 & HP' & HE').
      assert (Sr : forall xi s, ceenv (cenv_ren xi (cenv_shift s rho)) (cenv_ren xi (cenv_shift s rho')))
        by (intros; exact (ceenv_ren _ _ _ (ceenv_shift _ _ _ Er))).
      assert (Sd : forall s, seq (dcomp s delta) (dcomp s delta'))
        by (intros; exact (dcomp_seq _ _ _ _ (seq_refl _) Ed)).
      assert (Gr2 := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr')).
      assert (SA : forall xi s, gty_same (PA xi s) (PA' xi s) /\ gtm_same (EA xi s) (EA' xi s))
        by (intros xi s; exact (proj2 (IHA xi s (cereg_ren _ _ (cereg_shift _ _ Gr))) _ _ _ _
                                   (Gr2 xi s) (Sr xi s) (Sd s) (HA' xi s))).
      assert (SP : forall xi s, gty_same (PP xi s) (PP' xi s) /\ gtm_same (EP xi s) (EP' xi s))
        by (intros xi s; exact (proj2 (IHP xi s (cereg_ren _ _ (cereg_shift _ _ Gr))) _ _ _ _
                                   (Gr2 xi s) (Sr xi s) (Sd s) (HP2 xi s))).
      (* An endpoint moves along the equal values of its term. *)
      assert (Se : forall a Gamma T t, gend EA Gamma T t (ceval a rho delta) <-> gend EA' Gamma T t (ceval a rho' delta')).
      { intros a Gamma T t; pose proof (comp_eq_eval a _ _ _ _ Er Ed) as Ea; split; intros [H Y]; split.
        - intros tau; apply (proj1 (proj2 (SA _ _) _ _ _ _)).
          exact (proj1 (IHA _ _ (Gs tau)) _ _ _ _ _ (creg_shift _ _ (creg_eval a _ _ Gr')) (comp_eq_shift _ _ _ Ea) (H tau)).
        - exact (gtie_ext _ _ _ _ _ (creg_eval a _ _ Gr') Ea Y).
        - intros tau; apply (proj1 (IHA _ _ (Gs tau)) _ _ _ _ _ (creg_shift _ _ (creg_eval a _ _ Gr))
            (comp_eq_shift _ _ _ (comp_eq_sym _ _ Ea))).
          exact (proj2 (proj2 (SA _ _) _ _ _ _) (H tau)).
        - exact (gtie_ext _ _ _ _ _ (creg_eval a _ _ Gr) (comp_eq_sym _ _ Ea) Y). }
      assert (Sp : forall Gamma T1 t0 t1,
        gid_parts A a0 a1 rho delta PA EA PP Gamma T1 t0 t1 <-> gid_parts A a0 a1 rho' delta' PA' EA' PP' Gamma T1 t0 t1).
      { intros Gamma T1 t0 t1; split; intros (G1 & H & H0 & H1).
        - split; [exact (gty_rel_eenv _ _ _ _ _ _ _ Gr Gr' Er Ed G1) |].
          split; [| exact (Logic.conj (proj1 (Se _ _ _ _) H0) (proj1 (Se _ _ _ _) H1))].
          intros sigma xi Delta Hxi HD; destruct (H sigma xi Delta Hxi HD) as [K1 K2].
          exact (Logic.conj (proj1 (proj1 (SA _ _) _ _) K1) (proj1 (proj1 (SP _ _) _ _) K2)).
        - split; [exact (gty_rel_eenv _ _ _ _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) G1) |].
          split; [| exact (Logic.conj (proj2 (Se _ _ _ _) H0) (proj2 (Se _ _ _ _) H1))].
          intros sigma xi Delta Hxi HD; destruct (H sigma xi Delta Hxi HD) as [K1 K2].
          exact (Logic.conj (proj2 (proj1 (SA _ _) _ _) K1) (proj2 (proj1 (SP _ _) _ _) K2)). }
      split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; split; intros (Ht & T1 & t0 & t1 & E1 & Hp).
        * split; [exact (proj1 (tyof_iff _ _ _ _ _ _ _ Er Ed) Ht) |].
          exists T1, t0, t1; exact (Logic.conj E1 (proj1 (Sp _ _ _ _) Hp)).
        * split; [exact (proj2 (tyof_iff _ _ _ _ _ _ _ Er Ed) Ht) |].
          exists T1, t0, t1; exact (Logic.conj E1 (proj2 (Sp _ _ _ _) Hp)).
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split; intros (Hb & T1 & t0 & t1 & E1 & Hp & H).
        * split; [exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb) |].
          exists T1, t0, t1; split; [exact E1 | split; [exact (proj1 (Sp _ _ _ _) Hp) |]].
          destruct H as [(cf & cf' & p & Hc & F1 & F2 & Eu & Ep & Hw) | Hn]; [left | right; exact Hn].
          exists cf, cf', p; do 5 (split; [assumption |]).
          intros tau; exact (proj1 (proj2 (SP _ _) _ _ _ _) (Hw tau)).
        * split; [exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb) |].
          exists T1, t0, t1; split; [exact E1 | split; [exact (proj2 (Sp _ _ _ _) Hp) |]].
          destruct H as [(cf & cf' & p & Hc & F1 & F2 & Eu & Ep & Hw) | Hn]; [left | right; exact Hn].
          exists cf, cf', p; do 5 (split; [assumption |]).
          intros tau; exact (proj2 (proj2 (SP _ _) _ _ _ _) (Hw tau)).
  Qed.
End Family.
