(** The laws of C4's gluing family (GluingExt.v) at a path closure and at
    a Glue closure off its cofibration: the family's cases there, given the
    laws at their parts. Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbePerExt.v ([teq_ext]) and
    NbePerIrrel.v ([teq_irrel]), for the family's own clauses.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingPairExt, CartesianUniverses.NbeCtx,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingPairExt.
From Loquat.CartesianUniverses Require Import NbeCtx.
Import ListNotations.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).

  Lemma glu_path_laws A a0 a1 rho delta PA EA P E : cereg rho ->
    (forall s r, cereg (cenv_shift s rho) ->
       glu_laws_at l G A (cenv_shift s rho) (dscons r (dcomp s delta)) (PA s r) (EA s r)) ->
    gty_same P (gpath_ty A a0 a1 rho delta PA EA) ->
    gtm_same E (gpath_tm A a0 a1 rho delta PA EA) ->
    glu_laws_at l G (TPath A a0 a1) rho delta P E.
  Proof.
    intros Gr IHA HP HE; split.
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
          first [ intros s r; exact (proj1 (SA s r))
                | intros s r; exact (gty_same_sym _ _ (proj1 (SA s r)))
                | apply S0 | apply S1 ]. }
      split.
      + refine (gty_same_by _ _ _ _ HP HP' _); intros Gamma T; split;
          intros (Ht & T1 & t0 & t1 & E1 & Hp); (split; [apply (tyof_iff _ _ _ _ _ _ _ Er Ed); exact Ht |]);
          exists T1, t0, t1; (split; [exact E1 | apply (Mv _ _ _ _); exact Hp]).
      + refine (gtm_same_by _ _ _ _ HE HE' _); intros Gamma T u c; split;
          intros (Hb & T1 & t0 & t1 & E1 & Hp & H); (split; [| exists T1, t0, t1; split; [exact E1 | split; [apply (Mv _ _ _ _); exact Hp | intros r; apply (proj2 (SA dvar r)), H]]]).
        * exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
        * exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
  Qed.

  Lemma glu_glue_laws a T f B rho delta PB EB PT ET PF EF P E : cereg rho ->
    decide [] (csubst delta a) = false ->
    (forall s, cereg (cenv_shift s rho) -> glu_laws_at l G B (cenv_shift s rho) (dcomp s delta) (PB s) (EB s)) ->
    (forall s, decide [] (csubst (dcomp s delta) a) = true -> cereg (cenv_shift s rho) ->
       glu_laws_at l G T (cenv_shift s rho) (dcomp s delta) (PT s) (ET s)) ->
    (forall s, decide [] (csubst (dcomp s delta) a) = true -> cereg (cenv_shift s rho) ->
       glu_laws_at l G (equiv T B) (cenv_shift s rho) (dcomp s delta) (PF s) (EF s)) ->
    gty_same P (gglue_ty a T f B rho delta PB PT EF) ->
    gtm_same E (gglue_tm a T f B rho delta PB EB PT EF) ->
    glu_laws_at l G (TGlue a T f B) rho delta P E.
  Proof.
    intros Gr Hoff IHB IHT IHF HP HE; split.
    - intros Gamma X u c c' Rc' Ec H; apply HE in H; apply HE.
      destruct H as ((Rc & Hu & Ht) & a' & T' & f' & B' & E1 & Hp & H).
      split; [split; [exact Rc' | split; assumption] |].
      exists a', T', f', B'; split; [exact E1 | split; [exact Hp |]].
      refine (proj1 (IHB dvar (cereg_shift _ _ Gr)) _ _ _ _ _ (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) Rc') _ H).
      exact (comp_eq_unglue _ _ _ _ _ _ _ _ _ (seq_refl _) (comp_eq_refl _) Ec).
    - intros rho' delta' P' E' Gr' Er Ed D'.
      destruct (glu_glue_inv _ _ _ _ _ _ _ _ _ _ D') as [[Hon' _] | [_ (PB' & EB' & PT' & ET' & PF' & EF' & HB' & HT' & HF' & HP' & HE')]].
      { rewrite <- (csubst_ext _ _ a Ed) in Hon'; congruence. }
      assert (Sd : forall s, seq (dcomp s delta) (dcomp s delta'))
        by (intros; exact (dcomp_seq _ _ _ _ (seq_refl _) Ed)).
      assert (Gu : forall s, decide [] (csubst (dcomp s delta) a) = decide [] (csubst (dcomp s delta') a))
        by (intros s; rewrite (csubst_ext _ _ a (Sd s)); reflexivity).
      assert (Gs := fun s => cereg_shift s _ Gr); assert (Gs' := fun s => cereg_shift s _ Gr').
      assert (Sv := fun s => ceenv_shift s _ _ Er).
      assert (SB : forall s, gty_same (PB s) (PB' s) /\ gtm_same (EB s) (EB' s))
        by (intros s; exact (proj2 (IHB s (Gs s)) _ _ _ _ (Gs' s) (Sv s) (Sd s) (HB' s))).
      assert (ST : forall s (Hs : decide [] (csubst (dcomp s delta) a) = true), gty_same (PT s) (PT' s)).
      { intros s Hs; exact (proj1 (proj2 (IHT s Hs (Gs s)) _ _ _ _ (Gs' s) (Sv s) (Sd s)
          (HT' s ltac:(rewrite <- Gu; exact Hs)))). }
      assert (SF : forall s (Hs : decide [] (csubst (dcomp s delta) a) = true), gtm_same (EF s) (EF' s)).
      { intros s Hs; exact (proj2 (proj2 (IHF s Hs (Gs s)) _ _ _ _ (Gs' s) (Sv s) (Sd s)
          (HF' s ltac:(rewrite <- Gu; exact Hs)))). }
      assert (Ev : forall s, comp_eq (ceval f (cenv_shift s rho) (dcomp s delta))
                                     (ceval f (cenv_shift s rho') (dcomp s delta')))
        by (intros s; exact (comp_eq_eval _ _ _ _ _ (Sv s) (Sd s))).
      assert (Mv1 : forall Gamma a' T' f' B', gglue_parts a f rho delta PB PT EF Gamma a' T' f' B' ->
        gglue_parts a f rho' delta' PB' PT' EF' Gamma a' T' f' B').
      { intros Gamma a' T' f' B'; apply (gglue_parts_move _ _ _ _ Ed _ _ _ _ _ _ _ _ _ _ _ _ _ (fun s => proj1 (SB s)) ST).
        intros s Hs Gamma1 T1 w H; apply (SF s Hs).
        exact (proj1 (IHF s Hs (Gs s)) _ _ _ _ _ (creg_eval _ _ _ (Gs' s)) (Ev s) H). }
      assert (Mv2 : forall Gamma a' T' f' B', gglue_parts a f rho' delta' PB' PT' EF' Gamma a' T' f' B' ->
        gglue_parts a f rho delta PB PT EF Gamma a' T' f' B').
      { intros Gamma a' T' f' B'; apply (gglue_parts_move _ _ _ _ (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ _ _ (fun s => gty_same_sym _ _ (proj1 (SB s)))).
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
          apply (proj2 (SB dvar)); refine (proj1 (IHB dvar (Gs dvar)) _ _ _ _ _ _ (Eu c) H).
          exact (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr') (proj1 Hb)).
        * split; [exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb) |].
          exists a', T', f', B'; split; [exact E1 | split; [apply Mv2; exact Hp |]].
          apply (proj2 (SB dvar)) in H; refine (proj1 (IHB dvar (Gs dvar)) _ _ _ _ _ _ (comp_eq_sym _ _ (Eu c)) H).
          exact (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) (proj1 Hb)).
  Qed.
End Family.
