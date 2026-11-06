(** C4's gluing family (Gluing.v) moves along pointwise equal
    environments and equal stages, keeping its relations: by induction on
    a derivation, with the clauses of GluingMove.v and the laws of
    GluingExt.v. Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbePerExt.v, for the family's
    clauses.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingExt, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeExtReadings, CartesianUniverses.ReadingLaws,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.DimStability,
    CartesianUniverses.NfOf, CartesianUniverses.NbePer, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSubstWk,
    CartesianInterval.Decision, CartesianInterval.Stages,
    CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianInterval Require Import Decision Stages Syntax.
From Loquat.CartesianUniverses Require Export GluingExt.
From Loquat.CartesianUniverses Require Import NbeRegular NbeExtReadings ReadingLaws SyntaxLaws
  DimStability NfOf NbePer NbeCtx NbeSemDsubst NbeSubstWk.
Import ListNotations.

(** * Moving a derivation *)

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

  Theorem glu_move A rho delta P E : glu_ l G A rho delta P E -> cereg rho ->
    forall rho' delta', cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    glu_ l G A rho' delta' P E.
  Proof.
    induction 1 as
      [ rho delta P E HP HE | rho delta P E HP HE | j rho delta P E Hj HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
      | A a0 a1 rho delta PA EA P E HA IHA HP HE
      | a T f B rho delta PB EB PT ET PF EF P E Hoff HB IHB HT IHT HF IHF HP HE
      | a T f B rho delta P E Hon HT IHT | t rho delta A1 delta1 P E Hc HD IHD
      | t rho delta e P E Hn HP HE ];
      intros Gr rho' delta' Gr' Er Ed.
    1, 2: constructor;
      [ refine (gty_same_by _ _ _ _ HP (gty_same_refl _) _); intros Gamma T; apply tyof_iff; assumption
      | refine (gtm_same_by _ _ _ _ HE (gtm_same_refl _) _); intros Gamma T u c; split; intros [Hb Hn]; (split; [| exact Hn]);
        [ exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb)
        | exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb) ] ].
    2, 3: assert (Sr : forall xi s, ceenv (cenv_ren xi (cenv_shift s rho)) (cenv_ren xi (cenv_shift s rho')))
        by (intros; exact (ceenv_ren _ _ _ (ceenv_shift _ _ _ Er)));
      assert (Sd : forall s, seq (dcomp s delta) (dcomp s delta'))
        by (intros; exact (dcomp_seq _ _ _ _ (seq_refl _) Ed));
      assert (Rs := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr));
      assert (Rs' := fun xi s => cereg_ren xi _ (cereg_shift s _ Gr'));
      assert (FA : forall xi s, glu_ l G A (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') (PA xi s) (EA xi s))
        by (intros xi s; exact (IHA xi s (Rs xi s) _ _ (Rs' xi s) (Sr xi s) (Sd s)));
      assert (FB : forall xi s x, cper A (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') x x ->
        glu_ l G B (ccons x (cenv_ren xi (cenv_shift s rho'))) (dcomp s delta') (PB xi s x) (EB xi s x))
        by (intros xi s x Hx; pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx;
            exact (IHB xi s x (cper_eenv _ _ _ _ _ _ _ (Rs' _ _) (Rs _ _) (ceenv_sym _ _ (Sr _ _)) (seq_sym _ _ (Sd _)) Hx)
              (cereg_ccons _ _ Rx (Rs _ _)) _ _ (cereg_ccons _ _ Rx (Rs' _ _))
              (ceenv_ccons _ _ _ _ (comp_eq_refl x) (Sr _ _)) (Sd _)));
      assert (Bk := fun A xi x => cper_part _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) A xi x);
      assert (R1 := fun xi => gty_same_refl (PA xi dvar));
      assert (R2 := fun xi s => gtm_same_refl (EA xi s));
      assert (R3 := fun xi (x : comp) (_ : cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x) =>
                      gty_same_refl (PB xi dvar x));
      assert (R3' := fun xi (x : comp) (_ : cper A (cenv_ren xi (cenv_shift dvar rho')) (dcomp dvar delta') x x) =>
                      gty_same_refl (PB xi dvar x));
      assert (R4 := fun xi (x : comp) (_ : cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x) =>
                      gtm_same_refl (EB xi dvar x));
      assert (R4' := fun xi (x : comp) (_ : cper A (cenv_ren xi (cenv_shift dvar rho')) (dcomp dvar delta') x x) =>
                      gtm_same_refl (EB xi dvar x)).
    - apply glu_univ; [exact Hj | |].
      + refine (gty_same_by _ _ _ _ HP (gty_same_refl _) _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE (gtm_same_refl _) _); intros Gamma T u c; split;
          [exact (guniv_move _ _ _ _ Er Ed _ _ _ _ _ _) |
           exact (guniv_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _)].
    - refine (glu_pi _ _ _ _ _ _ PA EA PB EB _ _ FA FB _ _).
      + refine (gty_same_by _ _ _ _ HP (gty_same_refl _) _); intros Gamma T; split.
        * exact (gpair_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3).
        * exact (gpair_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3').
      + refine (gtm_same_by _ _ _ _ HE (gtm_same_refl _) _); intros Gamma T u c; split.
        * exact (gpi_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3 R4).
        * exact (gpi_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3' R4').
    - refine (glu_sigma _ _ _ _ _ _ PA EA PB EB _ _ FA FB _ _).
      + refine (gty_same_by _ _ _ _ HP (gty_same_refl _) _); intros Gamma T; split.
        * exact (gpair_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3).
        * exact (gpair_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3').
      + refine (gtm_same_by _ _ _ _ HE (gtm_same_refl _) _); intros Gamma T u c; split.
        * exact (gsigma_move _ _ _ _ Gr Gr' Er Ed _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3 R4).
        * exact (gsigma_move _ _ _ _ Gr' Gr (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3' R4').
    - assert (Gs := fun s => cereg_shift s _ Gr).
      assert (Lw := fun s r => proj1 (glu_laws l G Gext _ _ _ _ _ (HA s r) (Gs s))).
      assert (Ev : forall t, comp_eq (ceval t rho delta) (ceval t rho' delta'))
        by (intros t; exact (comp_eq_eval _ _ _ _ _ Er Ed)).
      assert (Mv : forall Gamma T1 t0 t1, gpath_parts a0 a1 rho delta PA EA Gamma T1 t0 t1 <->
        gpath_parts a0 a1 rho' delta' PA EA Gamma T1 t0 t1).
      { intros Gamma T1 t0 t1; split; apply gpath_parts_move;
          first [ intros r; exact (gty_same_refl _)
                | intros G1 T w H; exact (Lw _ _ _ _ _ _ _ (creg_eval _ _ _ Gr') (Ev _) H)
                | intros G1 T w H; exact (Lw _ _ _ _ _ _ _ (creg_eval _ _ _ Gr) (comp_eq_sym _ _ (Ev _)) H) ]. }
      refine (glu_path _ _ _ _ _ _ _ PA EA _ _ _ _ _).
      + intros s r; exact (IHA s r (Gs s) _ _ (cereg_shift _ _ Gr') (ceenv_shift _ _ _ Er)
          (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Ed))).
      + refine (gty_same_by _ _ _ _ HP (gty_same_refl _) _); intros Gamma T; split;
          intros (Ht & T1 & t0 & t1 & E1 & Hp); (split; [apply (tyof_iff _ _ _ _ _ _ _ Er Ed); exact Ht |]);
          exists T1, t0, t1; (split; [exact E1 | apply (Mv _ _ _ _); exact Hp]).
      + refine (gtm_same_by _ _ _ _ HE (gtm_same_refl _) _); intros Gamma T u c; split;
          intros (Hb & T1 & t0 & t1 & E1 & Hp & H);
          (split; [| exists T1, t0, t1; split; [exact E1 | split; [apply (Mv _ _ _ _); exact Hp | exact H]]]).
        * exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
        * exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
    - assert (Sd : forall s, seq (dcomp s delta) (dcomp s delta'))
        by (intros; exact (dcomp_seq _ _ _ _ (seq_refl _) Ed)).
      assert (Gu : forall s, decide [] (csubst (dcomp s delta) a) = decide [] (csubst (dcomp s delta') a))
        by (intros s; rewrite (csubst_ext _ _ a (Sd s)); reflexivity).
      assert (Gs := fun s => cereg_shift s _ Gr); assert (Gs' := fun s => cereg_shift s _ Gr').
      assert (Sv := fun s => ceenv_shift s _ _ Er).
      assert (Ev : forall s, comp_eq (ceval f (cenv_shift s rho) (dcomp s delta))
                                     (ceval f (cenv_shift s rho') (dcomp s delta')))
        by (intros s; exact (comp_eq_eval _ _ _ _ _ (Sv s) (Sd s))).
      assert (Lf := fun s Hs => proj1 (glu_laws l G Gext _ _ _ _ _ (HF s Hs) (Gs s))).
      assert (LB := proj1 (glu_laws l G Gext _ _ _ _ _ HB Gr)).
      assert (Mv1 : forall Gamma T' f' B', gglue_parts a f rho delta PB PT EF Gamma T' f' B' ->
        gglue_parts a f rho' delta' PB PT EF Gamma T' f' B').
      { intros Gamma T' f' B'; apply (gglue_parts_move _ _ _ _ Ed _ _ _ _ _ _ _ _ _ _ _ _ (gty_same_refl _)).
        - intros s _; apply gty_same_refl.
        - intros s Hs G1 T1 w H; exact (Lf s Hs _ _ _ _ _ (creg_eval _ _ _ (Gs' s)) (Ev s) H). }
      assert (Mv2 : forall Gamma T' f' B', gglue_parts a f rho' delta' PB PT EF Gamma T' f' B' ->
        gglue_parts a f rho delta PB PT EF Gamma T' f' B').
      { intros Gamma T' f' B'; apply (gglue_parts_move _ _ _ _ (seq_sym _ _ Ed) _ _ _ _ _ _ _ _ _ _ _ _ (gty_same_refl _)).
        - intros s _; apply gty_same_refl.
        - intros s Hs G1 T1 w H; rewrite <- Gu in Hs.
          exact (Lf s Hs _ _ _ _ _ (creg_eval _ _ _ (Gs s)) (comp_eq_sym _ _ (Ev s)) H). }
      assert (Eu : forall c, comp_eq (cunglue a rho delta (ceval f rho delta) c)
                                     (cunglue a rho' delta' (ceval f rho' delta') c))
        by (intros c; exact (comp_eq_unglue _ _ _ _ _ _ _ _ _ Ed (comp_eq_eval _ _ _ _ _ Er Ed) (comp_eq_refl _))).
      refine (glu_glue _ _ _ _ _ _ _ _ PB EB PT ET PF EF _ _ _ _ _ _ _ _).
      + rewrite <- (csubst_ext _ _ a Ed); exact Hoff.
      + exact (IHB Gr _ _ Gr' Er Ed).
      + intros s Hs; rewrite <- Gu in Hs; exact (IHT s Hs (Gs s) _ _ (Gs' s) (Sv s) (Sd s)).
      + intros s Hs; rewrite <- Gu in Hs; exact (IHF s Hs (Gs s) _ _ (Gs' s) (Sv s) (Sd s)).
      + refine (gty_same_by _ _ _ _ HP (gty_same_refl _) _); intros Gamma X; split;
          intros (Ht & a' & T' & f' & B' & E1 & Hp); (split; [apply (tyof_iff _ _ _ _ _ _ _ Er Ed); exact Ht |]);
          exists a', T', f', B'; split; first [exact E1 | apply Mv1; exact Hp | apply Mv2; exact Hp].
      + refine (gtm_same_by _ _ _ _ HE (gtm_same_refl _) _); intros Gamma X u c; split;
          intros (Hb & a' & T' & f' & B' & E1 & Hp & H).
        * split; [exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb) |].
          exists a', T', f', B'; split; [exact E1 | split; [apply Mv1; exact Hp |]].
          refine (LB _ _ _ _ _ _ (Eu c) H).
          exact (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr') (proj1 Hb)).
        * split; [exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb) |].
          exists a', T', f', B'; split; [exact E1 | split; [apply Mv2; exact Hp |]].
          refine (LB _ _ _ _ _ _ (comp_eq_sym _ _ (Eu c)) H).
          exact (creg_unglue _ _ _ _ _ (creg_eval _ _ _ Gr) (proj1 Hb)).
    - apply glu_glue_on; [rewrite <- (csubst_ext _ _ a Ed); exact Hon | exact (IHT Gr _ _ Gr' Er Ed)].
    - assert (Ee : comp_eq (ceval t rho delta) (ceval t rho' delta')) by exact (comp_eq_eval _ _ _ _ _ Er Ed).
      destruct (ccode_ext _ _ _ _ _ Ee Hc) as (delta2 & Hc2 & S).
      apply (glu_el _ _ _ _ _ A1 delta2 _ _ Hc2).
      exact (IHD (cereg_code _ _ (creg_eval _ _ _ Gr)) _ _ (cereg_code _ _ (creg_eval _ _ _ Gr'))
        (ceenv_code _ _ _ Ee) S).
    - apply (glu_ne _ _ _ _ _ e).
      + exact (ccne_ext _ _ _ _ (comp_eq_eval _ _ _ _ _ Er Ed) Hn).
      + refine (gty_same_by _ _ _ _ HP (gty_same_refl _) _); intros Gamma T; apply tyof_iff; assumption.
      + refine (gtm_same_by _ _ _ _ HE (gtm_same_refl _) _); intros Gamma T u c; split; intros [Hb Hg]; (split; [| exact Hg]).
        * exact (gbase_move _ _ _ _ Er Ed _ _ _ _ _ Hb).
        * exact (gbase_move _ _ _ _ (ceenv_sym _ _ Er) (seq_sym _ _ Ed) _ _ _ _ _ Hb).
  Qed.
End Family.

(** * Examples *)

(** The type [bool]'s derivation moves to an equal stage. *)
Example glu_bool_move (rho : cenv) (Gr : cereg rho) delta delta' P E (Ed : seq delta delta') :
  glu_ 0 (fun _ _ _ _ _ _ => False) TBool rho delta P E ->
  glu_ 0 (fun _ _ _ _ _ _ => False) TBool rho delta' P E.
Proof.
  intros D; exact (glu_move 0 _ (fun j Hj => match Nat.nlt_0_r j Hj with end) _ _ _ _ _ D Gr _ _ Gr
    (ceenv_refl _) Ed).
Qed.
