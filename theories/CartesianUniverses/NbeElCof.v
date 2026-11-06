(** A decoding moved along cofinal codes in C4's completeness model
    (C4's Norm, part (n3d8g6c1), docs/plans/c4-norm.md): a derivation
    of [teq_] whose left side is a decoding [TEl t] moves, with the
    same relation, to [TEl s] under any environment and stage where
    [s] computes cofinally with [t], given that the relations at the
    universes below the level are regular, extensional and respect
    cofinal equivalence. A composition at a code's decoding reads the
    decoding's term parts as the values of its slots, one fuel more or
    less (Evaluation.v's [vcom_el], Abstraction.v), so the model's
    derivations move from a decoding to its abstraction by this lemma
    at the decodings among its parts.

    Source: Written here, following C4's [teq_cof] (NbePerCof.v), whose
    cases at decodings, which read their terms only through the code
    computations, it restates for any two cofinal code computations;
    the derivations at the codes' decodings move by [teq_cof] itself.
    C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbePerCof.
From Loquat.CartesianUniverses Require Import NbeRegularRead.
Import ListNotations.

Section ElCof.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

Local Notation teq_mv := (teq_mv l U U_creg U_ext).

Theorem teq_el_cof t rho delta A' rho' delta' R :
  teq_ l U (TEl t) rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  forall s E dE, cereg E -> ccof (ceval s E dE) (ceval t rho delta) ->
  teq_ l U (TEl s) E dE A' rho' delta' R.
Proof.
  intros D; remember (TEl t) as X eqn:HX; revert t HX.
  induction D; intros t0 HX Gr Gr' s E dE GE [Ft Et]; try discriminate HX.
  (* [Et] carries the codes of [t] to [s], [Ft] those of [s] back. *)
  - (* a Glue type on its cofibration on the right *)
    subst A; apply teq_glue_r; [| exact H0 | exact (IHD t0 eq_refl Gr Gr' s E dE GE (conj Ft Et))].
    intros A1 d1 Hc; destruct (ccode_cle _ _ _ _ _ Ft Hc) as (d2 & Hc2 & _); exact (H _ _ Hc2).
  - (* a code on the left *)
    injection HX as E0; subst t0.
    apply (teq_el_l _ _ _ _ _ _ _ _ Rn).
    + exact (ccodes_cle _ _ Et H).
    + intros A2 d2 Hc2; destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d3 & Hc3 & S3).
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ (H0 _ _ Hc3)
                         (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr') _ _
                  (cereg_code _ _ (creg_eval _ _ _ GE)) Gr' (cenv_cof_code _ _ _ (conj Et Ft))
                  (cenv_cof_refl _)));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_sym, S3 | apply ceenv_refl | apply seq_refl].
    + intros sigma A2 d2 A3 d3 Hc2 Hc3.
      destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4), (ccode_cle _ _ _ _ _ Ft Hc3) as (d5 & Hc5 & S5).
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ (H2 _ _ _ _ _ Hc4 Hc5)
                         (cereg_code _ _ (creg_eval _ _ _ Gr))
                         (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) _ _
                  (cereg_code _ _ (creg_eval _ _ _ GE)) (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ GE)))
                  (cenv_cof_code _ _ _ (conj Et Ft)) (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (conj Et Ft)))));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_sym, S5 | apply ceenv_refl
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
    + intros sigma A2 d2 x Hc2 Hx; destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d3 & Hc3 & S3).
      assert (CS : ccof (ceval s (cenv_shift sigma E) (dcomp sigma dE))
                     (ceval t (cenv_shift sigma rho) (dcomp sigma delta))).
      { eapply ccof_trans; [apply ccof_comp_eq, comp_eq_sym, comp_eq_shift_eval, GE |].
        eapply ccof_trans; [apply ccof_shift; split; [exact Ft | exact Et] |].
        apply ccof_comp_eq, comp_eq_shift_eval, Gr. }
      pose proof (H5 _ _ _ _ Hc3 (ccne_cle _ _ _ _ Ft Hx) t eq_refl (cereg_shift _ _ Gr)
                    (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr))) s _ _ (cereg_shift sigma _ GE) CS) as K.
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ K (cereg_shift _ _ GE)
                         (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) _ _
                  (cereg_shift _ _ GE) (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ GE)))
                  (cenv_cof_refl _) (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (conj Et Ft)))));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | apply ceenv_refl
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S3]].
    + exact (cheads_cle _ _ Ft H6).
  - (* a code on the right, against a neutral code *)
    subst A; apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [| exact H0 | | exact H3 | exact H5 | exact H7].
    + intros A1 d1 Hc; destruct (ccode_cle _ _ _ _ _ Ft Hc) as (d2 & Hc2 & _); exact (H _ _ Hc2).
    + intros A1 d1 Hc.
      exact (H2 _ _ Hc t0 eq_refl Gr (cereg_code _ _ (creg_eval _ _ _ Gr')) s E dE GE (conj Ft Et)).
  - (* neutral codes *)
    injection HX as E0; subst t0.
    apply (teq_ne _ _ _ _ _ _ _ _ Rs _ Rq Rq'); [| | | | | | exact H7 | exact H8 | | exact H12 | exact (cheads_cle _ _ Ft H14) | exact H15].
    + destruct H as (e & e' & He & He' & E0); exists e, e'.
      split; [exact (ccne_cle _ _ _ _ Et He) | split; [exact He' | exact E0]].
    + intros sigma; destruct (H0 sigma) as [(e & e' & He & He' & E0) | (A1 & d1 & A1' & d1' & Hc & Hc')].
      * left; exists e, e'; split; [exact (ccne_cle _ _ _ _ Et He) | split; [exact He' | exact E0]].
      * right; destruct (ccode_cle _ _ _ _ _ Et Hc) as (d2 & Hc2 & _).
        exists A1, d2, A1', d1'; split; assumption.
    + intros sigma A1 d1 A1' d1' Hc Hc'; destruct (ccode_cle _ _ _ _ _ Ft Hc) as (d2 & Hc2 & S2).
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ (H1 _ _ _ _ _ Hc2 Hc')
                         (cereg_code _ _ (creg_eval _ _ _ Gr)) (cereg_code _ _ (creg_eval _ _ _ Gr'))) _ _
                  (cereg_code _ _ (creg_eval _ _ _ GE)) (cereg_code _ _ (creg_eval _ _ _ Gr'))
                  (cenv_cof_code _ _ _ (conj Et Ft)) (cenv_cof_refl _)));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_sym, S2 | apply ceenv_refl | apply seq_refl].
    + assert (N : forall sigma, (exists e, ccne (ceval t rho delta) sigma e) <->
                                (exists e, ccne (ceval s E dE) sigma e))
        by (intros sigma; split; intros (e & He); exists e;
            [exact (ccne_cle _ _ _ _ Et He) | exact (ccne_cle _ _ _ _ Ft He)]).
      assert (C : forall sigma, (exists A1 d1, ccode (ceval t rho delta) sigma A1 d1) <->
                                (exists A1 d1, ccode (ceval s E dE) sigma A1 d1)).
      { intros sigma; split; intros (A1 & d1 & Hc);
          [destruct (ccode_cle _ _ _ _ _ Et Hc) as (d2 & Hc2 & _)
          | destruct (ccode_cle _ _ _ _ _ Ft Hc) as (d2 & Hc2 & _)];
          exists A1, d2; exact Hc2. }
      intros c c'; rewrite (H3 c c').
      split; intros (Cc & Cc' & Hs); (split; [exact Cc | split; [exact Cc' |]]);
        intros sigma; destruct (Hs sigma) as [Hn Hcd];
        split; intros X; first [apply Hn, (N sigma), X | apply Hcd, (C sigma), X].
    + intros sigma A1 d1 Hc s0; destruct (ccode_cle _ _ _ _ _ Ft Hc) as (d2 & Hc2 & _).
      exact (cread_cle _ _ _ Et (H4 _ _ _ Hc2 s0)).
    + intros sigma s0 A2 d2 A3 d3 Hc2 Hc3.
      destruct (ccode_cle _ _ _ _ _ Ft Hc2) as (d4 & Hc4 & S4), (ccode_cle _ _ _ _ _ Ft Hc3) as (d5 & Hc5 & S5).
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ (H5 _ _ _ _ _ _ Hc4 Hc5)
                         (cereg_code _ _ (creg_eval _ _ _ Gr))
                         (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) _ _
                  (cereg_code _ _ (creg_eval _ _ _ GE)) (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ GE)))
                  (cenv_cof_code _ _ _ (conj Et Ft)) (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (conj Et Ft)))));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_sym, S5 | apply ceenv_refl
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S4]].
    + intros sigma s0 A1 d1 y Hc Hy; destruct (ccode_cle _ _ _ _ _ Ft Hc) as (d2 & Hc2 & S2).
      assert (CS : ccof (ceval s (cenv_shift (dcomp s0 sigma) E) (dcomp (dcomp s0 sigma) dE))
                     (ceval t (cenv_shift (dcomp s0 sigma) rho) (dcomp (dcomp s0 sigma) delta))).
      { eapply ccof_trans; [apply ccof_comp_eq, comp_eq_sym, comp_eq_shift_eval, GE |].
        eapply ccof_trans; [apply ccof_shift; split; [exact Ft | exact Et] |].
        apply ccof_comp_eq, comp_eq_shift_eval, Gr. }
      pose proof (H11 _ _ _ _ _ Hc2 (ccne_cle _ _ _ _ Ft Hy) t eq_refl (cereg_shift _ _ Gr)
                    (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr))) s _ _ (cereg_shift _ _ GE) CS) as K.
      apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
               (proj1 (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ K (cereg_shift _ _ GE)
                         (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)))) _ _
                  (cereg_shift _ _ GE) (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ GE)))
                  (cenv_cof_refl _) (cenv_cof_shift _ _ _ (cenv_cof_code _ _ _ (conj Et Ft)))));
        [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | apply ceenv_refl
        | apply dcomp_seq; [apply seq_refl | apply seq_sym, S2]].
Qed.

End ElCof.
