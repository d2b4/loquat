(** The statements of C5's completeness model at every derivation of
    [teq_]: reflection, gluing and definedness at a derivation's
    relation, and readback and type readback at every derivation from
    its left closure ([cstat]), by induction on [teq_] from hypotheses
    on the universes below the level, dispatching to the cases of
    NbeStat.v, NbeStatNat.v, NbeStatPi.v, NbeStatSum.v, NbeStatId.v and
    NbeStatGlue.v ([teq_stat]); and at every level, whose universes
    satisfy those hypotheses ([teq_stat_levels]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeStatTeq.v
    (CartesianUniverses), whose header gives the sources. Departure:
    C5's [teq_] has the cases of the natural numbers, the empty and unit
    types, sums and identity types, which dispatch to their motives.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeCofLevels NbeRenLaws NbeRegularRead NbeStatNat
  NbeStatSum NbeStatId.
From Loquat.CartesianTarget Require Export NbeStatPi NbeStatGlue.

Section StatTeq.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).
Hypothesis U_ren : forall j, j < l -> forall xi c c', U j c c' -> U j (cren xi c) (cren xi c').
Hypothesis U_urel : forall j, j < l -> releq (U j) (urel j (teq j)).

(** The statements at every derivation. *)
Theorem teq_stat A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' -> cstat l U A rho delta R.
Proof.
  induction 1 as [? ? ? ? ? Hb | ? ? ? ? ? Hs | ? ? ? ? ? Hn | ? ? ? ? ? Hn | ? ? ? ? ? Hn | j ? ? ? ? ? Hj Hu
    | A B rho delta A' B' rho' delta' RA RB R DA IA DB IB HR
    | A B rho delta A' B' rho' delta' RA0 RB0 RA RB R DA0 IA0 DB0 IB0 DA IA DB IB _ HR
    | A a0 a1 rho delta A' a0' a1' rho' delta' RA RA0 RA1 R DA IA DA0 IA0 DA1 IA1 E0 E1 HR
    | A B rho delta A' B' rho' delta' RA RB R DA IA DB IB HR _ _
    | A a0 a1 rho delta A' a0' a1' rho' delta' RA RP R DA IA DP IP HR E0 _ _
    | a T f B rho delta a' T' f' B' rho' delta' RB0 RB RT RT2 R RE Ha _ _ DB0 IB0 DB _ DT IT _ _ Hf
        _ _ _ _ HR DE IE _
    | a T f B rho delta A' rho' delta' R Ha DT IT
    | A rho delta a' T' f' B' rho' delta' R _ _ DT IT
    | t rho delta A' rho' delta' Rn R Hc DA IA Dn _ Dne _ Hh
    | A rho delta t' rho' delta' Rn R _ Hc DA IA _ _ _ _ _
    | t rho delta t' rho' delta' Rs R Rq Rq' Hn0 Hn DS IS HR Hq1 Dq1 _ Hq2 Dq2 _ Dz1 _ Dz2 _ Hh Hh'];
    intros Gr Gr'.
  - exact (cstat_bool l U U_creg _ _ _ Hb).
  - exact (cstat_s1 l U U_creg _ _ _ Hs).
  - exact (cstat_nat l U U_creg _ _ _ Hn).
  - exact (cstat_empty l U U_creg _ _ _ Hn).
  - exact (cstat_unit l U U_creg _ _ _ Hn).
  - exact (cstat_univ l U U_creg U_urel _ _ _ _ Hj Hu).
  - refine (cstat_pi l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ RA RB R Gr Gr' DA DB HR _ _).
    + intros xi sigma; apply IA; apply cereg_ren, cereg_shift; assumption.
    + intros xi sigma a a' Ha.
      destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DA xi sigma) _ _ Ha) as (Ra & Ra').
      apply (IB xi sigma a a' Ha); apply cereg_ccons;
        [exact Ra | apply cereg_ren, cereg_shift, Gr | exact Ra' | apply cereg_ren, cereg_shift, Gr'].
  - refine (cstat_sigma l U U_creg U_per U_ext U_shift U_cof U_ren _ _ _ _ _ _ _ _ RA0 RB0 RA RB R
              Gr Gr' DA0 DB0 DA DB HR (IA0 Gr Gr') _ _ _).
    + intros a a' Ha.
      destruct (teq_creg l U U_creg _ _ _ _ _ _ _ DA0 _ _ Ha) as (Ra & Ra').
      apply (IB0 a a' Ha); apply cereg_ccons; assumption.
    + intros xi sigma; apply IA; apply cereg_ren, cereg_shift; assumption.
    + intros xi sigma a a' Ha.
      destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DA xi sigma) _ _ Ha) as (Ra & Ra').
      apply (IB xi sigma a a' Ha); apply cereg_ccons;
        [exact Ra | apply cereg_ren, cereg_shift, Gr | exact Ra' | apply cereg_ren, cereg_shift, Gr'].
  - refine (cstat_path l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ RA RA0 RA1 R
              Gr Gr' DA0 DA1 E0 E1 HR _ (IA0 Gr Gr') (IA1 Gr Gr')).
    intros sigma r; apply IA; apply cereg_shift; assumption.
  - refine (cstat_sum l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ RA RB R Gr Gr' DA DB HR _ _).
    + intros xi sigma; apply IA; apply cereg_ren, cereg_shift; assumption.
    + intros xi sigma; apply IB; apply cereg_ren, cereg_shift; assumption.
  - refine (cstat_id l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ RA RP R Gr Gr' DA DP HR E0 _ _).
    + intros xi sigma; apply IA; apply cereg_ren, cereg_shift; assumption.
    + intros xi sigma; apply IP; apply cereg_ren, cereg_shift; assumption.
  - refine (cstat_glue l U U_creg U_per U_ext U_cof _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RE R
              Gr Gr' Ha DB DT Hf HR (IB0 Gr Gr') _ _).
    + intros sigma Hs; apply (IT sigma Hs); apply cereg_shift; assumption.
    + intros sigma Hs; apply (IE sigma Hs); apply cereg_shift; assumption.
  - exact (cstat_glue_l l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ Gr Gr' Ha DT (IT Gr Gr')).
  - exact (IT Gr Gr').
  - destruct (proj1 Hc) as (A1 & delta1 & Hc0).
    exact (cstat_el_l l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ Gr Gr'
             (teq_el_l l U _ _ _ _ _ _ Rn R Hc DA Dn Dne Hh) Hc0
             (IA _ _ Hc0 (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr')).
  - destruct (proj1 Hc) as (A1 & delta1 & Hc0).
    exact (IA _ _ Hc0 Gr (cereg_code _ _ (creg_eval _ _ _ Gr'))).
  - refine (cstat_ne l U U_creg U_per U_ext U_shift _ _ _ _ _ _ Rs R Gr Gr'
              (teq_ne l U _ _ _ _ _ _ Rs R Rq Rq' Hn0 Hn DS HR Hq1 Dq1 Hq2 Dq2 Dz1 Dz2 Hh Hh') Hn0 Hn HR _).
    intros sigma A1 delta1 A1' delta1' Hc Hc'.
    exact (IS _ _ _ _ _ Hc Hc' (cereg_code _ _ (creg_eval _ _ _ Gr)) (cereg_code _ _ (creg_eval _ _ _ Gr'))).
Qed.

End StatTeq.

(** The statements at every derivation at every level. *)
Corollary teq_stat_levels l A rho delta A' rho' delta' R :
  teq l A rho delta A' rho' delta' R -> cereg rho -> cereg rho' -> cstat l (uels l) A rho delta R.
Proof.
  apply teq_stat.
  - intros j _ c c' H; exact (uels_creg _ _ _ _ H).
  - intros j Hj; exact (proj1 (uels_laws _ _ Hj)).
  - intros j Hj; exact (proj2 (uels_laws _ _ Hj)).
  - intros j _ tau c c' H; exact (uels_shift _ _ _ _ _ H).
  - intros j Hj; exact (uels_cof _ _ Hj).
  - intros j _ xi c c' H; exact (uels_ren _ _ _ _ _ H).
  - intros j Hj; exact (uels_lt _ _ Hj).
Qed.
