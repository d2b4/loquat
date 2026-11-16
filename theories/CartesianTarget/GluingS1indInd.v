(** The induction on [gs1] that glues C5's [s1ind]: a scrutinee glued at
    the circle satisfies the motive GluingS1indIh.v's [s1ind_ih]
    ([s1ind_ih_gs1]). At a normal form it is [s1ind_ih_nf]; at a stuck
    composition, whose cofibration the term carries only up to
    entailment, the term equals the composition at the reading's
    cofibration (GluingS1Stuck.v's [com_s1_cof_swap]), and the case is
    GluingS1indStuckIh.v's [gl_s1ind_stuck] from the inductive
    hypotheses at the tube and the base. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingS1indInd.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingS1indStuckIh.

(** * The induction *)

Theorem s1ind_ih_gs1 phi Gamma C b l : wf_ty phi (TS1 :: Gamma) C -> gsem_ty phi (TS1 :: Gamma) C ->
  has_ty phi Gamma b (ty_subst1 tbase C) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
  tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
  gsem_tm phi Gamma b (ty_subst1 tbase C) ->
  gsem_tm (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  forall Delta u X, gs1 Delta u X -> s1ind_ih phi Gamma C b l Delta u X.
Proof.
  intros HC IC Tb Tl Tl0 Tl1 Ib Il Delta u X H.
  induction H as [Delta u c t Hn Hh Nu | Delta u c r r' a a0 t' b' Hc Ha Ea1 Ea0 Hu Ht IHt Hb IHb].
  - exact (s1ind_ih_nf phi Gamma C b l HC Tb Tl Tl0 Tl1 IC Ib Il Delta u c t Hn Hh Nu).
  - destruct (com_s1_cof_swap _ _ _ _ _ _ _ _ Ea1 Ea0 Hu) as (Hu' & HK).
    intros tau rho delta Hx L P E D.
    exact (gl_s1ind_stuck phi Gamma C b l tau delta Delta u c rho r r' a t' b' HC IC Tb Tl Tl0 Tl1 Hx Hc Ha Hu' HK
      Ht Hb IHt IHb L P E D).
Qed.
