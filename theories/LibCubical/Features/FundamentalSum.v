(** Sums' case of the fundamental lemma of the feature pilot, stated
    over the model as a parameter, as Π's is in [Fundamental.v]: sums'
    model gives their semantic rules over the base's model, and each
    case takes the motives of a rule's premises, the base's motives, to
    its conclusion's. Every rule of sums carries its summands' validity
    as premises, except the equality of two sums, whose motives carry
    it; so sums' model needs no inversion of a sum's validity, where Π's
    has one. The types of the eliminator's branches are the product's
    ([SumDefsT]). The code of sums in the universes and composition at
    a sum are left out, as Π's code and composition are from Π's case.

    Source: Written here, following C5's [NbeFundamental.v] (its cases
    at sums' rules, [W_sum] to [E_sumrec_inr]), [NbeFundSum.v]
    ([cfund_inl] to [cfund_sumrec_inr]) and [NbeFundSumId.v]
    ([cv_ty_sum], [cv_tyeq_sum]) (CartesianTarget). Part (p4) of the
    reuse plan, version (ii): one module type per former.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export Fundamental SumTyping.

(** * Sums' model *)

Module Type SumModel (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import M : BaseModel I D B BD) (Import Su : SumSyntax I B)
    (Import SD : SumDefsT I D B BD Su).
  Parameter Inline sty_sum : forall phi Gamma A B,
    sty phi Gamma A -> sty phi Gamma B -> sty phi Gamma (TSum A B).
  Parameter Inline steq_sum : forall phi Gamma A A' B B',
    steq phi Gamma A A' -> steq phi Gamma B B' ->
    steq phi Gamma (TSum A B) (TSum A' B').
  Parameter Inline shas_inl : forall phi Gamma A B t,
    sty phi Gamma A -> sty phi Gamma B -> shas phi Gamma t A ->
    shas phi Gamma (tinl t) (TSum A B).
  Parameter Inline shas_inr : forall phi Gamma A B t,
    sty phi Gamma A -> sty phi Gamma B -> shas phi Gamma t B ->
    shas phi Gamma (tinr t) (TSum A B).
  Parameter Inline shas_sumrec : forall phi Gamma A B C l r s,
    sty phi (TSum A B :: Gamma) C -> sty phi Gamma A -> sty phi Gamma B ->
    shas phi (A :: Gamma) l (sumrec_inl_ty C) ->
    shas phi (B :: Gamma) r (sumrec_inr_ty C) ->
    shas phi Gamma s (TSum A B) ->
    shas phi Gamma (sumrec C l r s) (ty_subst1 s C).
  Parameter Inline stmeq_inl : forall phi Gamma A B t t',
    sty phi Gamma A -> sty phi Gamma B -> stmeq phi Gamma t t' A ->
    stmeq phi Gamma (tinl t) (tinl t') (TSum A B).
  Parameter Inline stmeq_inr : forall phi Gamma A B t t',
    sty phi Gamma A -> sty phi Gamma B -> stmeq phi Gamma t t' B ->
    stmeq phi Gamma (tinr t) (tinr t') (TSum A B).
  Parameter Inline stmeq_sumrec : forall phi Gamma A B C C' l l' r r' s s',
    steq phi (TSum A B :: Gamma) C C' -> sty phi Gamma A -> sty phi Gamma B ->
    stmeq phi (A :: Gamma) l l' (sumrec_inl_ty C) ->
    stmeq phi (B :: Gamma) r r' (sumrec_inr_ty C) ->
    stmeq phi Gamma s s' (TSum A B) ->
    stmeq phi Gamma (sumrec C l r s) (sumrec C' l' r' s') (ty_subst1 s C).
  Parameter Inline stmeq_sumrec_inl : forall phi Gamma A B C l r t,
    sty phi (TSum A B :: Gamma) C -> sty phi Gamma A -> sty phi Gamma B ->
    shas phi (A :: Gamma) l (sumrec_inl_ty C) ->
    shas phi (B :: Gamma) r (sumrec_inr_ty C) ->
    shas phi Gamma t A ->
    stmeq phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C).
  Parameter Inline stmeq_sumrec_inr : forall phi Gamma A B C l r t,
    sty phi (TSum A B :: Gamma) C -> sty phi Gamma A -> sty phi Gamma B ->
    shas phi (A :: Gamma) l (sumrec_inl_ty C) ->
    shas phi (B :: Gamma) r (sumrec_inr_ty C) ->
    shas phi Gamma t B ->
    stmeq phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C).
End SumModel.

(** * Sums' case *)

Module SumFund (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import M : BaseModel I D B BD)
    (Import FM : BaseMotivesT I D B BD M) (Import Su : SumSyntax I B)
    (Import SD : SumDefsT I D B BD Su) (Import SM : SumModel I D B BD M Su SD).

  Lemma fund_W_sum phi Gamma A B0 :
    sty phi Gamma A -> sty phi Gamma B0 -> sty phi Gamma (TSum A B0).
  Proof. exact (sty_sum phi Gamma A B0). Qed.
  Lemma fund_T_inl phi Gamma A B0 t :
    sty phi Gamma A -> sty phi Gamma B0 -> fv_has phi Gamma t A ->
    fv_has phi Gamma (tinl t) (TSum A B0).
  Proof.
    intros HA HB [Ht _]; split; [exact (shas_inl _ _ _ _ _ HA HB Ht) | exact (sty_sum _ _ _ _ HA HB)].
  Qed.
  Lemma fund_T_inr phi Gamma A B0 t :
    sty phi Gamma A -> sty phi Gamma B0 -> fv_has phi Gamma t B0 ->
    fv_has phi Gamma (tinr t) (TSum A B0).
  Proof.
    intros HA HB [Ht _]; split; [exact (shas_inr _ _ _ _ _ HA HB Ht) | exact (sty_sum _ _ _ _ HA HB)].
  Qed.
  Lemma fund_T_sumrec phi Gamma A B0 C l r s :
    sty phi (TSum A B0 :: Gamma) C -> sty phi Gamma A -> sty phi Gamma B0 ->
    fv_has phi (A :: Gamma) l (sumrec_inl_ty C) ->
    fv_has phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    fv_has phi Gamma s (TSum A B0) ->
    fv_has phi Gamma (sumrec C l r s) (ty_subst1 s C).
  Proof.
    intros KC HA HB [Hl _] [Hr _] [Hs _]; split.
    - exact (shas_sumrec _ _ _ _ _ _ _ _ KC HA HB Hl Hr Hs).
    - exact (sty_subst1 _ _ _ _ _ Hs KC).
  Qed.
  Lemma fund_TE_sum phi Gamma A A' B0 B0' :
    fv_tyeq phi Gamma A A' -> fv_tyeq phi Gamma B0 B0' ->
    fv_tyeq phi Gamma (TSum A B0) (TSum A' B0').
  Proof.
    intros (HA & LA & RA) (HB & LB & RB); split; [exact (steq_sum _ _ _ _ _ _ HA HB) |].
    split; [exact (sty_sum _ _ _ _ LA LB) | exact (sty_sum _ _ _ _ RA RB)].
  Qed.
  Lemma fund_E_inl phi Gamma A B0 t t' :
    sty phi Gamma A -> sty phi Gamma B0 -> fv_tmeq phi Gamma t t' A ->
    fv_tmeq phi Gamma (tinl t) (tinl t') (TSum A B0).
  Proof.
    intros HA HB [Ht _]; split; [exact (stmeq_inl _ _ _ _ _ _ HA HB Ht) | exact (sty_sum _ _ _ _ HA HB)].
  Qed.
  Lemma fund_E_inr phi Gamma A B0 t t' :
    sty phi Gamma A -> sty phi Gamma B0 -> fv_tmeq phi Gamma t t' B0 ->
    fv_tmeq phi Gamma (tinr t) (tinr t') (TSum A B0).
  Proof.
    intros HA HB [Ht _]; split; [exact (stmeq_inr _ _ _ _ _ _ HA HB Ht) | exact (sty_sum _ _ _ _ HA HB)].
  Qed.
  Lemma fund_E_sumrec phi Gamma A B0 C C' l l' r r' s s' :
    fv_tyeq phi (TSum A B0 :: Gamma) C C' -> sty phi Gamma A -> sty phi Gamma B0 ->
    fv_tmeq phi (A :: Gamma) l l' (sumrec_inl_ty C) ->
    fv_tmeq phi (B0 :: Gamma) r r' (sumrec_inr_ty C) ->
    fv_tmeq phi Gamma s s' (TSum A B0) ->
    fv_tmeq phi Gamma (sumrec C l r s) (sumrec C' l' r' s') (ty_subst1 s C).
  Proof.
    intros (HC & KC & _) HA HB [Hl _] [Hr _] [Hs _]; split.
    - exact (stmeq_sumrec _ _ _ _ _ _ _ _ _ _ _ _ HC HA HB Hl Hr Hs).
    - exact (sty_subst1 _ _ _ _ _ (stmeq_l _ _ _ _ _ Hs) KC).
  Qed.
  Lemma fund_E_sumrec_inl phi Gamma A B0 C l r t :
    sty phi (TSum A B0 :: Gamma) C -> sty phi Gamma A -> sty phi Gamma B0 ->
    fv_has phi (A :: Gamma) l (sumrec_inl_ty C) ->
    fv_has phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    fv_has phi Gamma t A ->
    fv_tmeq phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C).
  Proof.
    intros KC HA HB [Hl _] [Hr _] [Ht _]; split.
    - exact (stmeq_sumrec_inl _ _ _ _ _ _ _ _ KC HA HB Hl Hr Ht).
    - exact (sty_subst1 _ _ _ _ _ (shas_inl _ _ _ _ _ HA HB Ht) KC).
  Qed.
  Lemma fund_E_sumrec_inr phi Gamma A B0 C l r t :
    sty phi (TSum A B0 :: Gamma) C -> sty phi Gamma A -> sty phi Gamma B0 ->
    fv_has phi (A :: Gamma) l (sumrec_inl_ty C) ->
    fv_has phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    fv_has phi Gamma t B0 ->
    fv_tmeq phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C).
  Proof.
    intros KC HA HB [Hl _] [Hr _] [Ht _]; split.
    - exact (stmeq_sumrec_inr _ _ _ _ _ _ _ _ KC HA HB Hl Hr Ht).
    - exact (sty_subst1 _ _ _ _ _ (shas_inr _ _ _ _ _ HA HB Ht) KC).
  Qed.
End SumFund.
