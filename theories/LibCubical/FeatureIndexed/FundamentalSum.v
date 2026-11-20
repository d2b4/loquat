(** Sums' case of the fundamental lemma of the feature pilot, stated
    over the model as a parameter at every feature set with sums, as
    Π's is in [Fundamental.v]: sums' model, a record over the base's
    model, gives their semantic rules, each taking sums' guard, and
    each case takes the base's motives of a rule's premises to its
    conclusion's. Every rule of sums carries its summands' validity as
    premises, except the equality of two sums, whose motives carry it;
    so sums' model needs no inversion of a sum's validity, where Π's
    has one. The code of sums in the universes and composition at a sum
    are left out, as Π's code and composition are from Π's case.

    Source: Written here, following C5's [NbeFundamental.v] (its cases
    at sums' rules, [W_sum] to [E_sumrec_inr]), [NbeFundSum.v]
    ([cfund_inl] to [cfund_sumrec_inr]) and [NbeFundSumId.v]
    ([cv_ty_sum], [cv_tyeq_sum]) (CartesianTarget). Part (p4) of the
    reuse plan, version (iii): one syntax indexed by a feature record.

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCubical.FeatureIndexed Require Export Fundamental.
Import Ops IndexFund.Model.

(** In a module of its own, since version (ii)'s functor states lemmas
    of the same names. *)
Module IndexFundSum.

(** * Sums' model *)

Section Model.
Context (F : Features) (M : BaseModel F).
Local Notation Sum := (On (has_sum F)).
Local Notation TSum := (TSum F).
Local Notation tinl := (tinl F).
Local Notation tinr := (tinr F).
Local Notation sumrec := (sumrec F).

Record SumModel := {
  sty_sum : forall (gs : Sum) phi Gamma A B,
      sty F M phi Gamma A -> sty F M phi Gamma B -> sty F M phi Gamma (TSum gs A B);
  steq_sum : forall (gs : Sum) phi Gamma A A' B B',
      steq F M phi Gamma A A' -> steq F M phi Gamma B B' ->
      steq F M phi Gamma (TSum gs A B) (TSum gs A' B');
  shas_inl : forall (gs : Sum) phi Gamma A B t,
      sty F M phi Gamma A -> sty F M phi Gamma B -> shas F M phi Gamma t A ->
      shas F M phi Gamma (tinl gs t) (TSum gs A B);
  shas_inr : forall (gs : Sum) phi Gamma A B t,
      sty F M phi Gamma A -> sty F M phi Gamma B -> shas F M phi Gamma t B ->
      shas F M phi Gamma (tinr gs t) (TSum gs A B);
  shas_sumrec : forall (gs : Sum) phi Gamma A B C l r s,
      sty F M phi (TSum gs A B :: Gamma) C -> sty F M phi Gamma A -> sty F M phi Gamma B ->
      shas F M phi (A :: Gamma) l (sumrec_inl_ty gs C) ->
      shas F M phi (B :: Gamma) r (sumrec_inr_ty gs C) ->
      shas F M phi Gamma s (TSum gs A B) ->
      shas F M phi Gamma (sumrec gs C l r s) (ty_subst1 s C);
  stmeq_inl : forall (gs : Sum) phi Gamma A B t t',
      sty F M phi Gamma A -> sty F M phi Gamma B -> stmeq F M phi Gamma t t' A ->
      stmeq F M phi Gamma (tinl gs t) (tinl gs t') (TSum gs A B);
  stmeq_inr : forall (gs : Sum) phi Gamma A B t t',
      sty F M phi Gamma A -> sty F M phi Gamma B -> stmeq F M phi Gamma t t' B ->
      stmeq F M phi Gamma (tinr gs t) (tinr gs t') (TSum gs A B);
  stmeq_sumrec : forall (gs : Sum) phi Gamma A B C C' l l' r r' s s',
      steq F M phi (TSum gs A B :: Gamma) C C' -> sty F M phi Gamma A -> sty F M phi Gamma B ->
      stmeq F M phi (A :: Gamma) l l' (sumrec_inl_ty gs C) ->
      stmeq F M phi (B :: Gamma) r r' (sumrec_inr_ty gs C) ->
      stmeq F M phi Gamma s s' (TSum gs A B) ->
      stmeq F M phi Gamma (sumrec gs C l r s) (sumrec gs C' l' r' s') (ty_subst1 s C);
  stmeq_sumrec_inl : forall (gs : Sum) phi Gamma A B C l r t,
      sty F M phi (TSum gs A B :: Gamma) C -> sty F M phi Gamma A -> sty F M phi Gamma B ->
      shas F M phi (A :: Gamma) l (sumrec_inl_ty gs C) ->
      shas F M phi (B :: Gamma) r (sumrec_inr_ty gs C) ->
      shas F M phi Gamma t A ->
      stmeq F M phi Gamma (sumrec gs C l r (tinl gs t)) (tm_subst1 t l)
        (ty_subst1 (tinl gs t) C);
  stmeq_sumrec_inr : forall (gs : Sum) phi Gamma A B C l r t,
      sty F M phi (TSum gs A B :: Gamma) C -> sty F M phi Gamma A -> sty F M phi Gamma B ->
      shas F M phi (A :: Gamma) l (sumrec_inl_ty gs C) ->
      shas F M phi (B :: Gamma) r (sumrec_inr_ty gs C) ->
      shas F M phi Gamma t B ->
      stmeq F M phi Gamma (sumrec gs C l r (tinr gs t)) (tm_subst1 t r)
        (ty_subst1 (tinr gs t) C) }.
End Model.

(** * Sums' case *)

Section SumFund.
Context {F : Features} (M : BaseModel F) (SM : SumModel F M).
Local Notation Sum := (On (has_sum F)).
Local Notation TSum := (TSum F).
Local Notation tinl := (tinl F).
Local Notation tinr := (tinr F).
Local Notation sumrec := (sumrec F).
Local Notation sty := (sty F M).
Local Notation shas := (shas F M).
Local Notation steq := (steq F M).
Local Notation stmeq := (stmeq F M).
Local Notation fv_has := (fv_has F M).
Local Notation fv_tyeq := (fv_tyeq F M).
Local Notation fv_tmeq := (fv_tmeq F M).

Lemma fund_W_sum (gs : Sum) phi Gamma A B0 :
  sty phi Gamma A -> sty phi Gamma B0 -> sty phi Gamma (TSum gs A B0).
Proof. exact (sty_sum F M SM gs phi Gamma A B0). Qed.
Lemma fund_T_inl (gs : Sum) phi Gamma A B0 t :
  sty phi Gamma A -> sty phi Gamma B0 -> fv_has phi Gamma t A ->
  fv_has phi Gamma (tinl gs t) (TSum gs A B0).
Proof.
  intros HA HB [Ht _]; split.
  - exact (shas_inl F M SM gs _ _ _ _ _ HA HB Ht).
  - exact (sty_sum F M SM gs _ _ _ _ HA HB).
Qed.
Lemma fund_T_inr (gs : Sum) phi Gamma A B0 t :
  sty phi Gamma A -> sty phi Gamma B0 -> fv_has phi Gamma t B0 ->
  fv_has phi Gamma (tinr gs t) (TSum gs A B0).
Proof.
  intros HA HB [Ht _]; split.
  - exact (shas_inr F M SM gs _ _ _ _ _ HA HB Ht).
  - exact (sty_sum F M SM gs _ _ _ _ HA HB).
Qed.
Lemma fund_T_sumrec (gs : Sum) phi Gamma A B0 C l r s :
  sty phi (TSum gs A B0 :: Gamma) C -> sty phi Gamma A -> sty phi Gamma B0 ->
  fv_has phi (A :: Gamma) l (sumrec_inl_ty gs C) ->
  fv_has phi (B0 :: Gamma) r (sumrec_inr_ty gs C) ->
  fv_has phi Gamma s (TSum gs A B0) ->
  fv_has phi Gamma (sumrec gs C l r s) (ty_subst1 s C).
Proof.
  intros KC HA HB [Hl _] [Hr _] [Hs _]; split.
  - exact (shas_sumrec F M SM gs _ _ _ _ _ _ _ _ KC HA HB Hl Hr Hs).
  - exact (sty_subst1 F M _ _ _ _ _ Hs KC).
Qed.
Lemma fund_TE_sum (gs : Sum) phi Gamma A A' B0 B0' :
  fv_tyeq phi Gamma A A' -> fv_tyeq phi Gamma B0 B0' ->
  fv_tyeq phi Gamma (TSum gs A B0) (TSum gs A' B0').
Proof.
  intros (HA & LA & RA) (HB & LB & RB); split; [exact (steq_sum F M SM gs _ _ _ _ _ _ HA HB) |].
  split; [exact (sty_sum F M SM gs _ _ _ _ LA LB) | exact (sty_sum F M SM gs _ _ _ _ RA RB)].
Qed.
Lemma fund_E_inl (gs : Sum) phi Gamma A B0 t t' :
  sty phi Gamma A -> sty phi Gamma B0 -> fv_tmeq phi Gamma t t' A ->
  fv_tmeq phi Gamma (tinl gs t) (tinl gs t') (TSum gs A B0).
Proof.
  intros HA HB [Ht _]; split.
  - exact (stmeq_inl F M SM gs _ _ _ _ _ _ HA HB Ht).
  - exact (sty_sum F M SM gs _ _ _ _ HA HB).
Qed.
Lemma fund_E_inr (gs : Sum) phi Gamma A B0 t t' :
  sty phi Gamma A -> sty phi Gamma B0 -> fv_tmeq phi Gamma t t' B0 ->
  fv_tmeq phi Gamma (tinr gs t) (tinr gs t') (TSum gs A B0).
Proof.
  intros HA HB [Ht _]; split.
  - exact (stmeq_inr F M SM gs _ _ _ _ _ _ HA HB Ht).
  - exact (sty_sum F M SM gs _ _ _ _ HA HB).
Qed.
Lemma fund_E_sumrec (gs : Sum) phi Gamma A B0 C C' l l' r r' s s' :
  fv_tyeq phi (TSum gs A B0 :: Gamma) C C' -> sty phi Gamma A -> sty phi Gamma B0 ->
  fv_tmeq phi (A :: Gamma) l l' (sumrec_inl_ty gs C) ->
  fv_tmeq phi (B0 :: Gamma) r r' (sumrec_inr_ty gs C) ->
  fv_tmeq phi Gamma s s' (TSum gs A B0) ->
  fv_tmeq phi Gamma (sumrec gs C l r s) (sumrec gs C' l' r' s') (ty_subst1 s C).
Proof.
  intros (HC & KC & _) HA HB [Hl _] [Hr _] [Hs _]; split.
  - exact (stmeq_sumrec F M SM gs _ _ _ _ _ _ _ _ _ _ _ _ HC HA HB Hl Hr Hs).
  - exact (sty_subst1 F M _ _ _ _ _ (stmeq_l F M _ _ _ _ _ Hs) KC).
Qed.
Lemma fund_E_sumrec_inl (gs : Sum) phi Gamma A B0 C l r t :
  sty phi (TSum gs A B0 :: Gamma) C -> sty phi Gamma A -> sty phi Gamma B0 ->
  fv_has phi (A :: Gamma) l (sumrec_inl_ty gs C) ->
  fv_has phi (B0 :: Gamma) r (sumrec_inr_ty gs C) ->
  fv_has phi Gamma t A ->
  fv_tmeq phi Gamma (sumrec gs C l r (tinl gs t)) (tm_subst1 t l) (ty_subst1 (tinl gs t) C).
Proof.
  intros KC HA HB [Hl _] [Hr _] [Ht _]; split.
  - exact (stmeq_sumrec_inl F M SM gs _ _ _ _ _ _ _ _ KC HA HB Hl Hr Ht).
  - exact (sty_subst1 F M _ _ _ _ _ (shas_inl F M SM gs _ _ _ _ _ HA HB Ht) KC).
Qed.
Lemma fund_E_sumrec_inr (gs : Sum) phi Gamma A B0 C l r t :
  sty phi (TSum gs A B0 :: Gamma) C -> sty phi Gamma A -> sty phi Gamma B0 ->
  fv_has phi (A :: Gamma) l (sumrec_inl_ty gs C) ->
  fv_has phi (B0 :: Gamma) r (sumrec_inr_ty gs C) ->
  fv_has phi Gamma t B0 ->
  fv_tmeq phi Gamma (sumrec gs C l r (tinr gs t)) (tm_subst1 t r) (ty_subst1 (tinr gs t) C).
Proof.
  intros KC HA HB [Hl _] [Hr _] [Ht _]; split.
  - exact (stmeq_sumrec_inr F M SM gs _ _ _ _ _ _ _ _ KC HA HB Hl Hr Ht).
  - exact (sty_subst1 F M _ _ _ _ _ (shas_inr F M SM gs _ _ _ _ _ HA HB Ht) KC).
Qed.
End SumFund.

End IndexFundSum.
