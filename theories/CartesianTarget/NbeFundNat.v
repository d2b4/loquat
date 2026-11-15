(** The cases of C5's fundamental lemma at the terms of the natural
    numbers, the empty type and unit: the motive (NbeFundMotive.v) of
    the typings of [tzero], [tsucc], [natrec], [emptyrec] and [tstar],
    of the congruences of the successor and of the two eliminators, of
    [natrec]'s computation rules ([E_natrec_zero], [E_natrec_succ]),
    of unit's η rule and of composition at [nat] ([E_com_zero],
    [E_com_succ]), from the motives of the premises. The typings of a
    successor and of a [natrec] keep their premises in the motive
    ([cnat_coh]), which the computation rules read, since they premise
    only the [natrec]'s typing. The semantic rules are NbeSemNat.v's,
    NbeSemNatrec.v's, NbeSemNatrecComp.v's, NbeSemEmptyrec.v's and
    NbeSemComNat.v's. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeFundamental.v
    (CartesianUniverses) at its cases for booleans, and its
    NbeFundS1.v at the motive of an eliminator whose computation rules
    premise only its typing. The rules are those of Typing.v, read in
    the completeness model (NbeSemJudg.v).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeFundSumId.
From Loquat.CartesianTarget Require Import NbeSemNat NbeSemNatrec NbeSemNatrecComp NbeSemEmptyrec
  NbeSemComNat DimStability.
Import ListNotations.

(** The premises a typing of a successor or of a [natrec] keeps. *)
Notation cv_typing_nat H := (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))).

(** * Typings *)

Lemma cfund_zero phi Gamma : cvctx phi Gamma -> cv_typing phi Gamma tzero TNat.
Proof.
  intros HG; ctyping; [intros zeta; exact (csem_zero _ _ (cvctx_csem _ _ HG zeta)) |].
  exact (cv_ty_nat _ _ (cvctx_csem _ _ HG)).
Qed.

Lemma cfund_star phi Gamma : cvctx phi Gamma -> cv_typing phi Gamma tstar TUnit.
Proof.
  intros HG; ctyping; [intros zeta; exact (csem_star _ _ (cvctx_csem _ _ HG zeta)) |].
  exact (cv_ty_unit _ _ (cvctx_csem _ _ HG)).
Qed.

(** A typing that is neither a split, a composition, an eliminator of
    the circle nor a code, with [cnat_coh]. *)
Lemma cv_typing_nat_intro phi Gamma t A : cv_has phi Gamma t A -> cv_ty phi Gamma A ->
  (forall a t1 b u, t <> tsplit a t1 b u) -> (forall B r r' a t1 b, t <> com B r r' a t1 b) ->
  (forall C b l x, t <> s1ind C b l x) -> ccode_coh phi Gamma t -> cnat_coh phi Gamma t ->
  cv_typing phi Gamma t A.
Proof.
  intros H HA Hs Hc Hi Hd Hn.
  split; [exact H | split; [| split; [| split; [| exact (Logic.conj Hd (Logic.conj Hn HA))]]]].
  - intros a t1 b u E; destruct (Hs _ _ _ _ E).
  - intros B r r' a t1 b E; destruct (Hc _ _ _ _ _ _ E).
  - intros C b l x E; destruct (Hi _ _ _ _ E).
Qed.

Ltac cnat_typing := apply cv_typing_nat_intro; [| | intros * E; discriminate E .. | ccode_none |].

Lemma cfund_succ phi Gamma u : cv_typing phi Gamma u TNat -> cv_typing phi Gamma (tsucc u) TNat.
Proof.
  intros Hu; cnat_typing; [intros zeta; exact (csem_succ _ _ _ _ (proj1 Hu zeta)) | exact (cv_typing_ty Hu) |].
  split; [intros n E; injection E as <-; exact (proj1 Hu) | intros * E; discriminate E].
Qed.

Lemma cfund_natrec phi Gamma C z s n : cv_ty phi (TNat :: Gamma) C ->
  cv_typing phi Gamma z (ty_subst1 tzero C) -> cv_typing phi (C :: TNat :: Gamma) s (natrec_step_ty C) ->
  cv_typing phi Gamma n TNat -> cv_typing phi Gamma (natrec C z s n) (ty_subst1 n C).
Proof.
  intros KC Hz Hs Hn.
  assert (H : cv_has phi Gamma (natrec C z s n) (ty_subst1 n C)) by csem csem_natrec.
  cnat_typing; [exact H | exact (cv_ty_subst1 _ _ _ _ _ (proj1 Hn) KC) |].
  split; [intros * E; discriminate E |].
  intros C1 z1 s1 n1 E; injection E as <- <- <- <-.
  exact (Logic.conj KC (Logic.conj (proj1 Hz) (Logic.conj (proj1 Hs) (Logic.conj (proj1 Hn)
    (proj1 (cv_typing_nat Hn)))))).
Qed.

Lemma cfund_emptyrec phi Gamma C e : cv_ty phi (TEmpty :: Gamma) C -> cv_typing phi Gamma e TEmpty ->
  cv_typing phi Gamma (emptyrec C e) (ty_subst1 e C).
Proof.
  intros KC He; pose proof (cv_ty_subst1 _ _ _ _ _ (proj1 He) KC) as K; ctyping; [| exact K].
  clear K; pose proof (cv_tyeq_refl _ _ _ KC) as HC; clear KC; csem csem_emptyrec.
Qed.

(** * Congruences *)

Lemma cfund_succ_cong phi Gamma u u' : cv_tmeq phi Gamma u u' TNat ->
  cv_tmeq phi Gamma (tsucc u) (tsucc u') TNat.
Proof. intros Hu; split; [csem csem_succ | exact (proj2 Hu)]. Qed.

Lemma cfund_natrec_cong phi Gamma C C' z z' s s' n n' : cv_ty phi (TNat :: Gamma) C ->
  cv_tyeq phi (TNat :: Gamma) C C' -> cv_tmeq phi Gamma z z' (ty_subst1 tzero C) ->
  cv_tmeq phi (C :: TNat :: Gamma) s s' (natrec_step_ty C) -> cv_tmeq phi Gamma n n' TNat ->
  cv_tmeq phi Gamma (natrec C z s n) (natrec C' z' s' n') (ty_subst1 n C).
Proof.
  intros KC HC Hz Hs Hn; split; [| exact (cv_ty_subst1 _ _ _ _ _ (cv_eq_l _ _ _ _ _ (proj1 Hn)) KC)].
  clear KC; csem csem_natrec.
Qed.

Lemma cfund_emptyrec_cong phi Gamma C C' e e' : cv_tyeq phi (TEmpty :: Gamma) C C' ->
  cv_tmeq phi Gamma e e' TEmpty -> cv_tmeq phi Gamma (emptyrec C e) (emptyrec C' e') (ty_subst1 e C).
Proof.
  intros HC He; split; [| exact (cv_ty_subst1 _ _ _ _ _ (cv_eq_l _ _ _ _ _ (proj1 He)) (proj1 (proj2 (proj2 HC))))].
  csem csem_emptyrec.
Qed.

(** * Computation rules *)

Lemma cfund_natrec_zero phi Gamma C z s :
  cv_typing phi Gamma (natrec C z s tzero) (ty_subst1 tzero C) ->
  cv_tmeq phi Gamma (natrec C z s tzero) z (ty_subst1 tzero C).
Proof.
  intros H; destruct (proj2 (cv_typing_nat H) _ _ _ _ eq_refl) as (_ & Hz & _).
  split; [| exact (cv_typing_ty H)]; clear H; csem csem_natrec_zero.
Qed.

Lemma cfund_natrec_succ phi Gamma C z s n :
  cv_typing phi Gamma (natrec C z s (tsucc n)) (ty_subst1 (tsucc n) C) ->
  cv_tmeq phi Gamma (natrec C z s (tsucc n)) (tm_subst (scons (natrec C z s n) (scons n var)) s)
    (ty_subst1 (tsucc n) C).
Proof.
  intros H; destruct (proj2 (cv_typing_nat H) _ _ _ _ eq_refl) as (KC & Hz & Hs & _ & Hp).
  pose proof (Hp n eq_refl) as Hn; clear Hp.
  split; [| exact (cv_typing_ty H)]; clear H; csem csem_natrec_succ.
Qed.

Lemma cfund_unit_eta phi Gamma t : cv_typing phi Gamma t TUnit -> cv_tmeq phi Gamma t tstar TUnit.
Proof. intros H; split; [csem csem_unit_eta | exact (cv_typing_ty H)]. Qed.

(** * Composition at the natural numbers *)

Lemma cfund_com_zero phi Gamma r r' a t b :
  cv_typing phi Gamma (com TNat r r' a t b) TNat ->
  cv_tmeq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tzero TNat -> cv_tmeq phi Gamma b tzero TNat ->
  cv_tmeq phi Gamma (com TNat r r' a t b) tzero TNat.
Proof.
  intros (_ & _ & Hcoh & _ & _ & _ & KC) Ht0 Hb0.
  destruct (Hcoh _ _ _ _ _ _ eq_refl) as (_ & Ht & Hb & Htb); split; [| exact KC].
  clear Hcoh KC; csem csem_com_zero.
Qed.

Lemma cfund_com_succ phi Gamma r r' a t b t' b' :
  cv_typing phi Gamma (com TNat r r' a t b) TNat -> cv_typing phi Gamma (com TNat r r' a t' b') TNat ->
  cv_tmeq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tsucc t') TNat ->
  cv_tmeq phi Gamma b (tsucc b') TNat ->
  cv_tmeq phi Gamma (com TNat r r' a t b) (tsucc (com TNat r r' a t' b')) TNat.
Proof.
  intros (_ & _ & Hcoh & _ & _ & _ & KC) (_ & _ & Hcoh' & _) Hts Hbs.
  destruct (Hcoh _ _ _ _ _ _ eq_refl) as (_ & Ht & Hb & Htb).
  destruct (Hcoh' _ _ _ _ _ _ eq_refl) as (_ & Ht' & Hb' & Htb'); split; [| exact KC].
  clear Hcoh Hcoh' KC; csem csem_com_succ.
Qed.

(** * Examples *)

(** At the empty context, [natrec] at zero equals its base in the
    model, at every substitution of dimensions. *)
Example cfund_natrec_zero_closed C z s :
  cv_typing [] [] (natrec C z s tzero) (ty_subst1 tzero C) ->
  cv_eq [] [] (natrec C z s tzero) z (ty_subst1 tzero C).
Proof. intros H; exact (proj1 (cfund_natrec_zero _ _ _ _ _ H)). Qed.
