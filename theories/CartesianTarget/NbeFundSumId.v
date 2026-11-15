(** The cases of C5's fundamental lemma at the types C5 adds to C4's:
    the natural numbers, the empty type, unit, sums and identity types.
    For each, the motive (NbeFundMotive.v) of its formation, of the
    equality of two such types, of its code's typing and equality, of
    the equality of its code's decoding with it ([TE_El_nat] to
    [TE_El_id]) and of the lift of its code ([E_lift_nat] to
    [E_lift_id]), from the motives of the premises. A code's typing
    keeps the parts of a sum's or an identity type's code in its motive
    ([ccode_coh]), which the equality of its decoding reads, as
    NbeFundEl.v's equalities at the other formers do. The semantic
    rules are NbeSemNat.v's, NbeSemSum.v's, NbeSemId.v's,
    NbeSemCodesSum.v's and NbeSemCodesId.v's, and the Kan clauses
    NbeKanCon.v's, NbeKanCodeSumId.v's, NbeKanCodeLift.v's and
    NbeKanLineCong.v's. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeFundCodes.v, NbeFundEl.v,
    NbeFundLift.v and NbeFundTyEq.v (CartesianUniverses) at their
    cases for booleans and Π types. The rules are those of Typing.v,
    read in the completeness model (NbeSemJudg.v).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeFundEl NbeFundLift.
From Loquat.CartesianTarget Require Import NbeSemNat NbeSemSum NbeSemId NbeSemCodesSum NbeSemCodesId
  NbeKanCon NbeKanCodeSumId NbeKanCodeLift NbeKanLineCong DimStability.
Import ListNotations.

(** * Formation *)

Lemma cv_ty_nat phi Gamma : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  cv_ty phi Gamma TNat.
Proof. intros H; split; [split; [intros zeta; exact (csem_nat _ _ (H zeta)) | exact I] | exact I]. Qed.

Lemma cv_ty_empty phi Gamma : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  cv_ty phi Gamma TEmpty.
Proof. intros H; split; [split; [intros zeta; exact (csem_empty _ _ (H zeta)) | exact I] | exact I]. Qed.

Lemma cv_ty_unit phi Gamma : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  cv_ty phi Gamma TUnit.
Proof. intros H; split; [split; [intros zeta; exact (csem_unit _ _ (H zeta)) | exact I] | exact I]. Qed.

Lemma cv_ty_sum phi Gamma A B : cv_ty phi Gamma A -> cv_ty phi Gamma B -> cv_ty phi Gamma (TSum A B).
Proof.
  intros (KA & CA) (KB & CB); split; [split; [| exact (Logic.conj KA KB)] | exact (Logic.conj CA CB)].
  intros zeta; exact (csem_ty_sum _ _ _ _ _ _ (ckv_csv _ _ _ _ KA zeta) (ckv_csv _ _ _ _ KB zeta)).
Qed.

Lemma cv_ty_id phi Gamma A a0 a1 : cv_ty phi Gamma A -> cv_has phi Gamma a0 A -> cv_has phi Gamma a1 A ->
  cv_ty phi Gamma (TId A a0 a1).
Proof.
  intros (KA & CA) H0 H1; split; [split; [| exact KA] | exact CA].
  intros zeta; exact (csem_ty_id _ _ _ _ _ _ _ _ (ckv_csv _ _ _ _ KA zeta) (H0 zeta) (H1 zeta)).
Qed.

(** * Equalities of types *)

Lemma cv_tyeq_sum phi Gamma A A' B B' : cv_tyeq phi Gamma A A' -> cv_tyeq phi Gamma B B' ->
  cv_tyeq phi Gamma (TSum A B) (TSum A' B').
Proof.
  intros (HA & KA & LA & RA) (HB & KB & LB & RB).
  split; [intros zeta; exact (csem_ty_sum _ _ _ _ _ _ (HA zeta) (HB zeta)) |].
  split; [exact (ckanv_sum _ _ _ _ _ _ HA KA KB (ckanv_of_ckv _ _ _ _ (proj1 LA))
    (ckanv_of_ckv _ _ _ _ (proj1 LB))) |].
  exact (Logic.conj (cv_ty_sum _ _ _ _ LA LB) (cv_ty_sum _ _ _ _ RA RB)).
Qed.

Lemma cv_tyeq_id phi Gamma A A' a0 a0' a1 a1' : cv_tyeq phi Gamma A A' ->
  cv_eq phi Gamma a0 a0' A -> cv_eq phi Gamma a1 a1' A ->
  cv_tyeq phi Gamma (TId A a0 a1) (TId A' a0' a1').
Proof.
  intros (HA & KA & LA & RA) H0 H1.
  split; [intros zeta; exact (csem_ty_id _ _ _ _ _ _ _ _ (HA zeta) (H0 zeta) (H1 zeta)) |].
  split; [exact (ckanv_id _ _ _ _ _ _ _ _ HA KA (ckanv_of_ckv _ _ _ _ (proj1 LA))) |].
  split; [exact (cv_ty_id _ _ _ _ _ LA (cv_eq_l _ _ _ _ _ H0) (cv_eq_l _ _ _ _ _ H1)) |].
  apply (cv_ty_id _ _ _ _ _ RA); intros zeta;
    [ exact (csem_tm_conv _ _ _ _ _ _ (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ H0) zeta) (HA zeta))
    | exact (csem_tm_conv _ _ _ _ _ _ (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ H1) zeta) (HA zeta)) ].
Qed.

(** * Codes *)

Lemma cfund_cnat phi Gamma l : cvctx phi Gamma -> cv_typing phi Gamma (cnat l) (TU l).
Proof.
  intros HG; ccode_typing; [| exact (cv_ty_univ_of _ _ _ HG) | ccode_none ].
  intros zeta; exact (csem_cnat _ _ _ (cvctx_csem _ _ HG zeta) (csem_kan_cnat _ _ _)).
Qed.

Lemma cfund_cempty phi Gamma l : cvctx phi Gamma -> cv_typing phi Gamma (cempty l) (TU l).
Proof.
  intros HG; ccode_typing; [| exact (cv_ty_univ_of _ _ _ HG) | ccode_none ].
  intros zeta; exact (csem_cempty _ _ _ (cvctx_csem _ _ HG zeta) (csem_kan_cempty _ _ _)).
Qed.

Lemma cfund_cunit phi Gamma l : cvctx phi Gamma -> cv_typing phi Gamma (cunit l) (TU l).
Proof.
  intros HG; ccode_typing; [| exact (cv_ty_univ_of _ _ _ HG) | ccode_none ].
  intros zeta; exact (csem_cunit _ _ _ (cvctx_csem _ _ HG zeta) (csem_kan_cunit _ _ _)).
Qed.

Lemma cv_eq_csum phi Gamma l a a' b b' : cv_eq phi Gamma a a' (TU l) -> cv_eq phi Gamma b b' (TU l) ->
  cv_eq phi Gamma (csum a b) (csum a' b') (TU l).
Proof.
  intros Ha Hb zeta; apply csem_csum; [exact (Ha zeta) | exact (Hb zeta) |
    exact (csem_kan_csum _ _ _ _ _ (cv_eq_l _ _ _ _ _ Ha zeta) (cv_eq_l _ _ _ _ _ Hb zeta)) |
    exact (csem_kan_csum _ _ _ _ _ (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Ha) zeta)
      (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Hb) zeta))].
Qed.

Lemma cv_eq_cid phi Gamma l a a' a0 a0' a1 a1' : cv_eq phi Gamma a a' (TU l) ->
  cv_eq phi Gamma a0 a0' (TEl a) -> cv_eq phi Gamma a1 a1' (TEl a) ->
  cv_eq phi Gamma (cid a a0 a1) (cid a' a0' a1') (TU l).
Proof.
  intros Ha H0 H1 zeta; apply csem_cid; [exact (Ha zeta) | exact (H0 zeta) | exact (H1 zeta) |
    exact (csem_kan_cid _ _ _ _ _ _ (cv_eq_l _ _ _ _ _ Ha zeta)) |
    exact (csem_kan_cid _ _ _ _ _ _ (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Ha) zeta))].
Qed.

Lemma cfund_csum phi Gamma l a b : cv_typing phi Gamma a (TU l) -> cv_typing phi Gamma b (TU l) ->
  cv_typing phi Gamma (csum a b) (TU l).
Proof.
  intros Ha Hb; ccode_typing; [exact (cv_eq_csum _ _ _ _ _ _ _ (proj1 Ha) (proj1 Hb)) | exact (cv_has_ctx _ _ _ _ (proj1 Ha)) |].
  split; [intros * [E | E]; discriminate E |].
  split; [intros * E; discriminate E | split; [intros * E; discriminate E | split; [| ccode_rest]]].
  intros a1 b1 E; injection E as <- <-; exists l; exact (Logic.conj (proj1 Ha) (proj1 Hb)).
Qed.

Lemma cfund_cid phi Gamma l a a0 a1 : cv_typing phi Gamma a (TU l) -> cv_typing phi Gamma a0 (TEl a) ->
  cv_typing phi Gamma a1 (TEl a) -> cv_typing phi Gamma (cid a a0 a1) (TU l).
Proof.
  intros Ha H0 H1; ccode_typing;
    [exact (cv_eq_cid _ _ _ _ _ _ _ _ _ (proj1 Ha) (proj1 H0) (proj1 H1)) | exact (cv_has_ctx _ _ _ _ (proj1 Ha)) |].
  split; [intros * [E | E]; discriminate E |].
  split; [intros * E; discriminate E | split; [intros * E; discriminate E | split; [intros * E; discriminate E |]]].
  intros a2 b0 b1 E; injection E as <- <- <-; exists l.
  exact (Logic.conj (proj1 Ha) (Logic.conj (proj1 H0) (proj1 H1))).
Qed.

(** * Equalities of a decoding of a code with its type *)

Lemma cv_tyeq_el_nat phi Gamma l : cvctx phi Gamma -> cv_tyeq phi Gamma (TEl (cnat l)) TNat.
Proof.
  intros HG; apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 (cfund_cnat _ _ _ HG)) | |
    exact (cv_ty_nat _ _ (cvctx_csem _ _ HG))].
  intros zeta; exact (csem_el_nat _ _ _ (cvctx_csem _ _ HG zeta)).
Qed.

Lemma cv_tyeq_el_empty phi Gamma l : cvctx phi Gamma -> cv_tyeq phi Gamma (TEl (cempty l)) TEmpty.
Proof.
  intros HG; apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 (cfund_cempty _ _ _ HG)) | |
    exact (cv_ty_empty _ _ (cvctx_csem _ _ HG))].
  intros zeta; exact (csem_el_empty _ _ _ (cvctx_csem _ _ HG zeta)).
Qed.

Lemma cv_tyeq_el_unit phi Gamma l : cvctx phi Gamma -> cv_tyeq phi Gamma (TEl (cunit l)) TUnit.
Proof.
  intros HG; apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 (cfund_cunit _ _ _ HG)) | |
    exact (cv_ty_unit _ _ (cvctx_csem _ _ HG))].
  intros zeta; exact (csem_el_unit _ _ _ (cvctx_csem _ _ HG zeta)).
Qed.

(** The parts of a sum's or an identity type's code, from its typing. *)
Notation ccode_coh_sum H := (proj1 (proj2 (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 H))))))))).
Notation ccode_coh_id H := (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 H))))))))).

Lemma cv_tyeq_el_sum phi Gamma l a b : cv_typing phi Gamma (csum a b) (TU l) ->
  cv_tyeq phi Gamma (TEl (csum a b)) (TSum (TEl a) (TEl b)).
Proof.
  intros H; destruct (ccode_coh_sum H a b eq_refl) as (j & Ha & Hb).
  apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 H) | |].
  - intros zeta; exact (csem_el_sum _ _ _ _ _ (proj1 H zeta)).
  - exact (cv_ty_sum _ _ _ _ (cv_ty_el_has _ _ _ _ Ha) (cv_ty_el_has _ _ _ _ Hb)).
Qed.

Lemma cv_tyeq_el_id phi Gamma l a a0 a1 : cv_typing phi Gamma (cid a a0 a1) (TU l) ->
  cv_tyeq phi Gamma (TEl (cid a a0 a1)) (TId (TEl a) a0 a1).
Proof.
  intros H; destruct (ccode_coh_id H a a0 a1 eq_refl) as (j & Ha & H0 & H1).
  apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 H) | |].
  - intros zeta; exact (csem_el_id _ _ _ _ _ _ (proj1 H zeta)).
  - exact (cv_ty_id _ _ _ _ _ (cv_ty_el_has _ _ _ _ Ha) H0 H1).
Qed.

(** * The lift of a code *)

Lemma cv_tmeq_lift_nat phi Gamma l : cvctx phi Gamma ->
  cv_tmeq phi Gamma (clift (cnat l)) (cnat (S l)) (TU (S l)).
Proof.
  intros HG; split; [| exact (cv_ty_univ_of _ _ _ HG)].
  intros zeta; exact (csem_lift_nat _ _ _ (cvctx_csem _ _ HG zeta) (csem_kan_cnat _ _ _)).
Qed.

Lemma cv_tmeq_lift_empty phi Gamma l : cvctx phi Gamma ->
  cv_tmeq phi Gamma (clift (cempty l)) (cempty (S l)) (TU (S l)).
Proof.
  intros HG; split; [| exact (cv_ty_univ_of _ _ _ HG)].
  intros zeta; exact (csem_lift_empty _ _ _ (cvctx_csem _ _ HG zeta) (csem_kan_cempty _ _ _)).
Qed.

Lemma cv_tmeq_lift_unit phi Gamma l : cvctx phi Gamma ->
  cv_tmeq phi Gamma (clift (cunit l)) (cunit (S l)) (TU (S l)).
Proof.
  intros HG; split; [| exact (cv_ty_univ_of _ _ _ HG)].
  intros zeta; exact (csem_lift_unit _ _ _ (cvctx_csem _ _ HG zeta) (csem_kan_cunit _ _ _)).
Qed.

Lemma cv_tmeq_lift_sum phi Gamma l a b : cv_typing phi Gamma a (TU l) -> cv_typing phi Gamma b (TU l) ->
  cv_tmeq phi Gamma (clift (csum a b)) (csum (clift a) (clift b)) (TU (S l)).
Proof.
  intros (Ha & _) (Hb & _); split; [| apply cv_ty_univ; intros zeta; exact (proj1 (proj1 (Ha zeta)))].
  intros zeta; apply csem_lift_sum; [exact (Ha zeta) | exact (Hb zeta) |
    exact (csem_kan_csum _ _ _ _ _ (Ha zeta) (Hb zeta)) |].
  exact (csem_kan_clift _ _ _ _ (cv_eq_csum _ _ _ _ _ _ _ Ha Hb zeta)).
Qed.

Lemma cv_tmeq_lift_id phi Gamma l a a0 a1 : cv_typing phi Gamma a (TU l) -> cv_typing phi Gamma a0 (TEl a) ->
  cv_typing phi Gamma a1 (TEl a) ->
  cv_tmeq phi Gamma (clift (cid a a0 a1)) (cid (clift a) a0 a1) (TU (S l)).
Proof.
  intros (Ha & _) (H0 & _) (H1 & _); split; [| apply cv_ty_univ; intros zeta; exact (proj1 (proj1 (Ha zeta)))].
  intros zeta; apply csem_lift_id; [exact (Ha zeta) | exact (H0 zeta) | exact (H1 zeta) |
    exact (csem_kan_cid _ _ _ _ _ _ (Ha zeta)) |].
  exact (csem_kan_clift _ _ _ _ (cv_eq_cid _ _ _ _ _ _ _ _ _ Ha H0 H1 zeta)).
Qed.
