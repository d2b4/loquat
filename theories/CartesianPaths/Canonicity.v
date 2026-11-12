(** Canonicity for C1b, after Huber: a term of [bool] judged without
    cofibrations and without variables of terms, in any dimensions,
    equals exactly one of [true] and [false].

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Corollary 4.21 (Canonicity, p. 29),
    stated for [N] and its numerals, here with [bool] for [N]: the
    term is computable by the fundamental lemma (the paper's Soundness,
    Theorem 4.3, p. 17; here Fundamental.v), and a computable boolean
    equals a constant; the constant is unique since [true] and [false]
    are not equal (Consistency.v). Departure: the paper's context of
    dimension names [i1 : I, ..., ik : I] is implicit, as the free
    dimension variables of the term; the identity is the instance that
    satisfies the empty list of cofibrations. As the paper's
    Corollary 4.22 (p. 29), canonicity shows that there is no path
    from [true] to [false].

    System: CartesianPaths. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Fundamental.
Import ListNotations.

(** A closed term is computable at its type. *)
Corollary computable_closed t A : has_ty [] [] t A -> computable A t.
Proof.
  intros H; pose proof (proj1 (proj2 (proj2 fundamental)) _ _ _ _ H eq_refl dvar
    ltac:(intros c [])) as Hc.
  now rewrite ty_dsubst_id, tm_dsubst_id in Hc.
Qed.

(** The paper's Corollary 4.21. *)
Theorem canonicity u :
  has_ty [] [] u TBool -> exists! c, is_bool c /\ tm_eq [] [] u c TBool.
Proof.
  intros H; destruct (computable_closed _ _ H) as (c & Hc & Huc).
  exists c; split; [now split |].
  intros c' (Hc' & Huc'); apply bool_const_unique; [exact Hc | exact Hc' |].
  exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Huc) Huc').
Qed.

Corollary canonicity_disj u :
  has_ty [] [] u TBool ->
  tm_eq [] [] u ttrue TBool \/ tm_eq [] [] u tfalse TBool.
Proof. intros H; exact (computable_bool_canon _ (computable_closed _ _ H)). Qed.

(** The proof of the paper's Corollary 4.22, which shows that
    [Path N 0 1] has no inhabitant, here with [bool] for [N], which
    C1b's model cannot show: there is no path from [true] to [false]. Its
    application at a dimension variable equals one constant, and at [0]
    and at [1] it equals [true] and [false]. *)
Corollary no_path_true_false p : ~ has_ty [] [] p (TPath TBool ttrue tfalse).
Proof.
  intros H.
  destruct (computable_closed _ _ (T_papp _ _ _ _ _ _ (dvar 0) H)) as (c & Hc & Hpc).
  assert (Hend : forall e, tm_eq [] [] (papp (tm_dsubst (dscons e dvar) p) e) c TBool)
    by (intros e; destruct Hc as [-> | ->]; exact (tm_eq_nil_dsubst (dscons e dvar) _ _ _ Hpc)).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H (dscons d0 dvar)) as H0.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H (dscons d1 dvar)) as H1.
  apply consistency.
  apply (E_trans _ _ _ (papp (tm_dsubst (dscons d0 dvar) p) d0));
    [apply E_sym, (E_papp0 _ _ TBool ttrue tfalse), H0 |].
  apply (E_trans _ _ _ c); [apply Hend | apply E_sym].
  apply (E_trans _ _ _ (papp (tm_dsubst (dscons d1 dvar) p) d1));
    [apply E_sym, (E_papp1 _ _ TBool ttrue tfalse), H1 | apply Hend].
Qed.

(** * Examples *)

(** Transport of [true] along the constant line of [bool], from [0] to
    a dimension variable, equals exactly one constant. *)
Example canonicity_coe :
  exists! c, is_bool c /\
    tm_eq [] [] (com TBool d0 (dvar 0) cbot abort ttrue) c TBool.
Proof.
  apply canonicity; change TBool with (ty_dsubst1 (dvar 0) TBool) at 2.
  assert (Hbot : entails [cshift cbot] cbot) by (apply Entailment.E_hyp; now left).
  apply T_com.
  - apply W_bool, C_nil.
  - apply T_abort; [exact Hbot | apply W_bool, C_nil].
  - apply T_true, C_nil.
  - change (tm_eq [cbot] [] abort ttrue TBool).
    apply E_sym, E_absurd; [apply Entailment.E_hyp; now left | apply T_true, C_nil].
Qed.
