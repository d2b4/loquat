(** Canonicity for C1c, after Huber: a term of [bool] judged without
    cofibrations and without variables of terms, in any dimensions,
    equals exactly one of [true] and [false]; and there is no path from
    [true] to [false].

    Source: Written here, following C1b's Canonicity.v
    (CartesianPaths), whose statements this file restates for C1c, and
    through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Corollary 4.21 (Canonicity, p. 29) and the proof of
    Corollary 4.22 (Consistency, p. 29), which shows that [Path N 0 1]
    has no inhabitant, here with [bool] for [N]: the term is computable by the fundamental lemma (the
    paper's Soundness, Theorem 4.3, p. 17; here ClosedFundamental.v),
    and a computable boolean equals a constant, unique since [true] and
    [false] are not equal (Consistency.v). Departure, as in C1b: the
    paper's context of dimension names is implicit, as the free
    dimension variables of the term.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ClosedFundamental,
    CartesianPiSigma.DimStability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ClosedFundamental.
From Loquat.CartesianPiSigma Require Import DimStability.
Import ListNotations.

(** The paper's Corollary 4.21. *)
Theorem canonicity u :
  has_ty [] [] u TBool -> exists! c, is_bool c /\ tm_eq [] [] u c TBool.
Proof.
  intros H; destruct (proj2 (ccomp_closed _ _ H)) as [_ (c & Hc & Huc)].
  exists c; split; [now split |].
  intros c' (Hc' & Huc'); apply bool_const_unique; [exact Hc | exact Hc' |].
  exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Huc) Huc').
Qed.

Corollary canonicity_disj u :
  has_ty [] [] u TBool ->
  tm_eq [] [] u ttrue TBool \/ tm_eq [] [] u tfalse TBool.
Proof.
  intros H; destruct (proj2 (ccomp_closed _ _ H)) as [_ (c & [-> | ->] & Huc)]; auto.
Qed.

(** The argument of the paper's Corollary 4.22: there is no path from
    [true] to [false]. Its application at a dimension variable equals one
    constant, and at [0] and at [1] it equals [true] and [false]. *)
Corollary no_path_true_false p : ~ has_ty [] [] p (TPath TBool ttrue tfalse).
Proof.
  intros H.
  destruct (proj2 (ccomp_closed _ _ (T_papp _ _ _ _ _ _ (dvar 0) H))) as [_ (c & Hc & Hpc)].
  assert (Hend : forall e, tm_eq [] [] (papp (tm_dsubst (dscons e dvar) p) e) c TBool)
    by (intros e; destruct Hc as [-> | ->]; exact (tm_eq_dsubst (dscons e dvar) _ _ _ _ Hpc)).
  pose proof (has_ty_dsubst (dscons d0 dvar) _ _ _ H) as H0.
  pose proof (has_ty_dsubst (dscons d1 dvar) _ _ _ H) as H1.
  apply consistency.
  apply (E_trans _ _ _ (papp (tm_dsubst (dscons d0 dvar) p) d0));
    [apply E_sym, (E_papp0 _ _ TBool ttrue tfalse), H0 |].
  apply (E_trans _ _ _ c); [apply Hend | apply E_sym].
  apply (E_trans _ _ _ (papp (tm_dsubst (dscons d1 dvar) p) d1));
    [apply E_sym, (E_papp1 _ _ TBool ttrue tfalse), H1 | apply Hend].
Qed.

(** * Examples *)

(** The identity function of [bool] applied to [true] equals exactly
    one constant. *)
Example canonicity_app :
  exists! c, is_bool c /\ tm_eq [] [] (app (lam (var 0)) ttrue) c TBool.
Proof.
  assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
  apply canonicity; change TBool with (ty_subst1 ttrue TBool).
  apply (T_app _ _ TBool); [| apply T_true, C_nil].
  apply T_lam; [apply W_bool, C_nil | apply T_var; [exact HG | exact (in_here [] TBool)]].
Qed.
