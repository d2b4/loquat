(** Consistency and canonicity for C1b-SNe: [true] and [false] are not
    judgmentally equal, and a closed term of [bool] equals exactly one
    of them; so there is no closed path from [true] to [false].

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Corollaries 4.21 (Canonicity) and 4.22
    (Consistency, proved as the absence of a path from [0] to [1]),
    p. 29, stated for [N] and its numerals, here with [bool] for [N],
    as CartesianPaths.Canonicity (C1b) does. Departures from
    C1b's route:
    - Consistency comes from the completeness of evaluation
      (Completeness.v): equal terms have equal normal forms, and the
      normal forms of [true] and [false] are themselves. C1b proves it
      by a model over two points.
    - Canonicity comes from normalization (Normalization.v): a closed
      term of [bool] equals a normal form, and no neutral form is typed
      in the empty context. C1b reads it off the computability
      predicates. As in C1b, the term may have free dimension
      variables.

    System: CartesianPaths_SNe. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths_SNe Require Export Decision.
Import ListNotations.

(** * Consistency *)

Theorem consistency : ~ tm_eq [] ttrue tfalse TBool.
Proof.
  intros H; apply completeness in H; discriminate H.
Qed.

(** * Canonicity *)

(** No neutral form is well-shaped without variables. *)
Lemma ne_closed e : ne e -> forall s, ~ wsh [] e s.
Proof.
  induction 1; intros s' Hw; inversion Hw; subst.
  - match goal with H : nth_error [] _ = Some _ |- _ => destruct n; discriminate H end.
  - eapply IHne; eassumption.
  - eapply IHne; eassumption.
Qed.

(** A closed boolean equals a constant. *)
Lemma bool_closed u :
  has_ty [] u TBool -> exists c, (c = ttrue \/ c = tfalse) /\ tm_eq [] u c TBool.
Proof.
  intros H; destruct (normalization _ _ _ H) as (v & Hv & Huv).
  exists v; split; [| assumption].
  inversion Hv; subst; auto.
  exfalso; apply (ne_closed v ltac:(assumption) SBool).
  exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 judg_wsh))) _ _ _ _ Huv))).
Qed.

Theorem canonicity u :
  has_ty [] u TBool -> exists! c, (c = ttrue \/ c = tfalse) /\ tm_eq [] u c TBool.
Proof.
  intros H; destruct (bool_closed _ H) as (c & Hc & Huc).
  exists c; split; [now split |].
  intros c' [Hc' Huc']; assert (E : tm_eq [] c c' TBool) by eauto using E_trans, E_sym.
  destruct Hc as [-> | ->], Hc' as [-> | ->]; auto; exfalso;
    apply consistency; auto using E_sym.
Qed.

(** The proof of Huber's Corollary 4.22 (Consistency), which shows
    that [Path N 0 1] has no inhabitant, here with [bool] for [N]: there
    is no closed path from [true] to [false]. Its
    application at a dimension variable equals one constant, and at [0]
    and at [1] it equals [true] and [false]. *)
Corollary no_path_true_false p : ~ has_ty [] p (TPath TBool ttrue tfalse).
Proof.
  intros H.
  destruct (bool_closed _ (T_papp _ _ _ _ _ (dvar 0) H)) as (c & Hc & Hpc).
  assert (Hend : forall e, tm_eq [] (papp (tm_dsubst (dscons e dvar) p) e) c TBool)
    by (intros e; destruct Hc as [-> | ->]; exact (tm_eq_dsubst (dscons e dvar) _ _ _ _ Hpc)).
  pose proof (has_ty_dsubst (dscons d0 dvar) _ _ _ H) as H0.
  pose proof (has_ty_dsubst (dscons d1 dvar) _ _ _ H) as H1.
  apply consistency.
  apply (E_trans _ _ (papp (tm_dsubst (dscons d0 dvar) p) d0));
    [apply E_sym, (E_papp0 _ TBool ttrue tfalse), H0 |].
  apply (E_trans _ _ c); [apply Hend | apply E_sym].
  apply (E_trans _ _ (papp (tm_dsubst (dscons d1 dvar) p) d1));
    [apply E_sym, (E_papp1 _ TBool ttrue tfalse), H1 | apply Hend].
Qed.

(** * Examples *)

(** [(Λx. if true then false else true) i] equals exactly one constant,
    for a dimension variable [i]. *)
Example canonicity_papp :
  exists! c, (c = ttrue \/ c = tfalse) /\
    tm_eq [] (papp (plam (tif (ty_ren S TBool) ttrue tfalse ttrue)) (dvar 0)) c TBool.
Proof.
  apply canonicity.
  assert (Hif : has_ty [] (tif (ty_ren S TBool) ttrue tfalse ttrue) TBool)
    by (apply T_if; [apply W_bool | apply T_true | apply T_false | apply T_true]; apply C_nil).
  apply (T_papp [] TBool tfalse tfalse _ (dvar 0)), T_plam; [exact Hif | ..];
    apply (E_if_true [] TBool tfalse ttrue); auto using W_bool, T_true, T_false, C_nil.
Qed.
