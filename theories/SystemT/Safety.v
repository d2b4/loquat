(** Type safety of System T with products and sums: preservation,
    progress, and their combination over reduction sequences.

    Source: Written here, following Harper, Practical Foundations for
    Programming Languages, 2nd ed., 2016 (the author's abbreviated
    online edition), Theorem 9.3 (p. 75), the safety of T, with
    Theorems 10.1 (p. 85) and 11.1 (p. 91) for products and sums, in
    the syntactic style of Wright and Felleisen (A Syntactic Approach
    to Type Soundness, Information and Computation 115(1), 1994).
    Preservation is stated in any context, where the book's is for
    closed terms, and holds for the dynamics of `Typing.v`, whose
    recursor differs from rule (9.3g): its step function is applied to
    the predecessor and to the recursive call, which call by value
    evaluates before the step function receives it, where (9.3g)
    substitutes the recursion unevaluated.

    System: SystemT. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.SystemT Require Import Syntax Typing Substitution.
Import ListNotations.

(** * Preservation *)

Theorem preservation G t t' A :
  has_type G t A -> step t t' -> has_type G t' A.
Proof.
  intros Ht Hs. revert A Ht.
  induction Hs; intros T Ht; inversion Ht; subst;
    try (econstructor; eauto; fail).
  - (* S_beta *)
    match goal with H : has_type _ (lam _ _) _ |- _ => inversion H; subst end.
    eapply typing_subst1; eauto.
  - (* S_prj1_tup *)
    match goal with H : has_type _ (tup _ _) _ |- _ => inversion H; subst end.
    assumption.
  - (* S_prj2_tup *)
    match goal with H : has_type _ (tup _ _) _ |- _ => inversion H; subst end.
    assumption.
  - (* S_cse_inj1 *)
    match goal with H : has_type _ (inj1 _ _) _ |- _ => inversion H; subst end.
    eapply typing_subst1; eauto.
  - (* S_cse_inj2 *)
    match goal with H : has_type _ (inj2 _ _) _ |- _ => inversion H; subst end.
    eapply typing_subst1; eauto.
  - (* S_nrec_zro *)
    assumption.
  - (* S_nrec_suc *)
    match goal with H : has_type _ (suc _) _ |- _ => inversion H; subst end.
    repeat econstructor; eauto.
Qed.

(** * Canonical forms *)

Lemma canonical_nat t :
  has_type [] t TNat -> value t -> t = zro \/ exists v, t = suc v /\ value v.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; eauto. Qed.

Lemma canonical_arr t A B :
  has_type [] t (TArr A B) -> value t -> exists t0, t = lam A t0.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

Lemma canonical_prod t A B :
  has_type [] t (TProd A B) -> value t ->
  exists v1 v2, t = tup v1 v2 /\ value v1 /\ value v2.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

Lemma canonical_sum t A B :
  has_type [] t (TSum A B) -> value t ->
  (exists v, t = inj1 B v /\ value v) \/ (exists v, t = inj2 A v /\ value v).
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

(** * Progress *)

Theorem progress t A :
  has_type [] t A -> value t \/ exists t', step t t'.
Proof.
  remember (@nil ty) as G eqn:HG.
  induction 1; subst;
    repeat match goal with
           | IH : [] = [] -> _ |- _ => specialize (IH eq_refl)
           end.
  - destruct x; discriminate.
  - left; constructor.
  - right. destruct IHhas_type1 as [Hv1 | [t' Hs1]].
    + destruct IHhas_type2 as [Hv2 | [u' Hs2]].
      * destruct (canonical_arr _ _ _ H Hv1) as [t0 ->].
        eexists; apply S_beta; assumption.
      * eexists; apply S_app2; eassumption.
    + eexists; apply S_app1; eassumption.
  - destruct IHhas_type1 as [Hv1 | [t' Hs1]].
    + destruct IHhas_type2 as [Hv2 | [u' Hs2]].
      * left; constructor; assumption.
      * right; eexists; apply S_tup2; eassumption.
    + right; eexists; apply S_tup1; eassumption.
  - right. destruct IHhas_type as [Hv | [t' Hs]].
    + destruct (canonical_prod _ _ _ H Hv) as [v1 [v2 [-> [H1 H2]]]].
      eexists; apply S_prj1_tup; assumption.
    + eexists; apply S_prj1; eassumption.
  - right. destruct IHhas_type as [Hv | [t' Hs]].
    + destruct (canonical_prod _ _ _ H Hv) as [v1 [v2 [-> [H1 H2]]]].
      eexists; apply S_prj2_tup; assumption.
    + eexists; apply S_prj2; eassumption.
  - destruct IHhas_type as [Hv | [t' Hs]].
    + left; constructor; assumption.
    + right; eexists; apply S_inj1; eassumption.
  - destruct IHhas_type as [Hv | [t' Hs]].
    + left; constructor; assumption.
    + right; eexists; apply S_inj2; eassumption.
  - right. destruct IHhas_type1 as [Hv | [t' Hs]].
    + destruct (canonical_sum _ _ _ H Hv) as [[v [-> Hv']] | [v [-> Hv']]].
      * eexists; apply S_cse_inj1; assumption.
      * eexists; apply S_cse_inj2; assumption.
    + eexists; apply S_cse; eassumption.
  - left; constructor.
  - destruct IHhas_type as [Hv | [t' Hs]].
    + left; constructor; assumption.
    + right; eexists; apply S_suc; eassumption.
  - right. destruct IHhas_type3 as [Hv | [n' Hs]].
    + destruct (canonical_nat _ H1 Hv) as [-> | [v [-> Hv']]].
      * eexists; apply S_nrec_zro.
      * eexists; apply S_nrec_suc; assumption.
    + eexists; apply S_nrec; eassumption.
Qed.

(** * Type safety *)

(** A closed well-typed term never reaches a stuck state: every term it
    reduces to is a value or can step again. *)
Theorem type_safety t t' A :
  has_type [] t A -> steps t t' -> value t' \/ exists t'', step t' t''.
Proof.
  intros Ht Hs. induction Hs.
  - eapply progress; eauto.
  - apply IHHs. eapply preservation; eauto.
Qed.
