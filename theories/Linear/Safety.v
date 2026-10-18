(** Type safety of the multiplicative linear λ-calculus: preservation
    and progress for closed terms, and their combination over reduction
    sequences.

    Source: Written here, following Walker, Substructural Type Systems,
    in Pierce (ed.), Advanced Topics in Types and Programming
    Languages, 2005, chapter 1 (preservation and progress for the
    linear λ-calculus), in the syntactic style of Wright and Felleisen
    (A Syntactic Approach to Type Soundness, Information and
    Computation 115(1), 1994).

    System: Linear. Layer: syntactic metatheory.
    Dependencies: Linear.Syntax, Linear.Sigma, Linear.Typing,
    Linear.Contexts, Linear.Substitution, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Linear Require Import
  Syntax Sigma Typing Contexts Substitution.
Import ListNotations.

(** * Preservation *)

(** Substituting both components of a pair, one after the other. *)
Lemma subst2_twice v w u :
  subst2 v w u = subst (subst_at 0 v) (subst (subst_at 0 (ren S w)) u).
Proof.
  unfold subst2. symmetry. apply subst_subst_ext.
  intros [|[|n]]; [| reflexivity | reflexivity].
  unfold subst_at at 2; simpl.
  rewrite subst_ren. apply subst_id_ext. reflexivity.
Qed.

Theorem preservation t t' A :
  has_type [] t A -> step t t' -> has_type [] t' A.
Proof.
  intros Ht Hs. revert A Ht.
  induction Hs; intros T Ht; inversion Ht; subst;
    repeat match goal with
    | Hsp : split [] _ _ |- _ => inversion Hsp; subst; clear Hsp
    end;
    try (econstructor; [constructor | eauto | eauto]; fail).
  - (* S_beta *)
    match goal with H : has_type _ (lam _ _) _ |- _ => inversion H; subst end.
    eapply typing_subst1; eauto. constructor.
  - (* S_letu_unit *)
    assumption.
  - (* S_letp_pair *)
    match goal with H : has_type _ (pair _ _) _ |- _ => inversion H; subst end.
    repeat match goal with
    | Hsp : split [] _ _ |- _ => inversion Hsp; subst; clear Hsp
    end.
    rewrite subst2_twice.
    eapply typing_subst; [| constructor | eassumption | constructor].
    eapply typing_subst;
      [eassumption | constructor | apply typing_weaken; eassumption |].
    repeat constructor.
Qed.

(** * Canonical forms *)

Lemma canonical_lolli t A B :
  has_type [] t (TLolli A B) -> value t -> exists t0, t = lam A t0.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

Lemma canonical_unit t : has_type [] t TUnit -> value t -> t = unit.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; auto. Qed.

Lemma canonical_tensor t A B :
  has_type [] t (TTensor A B) -> value t ->
  exists v w, t = pair v w /\ value v /\ value w.
Proof. intros Ht Hv; inversion Hv; subst; inversion Ht; subst; eauto. Qed.

(** * Progress *)

Theorem progress t A :
  has_type [] t A -> value t \/ exists t', step t t'.
Proof.
  remember (@nil (option ty)) as G eqn:HG.
  induction 1 as [G x A Hx | G A B t Ht IH | G G1 G2 A B t u Hs Ht IHt Hu IHu
                 | G Han | G G1 G2 C t u Hs Ht IHt Hu IHu
                 | G G1 G2 A B t u Hs Ht IHt Hu IHu
                 | G G1 G2 A B C t u Hs Ht IHt Hu IHu]; subst;
    try (inversion Hs; subst).
  - inversion Hx.
  - left; constructor.
  - right. destruct (IHt eq_refl) as [Hv1 | [t' Hs1]].
    + destruct (IHu eq_refl) as [Hv2 | [u' Hs2]].
      * destruct (canonical_lolli _ _ _ Ht Hv1) as [t0 ->].
        eexists; apply S_beta; assumption.
      * eexists; apply S_app2; eassumption.
    + eexists; apply S_app1; eassumption.
  - left; constructor.
  - right. destruct (IHt eq_refl) as [Hv | [t' Hs1]].
    + rewrite (canonical_unit _ Ht Hv). eexists; apply S_letu_unit.
    + eexists; apply S_letu; eassumption.
  - destruct (IHt eq_refl) as [Hv1 | [t' Hs1]].
    + destruct (IHu eq_refl) as [Hv2 | [u' Hs2]].
      * left; constructor; assumption.
      * right; eexists; apply S_pair2; eassumption.
    + right; eexists; apply S_pair1; eassumption.
  - right. destruct (IHt eq_refl) as [Hv | [t' Hs1]].
    + destruct (canonical_tensor _ _ _ Ht Hv) as [v [w [-> [Hv1 Hv2]]]].
      eexists; apply S_letp_pair; assumption.
    + eexists; apply S_letp; eassumption.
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
