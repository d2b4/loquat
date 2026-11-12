(** Typed conversion for the simply typed λ-calculus with booleans:
    the βη-equality that normalization by evaluation decides.

    Source: Written here. The judgment is the typed definitional
    equality of Martin-Löf type theory in its simply typed form, with
    η for functions. Its rules are those of Abel (Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU Munich, 2013, §2.2, Figure 2.2, p. 9): β, an η-rule
    for functions, congruences, symmetry and transitivity; there for
    System T, with natural numbers and primitive recursion where here
    are booleans and a conditional, and with a rule of reflexivity
    where here reflexivity is derived. Harper and Pfenning (On
    Equivalence and Canonical Forms in the LF Type Theory, TOCL 6(1),
    2005, authors' version, §2.5, pp. 8–9) define the typed equality
    of LF otherwise, by parallel conversion and an extensionality rule
    in place of β and η, with reflexivity admissible. There is no
    η-rule for booleans.

    System: STLC_NbE. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.STLC Require Import Syntax Typing Substitution.
Import ListNotations.

(** * The conversion judgment *)

(** [conv G t u A]: [t] and [u] are equal terms of type [A] in [G]. The
    congruence rules, with symmetry and transitivity, make it an
    equivalence on the terms of each type; reflexivity is derived
    ([conv_refl]). *)
Inductive conv (G : ctx) : tm -> tm -> ty -> Prop :=
| C_var x A :
    nth_error G x = Some A ->
    conv G (var x) (var x) A
| C_lam A B t t' :
    conv (A :: G) t t' B ->
    conv G (lam A t) (lam A t') (TArr A B)
| C_app A B t t' u u' :
    conv G t t' (TArr A B) ->
    conv G u u' A ->
    conv G (app t u) (app t' u') B
| C_tru :
    conv G tru tru TBool
| C_fls :
    conv G fls fls TBool
| C_ite c c' t t' e e' A :
    conv G c c' TBool ->
    conv G t t' A ->
    conv G e e' A ->
    conv G (ite c t e) (ite c' t' e') A
| C_beta A B t u :
    has_type (A :: G) t B ->
    has_type G u A ->
    conv G (app (lam A t) u) (subst1 u t) B
| C_eta A B t :
    has_type G t (TArr A B) ->
    conv G t (lam A (app (ren S t) (var 0))) (TArr A B)
| C_ite_tru t e A :
    has_type G t A ->
    has_type G e A ->
    conv G (ite tru t e) t A
| C_ite_fls t e A :
    has_type G t A ->
    has_type G e A ->
    conv G (ite fls t e) e A
| C_sym t u A :
    conv G t u A ->
    conv G u t A
| C_trans t u v A :
    conv G t u A ->
    conv G u v A ->
    conv G t v A.

Example conv_beta_example :
  conv [] (app (lam TBool (ite (var 0) fls tru)) tru) fls TBool.
Proof.
  eapply C_trans.
  - apply (C_beta [] TBool TBool (ite (var 0) fls tru) tru);
      repeat constructor.
  - simpl. apply C_ite_tru; constructor.
Qed.

(** A variable of function type is equal to its η-expansion. *)
Example conv_eta_example :
  conv [TArr TBool TBool] (var 0) (lam TBool (app (var 1) (var 0)))
    (TArr TBool TBool).
Proof. apply (C_eta _ TBool TBool (var 0)). now constructor. Qed.

(** * Reflexivity *)

Lemma conv_refl G t A : has_type G t A -> conv G t t A.
Proof. induction 1; econstructor; eauto. Qed.

(** * Presupposition *)

(** Both sides of a conversion are typed at its type. *)
Theorem conv_typed G t u A :
  conv G t u A -> has_type G t A /\ has_type G u A.
Proof.
  induction 1;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try (split; econstructor; eauto; fail).
  - split; [eapply T_app; [apply T_lam |]; eassumption |].
    eapply typing_subst1; eassumption.
  - split; [assumption |]. constructor. econstructor.
    + apply typing_weaken; eassumption.
    + now constructor.
  - split; [apply T_ite; [constructor | |]; assumption | assumption].
  - split; [apply T_ite; [constructor | |]; assumption | assumption].
  - split; assumption.
  - split; assumption.
Qed.
