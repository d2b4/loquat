(** The resource property of the graded λ-calculus: reduction preserves
    usage. A well-typed term that uses its variables as a grade vector
    allows still does so after any number of steps, for every semiring
    of grades.

    Source: Written here, following the usage subject reduction of
    `graded-type-theory` (Abel, Danielsson and Eriksson, A Graded Modal
    Dependent Type Theory with a Universe and Erasure, Formalized,
    PACMPL 7 (ICFP), 2023, article 220: Theorem 5.4, p. 220:16), there
    for one step of typed weak head reduction and here for any number of
    call-by-value steps, and the substitution lemma for usage of Atkey
    (Syntax and Semantics of Quantitative Type Theory, LICS 2018, the
    author's copy: Lemma 2.5, p. 5), through `Graded/UsageSubst.v`.
    Typing is a hypothesis only to match the grade of an application
    with the grade of the abstraction it applies, which the paper's
    β-rule asks syntactically (Fig. 3, p. 220:13), and the grade of an
    unboxing with that of the box; the example at the end shows a step
    that breaks usage without it. The proof uses only the semiring laws,
    so multiplication need not commute.

    System: Graded. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Graded Require Import
  Semiring Syntax Typing Usage UsageSubst Safety.
Import ListNotations.

Section Bound.
Context {R : semiring}.
Implicit Types (G : @ctx R) (t u v : @tm R) (g d : @vec R).

(** * Preservation of usage *)

Theorem usage_preservation G t t' A g :
  has_type G t A -> usage g t -> step t t' -> usage g t'.
Proof.
  intros Ht Hu Hs. revert G A g Ht Hu.
  induction Hs as [r r' B t v Hv | t t' r u Hs IH | v r u u' Hv Hs IH
                  | r t t' Hs IH | r r' v u Hv | r t t' u Hs IH];
    intros G T g Ht Hu.
  - inversion Ht as [| | ? ? ? ? ? Hl Hv' | | |]; subst.
    inversion Hl; subst.
    apply usage_app_inv in Hu as [g1 [g2 [Hle [Hl' Hv'']]]].
    apply usage_lam_inv in Hl' as [g1' [Hle1 Hb]].
    eapply U_sub; [apply (usage_subst1 _ _ _ _ _ Hb Hv'') |].
    eapply vle_trans; [exact Hle |]. intros y. unfold vadd.
    apply add_mono; [apply Hle1 | apply le_refl].
  - inversion Ht; subst.
    apply usage_app_inv in Hu as [g1 [g2 [Hle [Hu1 Hu2]]]].
    eapply U_sub; [apply U_app; [eapply IH; eauto | exact Hu2] | exact Hle].
  - inversion Ht; subst.
    apply usage_app_inv in Hu as [g1 [g2 [Hle [Hu1 Hu2]]]].
    eapply U_sub; [apply U_app; [exact Hu1 | eapply IH; eauto] | exact Hle].
  - inversion Ht; subst.
    apply usage_box_inv in Hu as [g' [Hle Hu']].
    eapply U_sub; [apply U_box; eapply IH; eauto | exact Hle].
  - inversion Ht as [| | | | | ? ? ? ? ? Hb Hu']; subst.
    inversion Hb; subst.
    apply usage_letbox_inv in Hu as [g1 [g2 [Hle [Hb' Hu'']]]].
    apply usage_box_inv in Hb' as [g1' [Hle1 Hv']].
    eapply U_sub; [apply (usage_subst1 _ _ _ _ _ Hu'' Hv') |].
    eapply vle_trans; [exact Hle |]. intros y. unfold vadd.
    rewrite add_comm. apply add_mono; [apply le_refl | apply Hle1].
  - inversion Ht; subst.
    apply usage_letbox_inv in Hu as [g1 [g2 [Hle [Hu1 Hu2]]]].
    eapply U_sub;
      [apply U_letbox; [eapply IH; eauto | exact Hu2] | exact Hle].
Qed.

(** * Over reduction sequences *)

Theorem usage_steps G t t' A g :
  has_type G t A -> usage g t -> steps t t' -> usage g t'.
Proof.
  intros Ht Hu Hs. revert A Ht Hu.
  induction Hs as [t | t t1 t' Hs1 Hs IH]; intros A Ht Hu; [exact Hu |].
  eapply IH; [eapply preservation; eauto |].
  eapply usage_preservation; eauto.
Qed.

End Bound.

(** * Typing is needed *)

(** Without typing, an application may carry a different grade from
    the abstraction it applies. Here the argument [v] uses variable 0
    once, but the application uses it zero times, so the whole term
    uses no variable; after the step, variable 0 is used once, which
    exact counting does not allow at grade 0. *)
Example untyped_step_breaks_usage :
  let v : @tm counting := lam (0 : counting) TUnit (var 1) in
  let t := app (lam (1 : counting) TUnit (var 0)) (0 : counting) v in
  usage vzero t /\ step t v /\ ~ usage vzero v.
Proof.
  intros v t. split; [| split].
  - eapply U_sub; [apply U_app with (d := vunit 0) |].
    + constructor. eapply U_sub; [apply U_var |].
      apply vle_eq. intros [|y]; reflexivity.
    + constructor. eapply U_sub; [apply U_var |].
      apply vle_eq. intros [|[|y]]; reflexivity.
    + apply vle_eq. intros [|y]; reflexivity.
  - apply S_beta. constructor.
  - intros H. apply usage_lam_inv in H as [g' [Hle Hu]].
    apply usage_var_inv in Hu. specialize (Hu 1). specialize (Hle 0).
    unfold vle, vzero, vunit in *; simpl in *. congruence.
Qed.
