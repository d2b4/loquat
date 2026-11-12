(** The usage judgment of the graded λ-calculus: [usage g t] holds when
    [t] uses each variable [x] as the grade [g x] allows. It is
    separate from typing, and its generation lemmas invert it through
    the subusaging rule.

    Source: Written here, following the grade assignment relation
    [γ ▸ t] of `graded-type-theory` (Abel, Danielsson and Eriksson, A
    Graded Modal Dependent Type Theory with a Universe and Erasure,
    Formalized, PACMPL 7 (ICFP), 2023, article 220: Fig. 4, p. 220:13),
    whose rules for variables, abstraction, application and subsumption
    [U_var], [U_lam], [U_app] and [U_sub] are; [U_box] and [U_letbox]
    scale and add the vectors as the rules pr and let of the GrMini
    calculus of Orchard, Liepelt and Eades (Quantitative Program
    Reasoning with Graded Modal Types, PACMPL 3 (ICFP), 2019,
    article 110: §3, Definitions 3.1 and 3.2, p. 110:8) do its contexts.
    The vectors, functions on indices, stand for the grade-annotated
    contexts of Atkey (Syntax and Semantics of Quantitative Type Theory,
    LICS 2018, the author's copy: §2.1, judgements (2) and (3), p. 2),
    whose rules have no subsumption (§2.3, p. 5).

    System: Graded. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.Graded Require Import Semiring Syntax Typing.
Import ListNotations.

Section Usage.
Context {R : semiring}.
Implicit Types (r : R) (t u : @tm R) (g d : @vec R).

(** * The judgment *)

(** An application [app t r u] uses [u] [r] times; a box [box r t] holds
    [r] copies of what [t] uses; [letbox r t u] binds the contents of
    the box at grade [r]. [U_sub] lets a variable declared at a grade be
    used as any grade above it allows. *)
Inductive usage : vec -> tm -> Prop :=
| U_var x : usage (vunit x) (var x)
| U_lam r A t g : usage (vcons r g) t -> usage g (lam r A t)
| U_app r t u g d :
    usage g t -> usage d u -> usage (vadd g (vscale r d)) (app t r u)
| U_unit : usage vzero unit
| U_box r t g : usage g t -> usage (vscale r g) (box r t)
| U_letbox r t u g d :
    usage g t -> usage (vcons r d) u -> usage (vadd g d) (letbox r t u)
| U_sub g d t : usage d t -> vle g d -> usage g t.

(** * Generation lemmas *)

Lemma usage_var_inv g x : usage g (var x) -> vle g (vunit x).
Proof.
  intros H. remember (var x) as t eqn:E. revert x E.
  induction H; intros x0 E; inversion E; subst;
    eauto using vle_refl, vle_trans.
Qed.

Lemma usage_lam_inv g r A t :
  usage g (lam r A t) -> exists g', vle g g' /\ usage (vcons r g') t.
Proof.
  intros H. remember (lam r A t) as s eqn:E. revert r A t E.
  induction H; intros r0 A0 t0 E; inversion E; subst;
    [eauto using vle_refl |].
  destruct (IHusage _ _ _ eq_refl) as [g' [Hle Hu]].
  eauto using vle_trans.
Qed.

Lemma usage_app_inv g t r u :
  usage g (app t r u) ->
  exists g1 g2, vle g (vadd g1 (vscale r g2)) /\ usage g1 t /\ usage g2 u.
Proof.
  intros H. remember (app t r u) as s eqn:E. revert t r u E.
  induction H; intros t0 r0 u0 E; inversion E; subst;
    [eauto 6 using vle_refl |].
  destruct (IHusage _ _ _ eq_refl) as [g1 [g2 [Hle [Hu1 Hu2]]]].
  eauto 6 using vle_trans.
Qed.

Lemma usage_unit_inv g : usage g unit -> vle g vzero.
Proof.
  intros H. remember unit as t eqn:E.
  induction H; inversion E; subst; eauto using vle_refl, vle_trans.
Qed.

Lemma usage_box_inv g r t :
  usage g (box r t) -> exists g', vle g (vscale r g') /\ usage g' t.
Proof.
  intros H. remember (box r t) as s eqn:E. revert r t E.
  induction H; intros r0 t0 E; inversion E; subst;
    [eauto using vle_refl |].
  destruct (IHusage _ _ eq_refl) as [g' [Hle Hu]].
  eauto using vle_trans.
Qed.

Lemma usage_letbox_inv g r t u :
  usage g (letbox r t u) ->
  exists g1 g2, vle g (vadd g1 g2) /\ usage g1 t /\ usage (vcons r g2) u.
Proof.
  intros H. remember (letbox r t u) as s eqn:E. revert r t u E.
  induction H; intros r0 t0 u0 E; inversion E; subst;
    [eauto 6 using vle_refl |].
  destruct (IHusage _ _ _ eq_refl) as [g1 [g2 [Hle [Hu1 Hu2]]]].
  eauto 6 using vle_trans.
Qed.

End Usage.

(** * Examples *)

(** The identity uses its argument once. *)
Example id_usage :
  usage vzero (lam one TUnit (var 0)).
Proof.
  constructor. eapply U_sub; [apply U_var |].
  apply vle_eq. intros [|[|y]]; reflexivity.
Qed.

(** Discarding an argument declared once is not linear, but it is
    affine. *)
Example discard_not_linear :
  ~ usage vzero (lam one TUnit unit).
Proof.
  intros H. apply usage_lam_inv in H as [g' [_ Hu]].
  apply usage_unit_inv in Hu. specialize (Hu 0). simpl in Hu.
  destruct Hu; discriminate.
Qed.

Definition one_aff : affine := One.

Example discard_affine :
  usage vzero (lam one_aff TUnit unit).
Proof.
  constructor. eapply U_sub; [apply U_unit |].
  intros [|y]; simpl;
    [right; right; split; reflexivity | right; left; reflexivity].
Qed.
