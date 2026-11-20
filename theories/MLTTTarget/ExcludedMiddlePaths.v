(** Paths in D5 for the code of unit's equivalence to a proposition
    with an element, at the declarative instance (part (m3) of
    docs/plans/d5-lem.md, with ExcludedMiddleUnitFibre.v and
    ExcludedMiddleUnit.v): for [r : Id X x z] and [s : Id X x y], the
    path [r⁻¹·s : Id X z y] by J on [r] ([pcomp], [ty_pcomp]); the path
    [r⁻¹·r = refl] by J on [r] ([pcomp_inv], [ty_pcomp_inv]); and, for
    [p : isProp X], the path [g(x)⁻¹·g(y)] with [g(y)] the path [p x y]
    ([pnorm], [ty_pnorm]). J is stated here with its motive's context
    written with [↑] and its type given by an equation ([ty_J],
    [conv_J_refl]).

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition, the online build held here): one step of the proof of
    Lemma 3.3.4 (p. 112), every mere proposition is a set, which writes
    each path [p : x = y] as [g(x)⁻¹·g(y)] with [g(y) :≡ f(x, y)] for
    [f : isProp(A)]; the lemma itself is not proved here.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import WeakDeclarativeInstance.
From Loquat.MLTTTarget.TypingProperties Require DeclarativeBoundaries.
From Loquat.LibLogRel Require SigIdGenericDerived UnivalenceAxioms.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** Paths *)

(** For [r : Id X x z] and [s : Id X x y], the path [r⁻¹·s : Id X z y],
    by J on [r]. *)
Definition pcomp (X x y z r s : term) : term :=
  tIdElim X x (tId X⟨↑⟩⟨↑⟩ (tRel 1) y⟨↑⟩⟨↑⟩) s z r.

(** [r⁻¹·r = refl], by J on [r]. *)
Definition pcomp_inv (X x z r : term) : term :=
  tIdElim X x
    (tId (tId X⟨↑⟩⟨↑⟩ (tRel 1) (tRel 1))
      (pcomp X⟨↑⟩⟨↑⟩ x⟨↑⟩⟨↑⟩ (tRel 1) (tRel 1) (tRel 0) (tRel 0))
      (tRefl X⟨↑⟩⟨↑⟩ (tRel 1)))
    (tRefl (tId X x x) (tRefl X x)) z r.

(** The path [p a b] of a proof [p] that [X] is a proposition. *)
Definition papp (p a b : term) : term := tApp (tApp p a) b.

(** [g(x)⁻¹·g(y)], with [g(y)] the path [p x y]: at [y := x] it is
    [refl] up to a path ([pcomp_inv]). *)
Definition pnorm (X p x y : term) : term := pcomp X x y x (papp p x x) (papp p x y).

Lemma pcomp_subst X x y z r s σ :
  (pcomp X x y z r s)[σ] = pcomp X[σ] x[σ] y[σ] z[σ] r[σ] s[σ].
Proof. unfold pcomp; cbn; f_equal; now asimpl. Qed.

Lemma pcomp_inv_subst X x z r σ :
  (pcomp_inv X x z r)[σ] = pcomp_inv X[σ] x[σ] z[σ] r[σ].
Proof. unfold pcomp_inv, pcomp; cbn; f_equal; now asimpl. Qed.

Lemma pnorm_subst X p x y σ : (pnorm X p x y)[σ] = pnorm X[σ] p[σ] x[σ] y[σ].
Proof. unfold pnorm, papp; now rewrite pcomp_subst. Qed.

(** ** Typing *)

(** Equations between substituted terms, by the substitution laws. *)
Ltac path_subst_eq := first
  [ cbn - [pnorm pcomp pcomp_inv]; rewrite ?pnorm_subst, ?pcomp_subst, ?pcomp_inv_subst;
    asimpl; rewrite ?rinstInst'_term; reflexivity
  | unfold pcomp_inv, pcomp, pnorm, papp, UnivalenceAxioms.isProp;
    asimpl; rewrite ?rinstInst'_term; reflexivity ].

Lemma ty_eq {Γ t A B} : [Γ |-[de] t : A] -> A = B -> [Γ |-[de] t : B].
Proof. now intros H <-. Qed.

Lemma wft_wk2 {Γ A B T} : [Γ |-[de] A] -> [Γ ,, A |-[de] B] -> [Γ |-[de] T] ->
  [Γ ,, A ,, B |-[de] T⟨↑⟩⟨↑⟩].
Proof.
  intros HA HB HT; apply SigIdGenericDerived.wft_wk1; [exact HB |].
  now apply SigIdGenericDerived.wft_wk1.
Qed.

Lemma ty_wk2 {Γ A B t T} : [Γ |-[de] A] -> [Γ ,, A |-[de] B] -> [Γ |-[de] t : T] ->
  [Γ ,, A ,, B |-[de] t⟨↑⟩⟨↑⟩ : T⟨↑⟩⟨↑⟩].
Proof.
  intros HA HB Ht; apply SigIdGenericDerived.ty_wk1; [exact HB |].
  now apply SigIdGenericDerived.ty_wk1.
Qed.

(** The type of the second variable of J's motive. *)
Lemma wft_J_ctx {Γ A x} : [Γ |-[de] A] -> [Γ |-[de] x : A] ->
  [Γ ,, A |-[de] tId A⟨↑⟩ x⟨↑⟩ (tRel 0)].
Proof.
  intros HA Hx; apply wftTypeId; [now apply SigIdGenericDerived.wft_wk1 | | now apply SigIdGenericDerived.ty_var0].
  now apply SigIdGenericDerived.ty_wk1.
Qed.

(** J, with its motive's context written with [↑] and its type given by
    an equation. *)
Lemma ty_J {Γ A x P hr y e T} : [Γ |-[de] A] -> [Γ |-[de] x : A] ->
  [Γ ,, A ,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0) |-[de] P] -> [Γ |-[de] hr : P[tRefl A x .: x..]] ->
  [Γ |-[de] y : A] -> [Γ |-[de] e : tId A x y] -> P[e .: y..] = T ->
  [Γ |-[de] tIdElim A x P hr y e : T].
Proof.
  intros HA Hx HP Hr Hy He <-; apply wfTermIdElim; tea.
  now rewrite !wk1_ren_on.
Qed.

Lemma ty_pcomp {Γ X x y z r s} : [Γ |-[de] X] -> [Γ |-[de] x : X] -> [Γ |-[de] y : X] ->
  [Γ |-[de] z : X] -> [Γ |-[de] r : tId X x z] -> [Γ |-[de] s : tId X x y] ->
  [Γ |-[de] pcomp X x y z r s : tId X z y].
Proof.
  intros HX Hx Hy Hz Hr Hs; pose proof (wft_J_ctx HX Hx) as HI.
  eapply ty_J; [exact HX | exact Hx | | | exact Hz | exact Hr | path_subst_eq].
  - apply wftTypeId; [now apply wft_wk2 | now apply SigIdGenericDerived.ty_var1 | now apply ty_wk2].
  - refine (ty_eq Hs _); path_subst_eq.
Qed.

(** J at [refl] computes, with its type given by an equation. *)
Lemma conv_J_refl {Γ A x P hr T} : [Γ |-[de] A] -> [Γ |-[de] x : A] ->
  [Γ ,, A ,, tId A⟨↑⟩ x⟨↑⟩ (tRel 0) |-[de] P] -> [Γ |-[de] hr : P[tRefl A x .: x..]] ->
  P[tRefl A x .: x..] = T -> [Γ |-[de] tIdElim A x P hr x (tRefl A x) ≅ hr : T].
Proof.
  intros HA Hx HP Hr <-; apply TermIdElimRefl; tea.
  - now rewrite !wk1_ren_on.
  - now apply TypeRefl.
  - now apply TermRefl.
  - now apply TermRefl.
Qed.

Lemma ty_pcomp_inv {Γ X x z r} : [Γ |-[de] X] -> [Γ |-[de] x : X] -> [Γ |-[de] z : X] ->
  [Γ |-[de] r : tId X x z] ->
  [Γ |-[de] pcomp_inv X x z r : tId (tId X z z) (pcomp X x z z r r) (tRefl X z)].
Proof.
  intros HX Hx Hz Hr; pose proof (wft_J_ctx HX Hx) as HI.
  pose proof (DeclarativeBoundaries.boundary_ty_ctx HX) as HΓ.
  assert [Γ ,, X ,, tId X⟨↑⟩ x⟨↑⟩ (tRel 0) |-[de] X⟨↑⟩⟨↑⟩] as HX2 by now apply wft_wk2.
  assert [Γ ,, X ,, tId X⟨↑⟩ x⟨↑⟩ (tRel 0) |-[de] tRel 1 : X⟨↑⟩⟨↑⟩] as Hv1
    by now apply SigIdGenericDerived.ty_var1.
  assert [Γ |-[de] tRefl X x : tId X x x] as Hrx by now apply wfTermRefl.
  eapply ty_J; [exact HX | exact Hx | | | exact Hz | exact Hr | path_subst_eq].
  - apply wftTypeId; [now apply wftTypeId | | now apply wfTermRefl].
    apply ty_pcomp; tea; [now apply ty_wk2 | | ].
    + refine (ty_eq (SigIdGenericDerived.ty_var0 HI) _); path_subst_eq.
    + refine (ty_eq (SigIdGenericDerived.ty_var0 HI) _); path_subst_eq.
  - enough (H : [Γ |-[de] tRefl (tId X x x) (tRefl X x)
      : tId (tId X x x) (pcomp X x x x (tRefl X x) (tRefl X x)) (tRefl X x)])
      by (refine (ty_eq H _); path_subst_eq).
    eapply wfTermConv; [apply wfTermRefl; [now apply wftTypeId | exact Hrx] |].
    apply TypeIdCong; [apply TypeRefl; now apply wftTypeId | | now apply TermRefl].
    apply TermSym; unfold pcomp.
    apply (conv_J_refl (P := tId X⟨↑⟩⟨↑⟩ (tRel 1) x⟨↑⟩⟨↑⟩)); [exact HX | exact Hx | | | path_subst_eq].
    + apply wftTypeId; [exact HX2 | exact Hv1 | now apply ty_wk2].
    + refine (ty_eq Hrx _); path_subst_eq.
Qed.

Lemma ty_papp {Γ X p a b} : [Γ |-[de] X] -> [Γ |-[de] p : UnivalenceAxioms.isProp X] ->
  [Γ |-[de] a : X] -> [Γ |-[de] b : X] -> [Γ |-[de] papp p a b : tId X a b].
Proof.
  intros HX Hp Ha Hb; pose proof (wfTermApp Hp Ha) as H1; cbn in H1.
  assert [Γ |-[de] tApp p a : tProd X (tId X⟨↑⟩ a⟨↑⟩ (tRel 0))] as H1'
    by (refine (ty_eq H1 _); path_subst_eq).
  pose proof (wfTermApp H1' Hb) as H2.
  refine (ty_eq H2 _); path_subst_eq.
Qed.

Lemma ty_pnorm {Γ X p x y} : [Γ |-[de] X] -> [Γ |-[de] p : UnivalenceAxioms.isProp X] ->
  [Γ |-[de] x : X] -> [Γ |-[de] y : X] -> [Γ |-[de] pnorm X p x y : tId X x y].
Proof. intros HX Hp Hx Hy; apply ty_pcomp; tea; now apply ty_papp. Qed.

