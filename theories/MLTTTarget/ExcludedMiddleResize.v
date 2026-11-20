(** Excluded middle implies resizing in D5, at the declarative instance
    (owner request of 2026-11-16, docs/process/decisions.md): the
    closed term [lem_resize l] of [LEM (S l) → Resize l]
    ([ty_lem_resize]), in every well-formed context, and resizing at
    each level below the bound of a well-formed context extending
    [lem_axioms n], as that term applied to the context's variable of
    excluded middle at the next level ([ty_lem_resize_axiom]). For a
    code [A] of [U (S l)] with [p : isProp (El A)], the term cases on
    excluded middle at [A] and [p]: at an element [x], the code of unit
    at [l] with MLTTTarget.ExcludedMiddleUnit's [unit_equiv]; at a
    refutation [r], the code of the empty type at [l] with
    MLTTTarget.ExcludedMiddleEmpty's [empty_equiv].

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition, the online build held here), Exercise 3.10 (p. 127):
    if [U (i+1)] satisfies LEM, the inclusion of the mere propositions of
    [U i] into those of [U (i+1)] is an equivalence, that is, Axiom
    3.5.5 (p. 116), propositional resizing, holds at [i], as §3.5 notes
    there. Proved here
    is less: every proposition of [U (S l)] is equivalent to the
    decoding of a code of [U l], [Resize l] as LibLogRel.UnivalenceAxioms
    states resizing, not that the inclusion is an equivalence of types
    of propositions, which D5 does not form.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances Axioms ExcludedMiddle ExcludedMiddleEmpty
  ExcludedMiddleUnit ExcludedMiddlePaths.
From Loquat.MLTTTarget.TypingProperties Require Import WeakDeclarativeInstance.
From Loquat.MLTTTarget.TypingProperties Require DeclarativeBoundaries.
From Loquat.LibLogRel Require SigIdGenericDerived UnivalenceAxioms UnivalenceAxiomsTyping.

Import WeakDeclarativeTypingProperties.

(** ** The terms *)

(** The pair of a code [c] of [U l] and an equivalence [e] from its
    decoding to [El A], [A] the variable at index [2], in the type
    [Σ (B : U l), Equiv (El B) (El A)]. *)
Definition resize_pair (l : nat) (c e : term) : term :=
  tPair (U l) (Equiv (tEl (tRel 0)) (tEl (tRel 3))) c e.

(** [λ lem A p. case lem A p of inl x => (unit, unit_equiv x) | inr r =>
    (empty, empty_equiv r)]. *)
Definition lem_resize (l : nat) : term :=
  tLambda (LEM (S l)) (tLambda (U (S l)) (tLambda (isProp (tEl (tRel 0)))
    (tSumElim (tEl (tRel 1)) (tProd (tEl (tRel 1)) tEmpty)
       (tSig (U l) (Equiv (tEl (tRel 0)) (tEl (tRel 3))))
       (resize_pair l (cUnit l) (unit_equiv l (tEl (tRel 2)) (tRel 1) (tRel 0)))
       (resize_pair l (cEmpty l) (empty_equiv l (tEl (tRel 2)) (tRel 0)))
       (tApp (tApp (tRel 2) (tRel 1)) (tRel 0))))).

(** ** Typing *)

(** The type of the branches, where the variable at index [2] decodes to
    a type. *)
Lemma wft_resize_ty {Θ} l : [Θ |-[de] tEl (tRel 2)] ->
  [Θ |-[de] tSig (U l) (Equiv (tEl (tRel 0)) (tEl (tRel 3)))].
Proof.
  intros HX; pose proof (DeclarativeBoundaries.boundary_ty_ctx HX) as HΘ.
  assert [Θ |-[de] U l] as HU by now apply wfTypeU.
  assert [|-[de] Θ ,, U l] as HΘ1 by now apply concons.
  apply wfTypeSig; [exact HU |]; apply UnivalenceAxiomsTyping.wft_Equiv.
  - apply (wfTypeEl (l := l)), wfVar; [exact HΘ1 | exact (in_here _ (U l))].
  - exact (SigIdGenericDerived.wft_wk1 HU HX).
Qed.

Lemma ty_resize_pair {Θ} l c e : [Θ |-[de] tEl (tRel 2)] -> [Θ |-[de] c : U l] ->
  [Θ |-[de] e : Equiv (tEl c) (tEl (tRel 2))] ->
  [Θ |-[de] resize_pair l c e : tSig (U l) (Equiv (tEl (tRel 0)) (tEl (tRel 3)))].
Proof.
  intros HX Hc He; pose proof (DeclarativeBoundaries.boundary_ty_ctx HX) as HΘ.
  assert [Θ |-[de] U l] as HU by now apply wfTypeU.
  assert [|-[de] Θ ,, U l] as HΘ1 by now apply concons.
  unfold resize_pair; apply wfTermPair; [exact HU | | exact Hc |].
  - apply UnivalenceAxiomsTyping.wft_Equiv.
    + apply (wfTypeEl (l := l)), wfVar; [exact HΘ1 | exact (in_here _ (U l))].
    + exact (SigIdGenericDerived.wft_wk1 HU HX).
  - refine (ty_eq He _); rewrite UnivalenceAxioms.Equiv_subst; reflexivity.
Qed.

(** Excluded middle at [S l] implies resizing at [l], in every
    well-formed context. [Resize l] is closed, so the arrow is written
    as a product. *)
Theorem ty_lem_resize {Γ} l : [|-[de] Γ] -> [Γ |-[de] lem_resize l : tProd (LEM (S l)) (Resize l)].
Proof.
  intros HΓ.
  pose proof (wft_LEM (ta := de) (S l) HΓ) as HL.
  assert [|-[de] Γ ,, LEM (S l)] as HΓ1 by now apply concons.
  assert [Γ ,, LEM (S l) |-[de] U (S l)] as HU by now apply wfTypeU.
  assert [|-[de] Γ ,, LEM (S l) ,, U (S l)] as HΓ2 by now apply concons.
  assert [Γ ,, LEM (S l) ,, U (S l) |-[de] tEl (tRel 0)] as HA0.
  { apply (wfTypeEl (l := S l)), wfVar; [exact HΓ2 | exact (in_here _ (U (S l)))]. }
  assert [Γ ,, LEM (S l) ,, U (S l) |-[de] isProp (tEl (tRel 0))] as HP.
  { apply UnivalenceAxiomsTyping.wft_isProp; exact HA0. }
  assert [|-[de] Γ ,, LEM (S l) ,, U (S l) ,, isProp (tEl (tRel 0))] as HΓ3 by now apply concons.
  unfold lem_resize; apply wfTermLam; [exact HL |].
  unfold UnivalenceAxioms.Resize; apply wfTermLam; [exact HU |].
  apply wfTermLam; [exact HP |].
  set (Δ := ((Γ,, LEM (S l)),, U (S l)),, isProp (tEl (tRel 0))) in *.
  assert [Δ |-[de] tEl (tRel 1)] as HA1.
  { apply (wfTypeEl (l := S l)), wfVar; [exact HΓ3 |].
    exact (in_there _ _ _ _ (in_here _ (U (S l)))). }
  assert [Δ |-[de] tProd (tEl (tRel 1)) tEmpty] as HN1.
  { apply wfTypeProd; [exact HA1 | now apply wfTypeEmpty, concons]. }
  assert [|-[de] Δ ,, tEl (tRel 1)] as HΓ4 by now apply concons.
  assert [|-[de] Δ ,, tProd (tEl (tRel 1)) tEmpty] as HΓ5 by now apply concons.
  eapply ty_eq; [eapply wfTermSumElim; [exact HA1 | exact HN1 | | | | ] | reflexivity].
  - (* The motive. *)
    exact (wft_resize_ty l (SigIdGenericDerived.wft_wk1 (wfTypeSum HA1 HN1) HA1)).
  - (* An element: the code of unit. *)
    refine (ty_eq (ty_resize_pair l _ _ (SigIdGenericDerived.wft_wk1 HA1 HA1)
      (wfTermcUnit HΓ4) _) _); [| reflexivity].
    apply ty_unit_equiv.
    + exact (SigIdGenericDerived.wft_wk1 HA1 HA1).
    + eapply ty_eq; [apply wfVar; [exact HΓ4 | exact (in_there _ _ _ _ (in_here _ _))] |].
      reflexivity.
    + eapply ty_eq; [apply wfVar; [exact HΓ4 | exact (in_here _ _)] | reflexivity].
  - (* A refutation: the code of the empty type. *)
    refine (ty_eq (ty_resize_pair l _ _ (SigIdGenericDerived.wft_wk1 HN1 HA1)
      (wfTermcEmpty HΓ5) _) _); [| reflexivity].
    apply (ty_empty_equiv (ta := de)).
    + exact (SigIdGenericDerived.wft_wk1 HN1 HA1).
    + eapply ty_eq; [apply wfVar; [exact HΓ5 | exact (in_here _ _)] | reflexivity].
  - (* The scrutinee: excluded middle at [A] and [p]. *)
    assert [Δ |-[de] tRel 2 : LEM (S l)] as Hlem.
    { eapply ty_eq; [apply wfVar; [exact HΓ3 |] |].
      - exact (in_there _ _ _ _ (in_there _ _ _ _ (in_here _ _))).
      - now rewrite !LEM_ren. }
    assert [Δ |-[de] tRel 1 : U (S l)] as HA.
    { eapply ty_eq; [apply wfVar; [exact HΓ3 | exact (in_there _ _ _ _ (in_here _ _))] |].
      reflexivity. }
    assert [Δ |-[de] tRel 0 : isProp (tEl (tRel 1))] as Hp.
    { eapply ty_eq; [apply wfVar; [exact HΓ3 | exact (in_here _ _)] | reflexivity]. }
    assert [Δ |-[de] tApp (tRel 2) (tRel 1) :
      tProd (isProp (tEl (tRel 1))) (tSum (tEl (tRel 2)) (tProd (tEl (tRel 2)) tEmpty))] as HlA.
    { refine (ty_eq (wfTermApp Hlem HA) _); reflexivity. }
    refine (ty_eq (wfTermApp HlA Hp) _); reflexivity.
Qed.

(** In every well-formed context extending [lem_axioms n], resizing at
    each level below [n], from excluded middle at the next. *)
Theorem ty_lem_resize_axiom {Γ} (D : LemContext Γ) l : S l <= lem_level D -> [|-[de] Γ] ->
  [Γ |-[de] tApp (lem_resize l) (tRel (length (lem_local D) + lem_index (lem_level D) (S l)))
    : Resize l].
Proof.
  intros Hl HΓ.
  refine (ty_eq (wfTermApp (ty_lem_resize l HΓ) (ty_lem_axiom (ta := de) D (S l) Hl HΓ)) _).
  reflexivity.
Qed.
