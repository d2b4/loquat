(** Consistency under univalence and resizing from consistency under
    univalence and excluded middle, in D5 (part (t5f) of
    docs/plans/d4-d5-cons.md): T2 of the owner's decision of 2026-11-20
    on D4's and D5's Cons, item 3 (docs/process/decisions-archive.md),
    [no_empty_axioms_of_lem_axioms]: for every [n], if no term has the
    empty type in [lem_axioms (S n)], none has it in [axioms n]. The
    substitution [resize_subst] sends each variable of [axioms n] to a
    term of [lem_axioms (S n)]: univalence at [l] to its variable
    there, resizing at [l] to MLTTTarget.ExcludedMiddleResize's
    [lem_resize l] applied to the variable of excluded middle at [S l]
    ([well_resize_subst]); D5's substitution theorem carries a term of
    the empty type along it. The hypothesis rests on a model outside
    Loquat, which Loquat states only as the hypothesis.

    Source: Written here, following the owner's decision of 2026-11-20
    on D4's and D5's Cons, item 3 (docs/process/decisions-archive.md),
    which gives the statement and the route.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Stdlib Require Import Lia.
From Loquat.MLTTTarget Require Import GenericTyping
  Axioms ExcludedMiddle ExcludedMiddleResize.
From Loquat.MLTTTarget.TypingProperties Require Import WeakDeclarativeInstance.
From Loquat.MLTTTarget.TypingProperties Require Substitution.
From Loquat.LibLogRel Require UnivalenceAxiomsWeakening.

Import WeakDeclarativeTypingProperties.

(** ** The substitution *)

(** Resizing at [l] in [lem_axioms N]: excluded middle at [S l] given
    to [lem_resize l]. *)
Definition resize_at (N l : nat) : term :=
  tApp (lem_resize l) (tRel (lem_index N (S l))).

(** The image in [lem_axioms N] of the variables of [axioms n], last
    first: resizing, then univalence, at each level from [n] down. *)
Fixpoint resize_subst (N n : nat) : nat -> term :=
  match n with
  | 0 => resize_at N 0 .: (tRel (UnivalenceAxiomsWeakening.ua_index N 0) .: tRel)
  | S m => resize_at N (S m) .: (tRel (UnivalenceAxiomsWeakening.ua_index N (S m))
      .: resize_subst N m)
  end.

Lemma UA_subst l σ : (UA l)[σ] = UA l.
Proof.
  unfold UA, UnivalenceAxioms.UA; asimpl; reflexivity.
Qed.

Lemma Resize_subst l σ : (Resize l)[σ] = Resize l.
Proof.
  unfold Resize, UnivalenceAxioms.Resize; asimpl; reflexivity.
Qed.

(** [resize_subst N n] is a substitution from [axioms n] into
    [lem_axioms N] when [n < N]. *)
Lemma well_resize_subst N n : S n <= N ->
  [lem_axioms N |-[de]s resize_subst N n : axioms n].
Proof.
  intros Hn; assert [|-[de] lem_axioms N] as HΓ by apply (wfc_lem_axioms (ta := de)).
  induction n as [|n IH]; cbn [resize_subst axioms].
  - constructor; [constructor; [constructor |] |].
    + rewrite UA_subst; exact (ty_lem_ua_axiom (ta := de) (lem_axioms_LemContext N) 0 ltac:(cbn; lia) HΓ).
    + rewrite Resize_subst; exact (ty_lem_resize_axiom (lem_axioms_LemContext N) 0 Hn HΓ).
  - constructor; [constructor; [apply IH; lia |] |].
    + rewrite UA_subst; exact (ty_lem_ua_axiom (ta := de) (lem_axioms_LemContext N) (S n) ltac:(cbn; lia) HΓ).
    + rewrite Resize_subst; exact (ty_lem_resize_axiom (lem_axioms_LemContext N) (S n) Hn HΓ).
Qed.

(** ** T2 *)

(** If no term has the empty type in [lem_axioms (S n)], none has it in
    [axioms n]. *)
Theorem no_empty_axioms_of_lem_axioms n :
  (forall t, [lem_axioms (S n) |-[de] t : tEmpty] -> False) ->
  forall t, [axioms n |-[de] t : tEmpty] -> False.
Proof.
  intros H t Ht; apply (H t[resize_subst (S n) n]).
  destruct Substitution.typing_subst as (_ & _ & htm & _).
  exact (htm _ _ _ Ht _ _ (wfc_lem_axioms (ta := de) _) (well_resize_subst _ _ (le_n _))).
Qed.
