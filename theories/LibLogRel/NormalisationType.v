(** Weak-head normal forms computed in [Type] from normalisation in
    [Prop], generic over the terms, for D3 and D5, whose logical
    relations are in [Prop] and so give their normalisation as an
    [inhabited] statement. When one step of reduction is deterministic
    and decidable, and weak-head normality is decidable, a term known
    to normalise is accessible for the converse of reduction, and
    recursion on that accessibility computes its normal form, without
    axioms.

    The normal form computes by [vm_compute]: the recursion is guarded
    by [Acc_intro_generator] on [ored_n], reduction from a normalising
    term, which is well-founded with no premise; the guard's layers
    stand in for the opaque accessibility proof
    (docs/experiments/decider-timing.md).

    What depends on the system is a hypothesis: its one-step reduction
    [ored], whose reflexive-transitive closure [red] is given by its
    two constructors and its induction principle, and the deciders of
    one step and of weak-head normality, which each system proves by
    induction on its terms.

    Source: Written here, following the Type-valued normalisation of
    LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet,
    Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Normalisation, as written for D3 in
    MLTTUniverses.TypingProperties.NormalisationType until 2026-11-16,
    and moved here with the terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; written here. *)

From Loquat.LibLogRel Require Import Utils NormalisationDefinition.

Section NormalisationType.
  Context {term : Set} {ored red : term -> term -> Set}
    {whnf : term -> Set}.

  Hypothesis red_refl : forall t, red t t.
  Hypothesis red_step : forall t u v, ored t u -> red u v -> red t v.
  Hypothesis red_ind : forall P : term -> term -> Prop,
    (forall t, P t t) ->
    (forall t u v, ored t u -> red u v -> P u v -> P t v) ->
    forall t v, red t v -> P t v.
  Hypothesis whnf_nored : forall t u, whnf t -> ored t u -> False.
  Hypothesis ored_det : forall t u v, ored t u -> ored t v -> u = v.
  Hypothesis ored_dec :
    forall t, (∑ u, ored t u) + (forall u, ored t u -> False).
  Hypothesis whnf_dec : forall t, whnf t + (whnf t -> False).

  Local Notation normalising := (normalising (red := red) (whnf := whnf)).

  (** A reduction is empty or starts with a step. *)
  Lemma red_inv {t v} : red t v ->
    t = v \/ exists u, inhabited (ored t u) /\ inhabited (red u v).
  Proof.
    revert t v; apply red_ind.
    - intros t; now left.
    - intros t u v o r _; right; exists u; split; constructor; assumption.
  Qed.

  Definition ored_inv (u t : term) : Prop := inhabited (ored t u).

  Lemma normalising_acc t : normalising t -> Acc ored_inv t.
  Proof.
    intros [nf r w]; revert t nf r w.
    apply (red_ind (fun t nf => whnf nf -> Acc ored_inv t)).
    - intros t w; constructor; intros u [h].
      exfalso; exact (whnf_nored t u w h).
    - intros t t' nf o _ IH w; constructor; intros u [h].
      rewrite <- (ored_det t t' u o h); exact (IH w).
  Qed.

  (** Reduction from a normalising term is well-founded; guarded by
      [Acc_intro_generator], recursion on it computes. *)
  Definition ored_n (u t : term) : Prop :=
    ored_inv u t /\ inhabited (normalising t).

  Lemma ored_n_wf : well_founded ored_n.
  Proof.
    intros t; constructor; intros u [o [h]].
    pose proof (normalising_acc t h) as a.
    destruct a as [a]; specialize (a u o); clear o.
    induction a as [u _ IH]; constructor; intros v hv.
    exact (IH v (proj1 hv)).
  Qed.

  (** A step from a normalising term reaches a normalising term. *)
  Lemma normalising_step {t u} : ored t u ->
    inhabited (normalising t) -> inhabited (normalising u).
  Proof.
    intros o [[nf r w]].
    destruct (red_inv r) as [<-|[u' [[o'] [r']]]].
    - exfalso; exact (whnf_nored t u w o).
    - rewrite (ored_det t u u' o o'); constructor.
      exact (Build_normalising _ nf r' w).
  Qed.

  (** A normalising term that does not step is weak-head normal. *)
  Lemma normalising_stuck {t} : inhabited (normalising t) ->
    (forall u, ored t u -> False) -> (whnf t -> False) -> False.
  Proof.
    intros [[nf r w]] n nw.
    destruct (red_inv r) as [<-|[u [[o] _]]]; [exact (nw w)|exact (n u o)].
  Qed.

  Theorem normalising_type t : inhabited (normalising t) -> normalising t.
  Proof.
    intros h.
    pose proof (Acc_intro_generator 40 ored_n_wf t) as a.
    induction a as [t _ IH] in h |- *.
    destruct (ored_dec t) as [[u o]|n].
    - destruct (IH u (conj (inhabits o) h) (normalising_step o h))
        as [nf r w].
      exact (Build_normalising _ nf (red_step t u nf o r) w).
    - destruct (whnf_dec t) as [w|w].
      + exact (Build_normalising _ t (red_refl t) w).
      + exfalso; exact (normalising_stuck h n w).
  Defined. (* data: a normal form in Type, computed by reduction *)

End NormalisationType.
