(** Weak-head normal forms of D5 computed in [Type]. D5's normalisation
    is an [inhabited] statement, since its logical relation is in
    [Prop]. Neutrality, weak-head normality and one-step reduction are
    decidable and reduction is deterministic, so a term known to
    normalise is accessible for reduction, and recursion on that
    accessibility computes its normal form, without axioms. Every
    well-formed type and well-typed term then normalises in [Type].
    The normal form computes by [vm_compute]: the proofs are
    transparent, and the recursion is guarded by [Acc_intro_generator]
    on [ored_n], reduction between normalising terms, which is
    well-founded without a premise; the guard's layers stand in for
    the opaque accessibility proof.

    Source: Written here, following the Type-valued normalisation of
    LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet,
    Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Normalisation, as adapted for D2 in
    MLTTSigmaId.TypingProperties.Normalisation.

    The file is D3's MLTTUniverses.TypingProperties.NormalisationType,
    unchanged but for its imports, which give D5's terms and reduction.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT; written here. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  NormalisationDefinition Normalisation.

Import DeclarativeTypingData.

(** ** Decidability of normal forms and of one step of reduction *)

Lemma whne_dec t : whne t + (whne t -> False).
Proof.
  induction t.
  all: repeat match goal with IH : whne ?t + _ |- _ => destruct IH end.
  all: try solve [left; constructor; assumption].
  all: try solve [right; intros h; inversion h; subst; eauto].
  all: try solve [destruct (isLift t) eqn:e;
    [right; intros h; inversion h; congruence | left; now constructor]].
Defined. (* computes: a decider, run by reduction *)

Lemma whnf_dec t : whnf t + (whnf t -> False).
Proof.
  destruct (whne_dec t) as [w|w]; [left; now constructor|].
  destruct t; try solve [left; constructor].
  all: right; intros h; inversion h; eauto.
Defined. (* computes: a decider, run by reduction *)

Lemma ored_dec t : (∑ u, [t ⤳ u]) + (forall u, [t ⤳ u] -> False).
Proof.
  induction t.
  all: try solve [right; intros ? h; inversion h].
  (** A step of the argument in head position is a step of the term. *)
  all: try match goal with IH : (∑ _, [?x ⤳ _]) + _ |- _ =>
    destruct IH as [[x' hx]|hx]; [left; eexists; now constructor|] end.
  (** Otherwise the term steps only if it is a redex. *)
  all: match goal with hx : forall u, [?x ⤳ u] -> False |- _ => destruct x end.
  all: try solve [left; eexists; now constructor].
  all: try solve [right; intros ? h; inversion h; subst; eauto].
  destruct (whne_dec t) as [w|w].
  - left; eexists; now apply elLift.
  - right; intros ? h; inversion h; subst; eauto.
Defined. (* computes: a decider, run by reduction *)

(** ** Normal forms from normalisation in [Prop] *)

Definition ored_inv (u t : term) : Prop := inhabited ([t ⤳ u]).

Lemma normalising_acc t : normalising t -> Acc ored_inv t.
Proof.
  intros [nf r w]; induction r as [|t t' nf o r IH].
  - constructor; intros u [h]; exfalso; now eapply whnf_nored.
  - constructor; intros u [h].
    rewrite <- (ored_det o h); now apply IH.
Qed.

(** Reduction restricted to normalising terms is well-founded; guarded
    by [Acc_intro_generator], recursion on it computes. *)
Definition ored_n (u t : term) : Prop :=
  ored_inv u t /\ inhabited (normalising t).

Lemma ored_n_wf : well_founded ored_n.
Proof.
  intros t; constructor; intros u [o [h]].
  pose proof (normalising_acc t h) as a.
  destruct a as [a]; specialize (a u o); clear o.
  induction a as [u _ IH]; constructor; intros v hv; exact (IH v (proj1 hv)).
Qed.

Theorem normalising_type t : inhabited (normalising t) -> normalising t.
Proof.
  intros h.
  pose proof (Acc_intro_generator 40 ored_n_wf t) as a.
  induction a as [t _ IH] in h |- *.
  destruct (ored_dec t) as [[u o]|n].
  - assert (hu : inhabited (normalising u)).
    { destruct h as [[nf r w]]; constructor.
      destruct r as [|t t' nf o' r].
      + exfalso; now eapply whnf_nored.
      + rewrite (ored_det o o'); now exists nf. }
    destruct (IH u (conj (inhabits o) h) hu) as [nf r w].
    exists nf; [now econstructor|exact w].
  - destruct (whnf_dec t) as [w|w].
    + exists t; [constructor|exact w].
    + exfalso; destruct h as [[nf r w']].
      destruct r as [|t t' nf o' r]; [exact (w w')|exact (n _ o')].
Defined. (* data: a normal form in Type, computed by reduction *)

Corollary ty_norm_type {Γ A} : [Γ |- A] -> normalising A.
Proof.
  intros h; exact (normalising_type _ (ty_norm h)).
Defined. (* data: a normal form in Type, computed by reduction *)

Corollary tm_norm_type {Γ A t} : [Γ |- t : A] -> normalising t.
Proof.
  intros h; exact (normalising_type _ (tm_norm h)).
Defined. (* data: a normal form in Type, computed by reduction *)
