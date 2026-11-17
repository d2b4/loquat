(** Weak-head normal forms of D5 computed in [Type]. D5's normalisation
    is an [inhabited] statement, since its logical relation is in
    [Prop]. Neutrality, weak-head normality and one-step reduction are
    decidable and reduction is deterministic, so a term known to
    normalise is accessible for reduction, and recursion on that
    accessibility computes its normal form, without axioms. Every
    well-formed type and well-typed term then normalises in [Type].
    The recursion, and its guard by [Acc_intro_generator] so that the
    normal form computes by [vm_compute], are LibLogRel's
    NormalisationType, generic over the terms; this file gives the
    deciders of one step and of weak-head normality, by induction on
    the terms.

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
From Loquat.LibLogRel Require NormalisationType.

Import DeclarativeTypingData.

(** ** Decidability of normal forms and of one step of reduction *)

(** The argument in head position of an eliminator, the only subterm
    whose neutrality or step the deciders below look at: an
    application's function, and every other eliminator's last argument.
    The deciders recurse on it alone, by [fix], and not by [induction]
    on the term: under the call-by-value strategy of [vm_compute], an
    induction principle evaluates the hypotheses for every subterm
    first, which made each step cost the size of the term, and weak-head
    normalisation quadratic in it (docs/experiments/decider-timing.md,
    batch 2). *)
Ltac head_arg t :=
  lazymatch t with
  | tApp ?x _ => x
  | _ ?x => x
  end.

Lemma whne_dec t : whne t + (whne t -> False).
Proof.
  revert t; fix IH 1; intros t; destruct t.
  all: try solve [left; constructor].
  all: try solve [right; intros h; inversion h].
  all: lazymatch goal with |- whne ?t + _ =>
    let x := head_arg t in destruct (IH x) as [w|w]; clear IH end.
  all: try solve [right; intros h; inversion h; subst; eauto].
  all: try solve [left; now constructor].
  destruct (isLift t) eqn:e;
    [right; intros h; inversion h; congruence | left; now constructor].
Defined. (* computes: a decider, run by reduction *)

Lemma whnf_dec t : whnf t + (whnf t -> False).
Proof.
  destruct (whne_dec t) as [w|w]; [left; now constructor|].
  destruct t; try solve [left; constructor].
  all: right; intros h; inversion h; eauto.
Defined. (* computes: a decider, run by reduction *)

Lemma ored_dec t : (∑ u, [t ⤳ u]) + (forall u, [t ⤳ u] -> False).
Proof.
  revert t; fix IH 1; intros t; destruct t.
  all: try solve [right; intros ? h; inversion h].
  (** A step of the argument in head position is a step of the term. *)
  all: lazymatch goal with |- (∑ _, [?t ⤳ _]) + _ =>
    let x := head_arg t in destruct (IH x) as [[x' hx]|hx]; clear IH;
    [left; eexists; now constructor|] end.
  (** Otherwise the term steps only if it is a redex. *)
  all: match goal with hx : forall u, [?x ⤳ u] -> False |- _ => destruct x end.
  all: try solve [left; eexists; now constructor].
  all: try solve [right; intros ? h; inversion h; subst; eauto].
  destruct (whne_dec t) as [w|w].
  - left; eexists; now apply elLift.
  - right; intros ? h; inversion h; subst; eauto.
Defined. (* computes: a decider, run by reduction *)

(** ** Normal forms from normalisation in [Prop] *)

(** LibLogRel's, at this system's reduction: its closure's constructors
    and induction principle, and the deciders above. *)
Definition normalising_type t : inhabited (normalising t) -> normalising t :=
  Loquat.LibLogRel.NormalisationType.normalising_type
    (@redIdAlg) (@redSuccAlg)
    (fun P => RedClosureAlg_ind (fun t v _ => P t v))
    whnf_nored (@ored_det) ored_dec whnf_dec t.

Corollary ty_norm_type {Γ A} : [Γ |- A] -> normalising A.
Proof.
  intros h; exact (normalising_type _ (ty_norm h)).
Defined. (* data: a normal form in Type, computed by reduction *)

Corollary tm_norm_type {Γ A t} : [Γ |- t : A] -> normalising t.
Proof.
  intros h; exact (normalising_type _ (tm_norm h)).
Defined. (* data: a normal form in Type, computed by reduction *)
