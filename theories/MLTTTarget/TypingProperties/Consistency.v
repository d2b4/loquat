(** Consistency and canonicity of D5 in the empty context, with no
    axiom assumed: no neutral is typed in the empty context, so no
    closed term inhabits the empty type, every closed natural number
    is convertible to a numeral, and every closed boolean to [tTrue]
    or [tFalse]. D5's logical relation is in [Prop], so the
    conversions come out under [inhabited]. Under the axioms of
    univalence and resizing, which a closed term of D5 may not use,
    consistency waits on a model (docs/system-map.md, D4 and D5).

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationConsequences.v at commit
    9ca549d, its sections Consistency and Canonicity, by the logical
    relation as MLTTUniverses.TypingProperties.Consistency and
    Canonicity are: the fundamental lemma relates a closed term at its
    type, and LibLogRel's ConsistencyProp turns the relation at the
    empty type and at ℕ into the conclusions. The canonicity of
    booleans, which LogRel-Coq does not have, is written here, from
    the relation at the booleans.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget.TypingProperties Require Import
  DeclarativeBoundaries WeakDeclarativeInstance.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Inversion.
From Loquat.MLTTTarget.Validity Require Import Validity Escape.
From Loquat.MLTTTarget.Fundamental Require Import Definitions Fundamental.
From Loquat.LibLogRel Require ConsistencyProp.

Import DeclarativeTypingData WeakDeclarativeTypingProperties
  WeakDeclarativeTypingData.

(** No neutral is typed in the empty context: generation takes each
    eliminator, of booleans and sums as of the others, to its neutral
    argument, down to a variable, which the empty context does not
    have. *)
Lemma no_neutral_empty_ctx {A t} : whne t -> [ε |-[ de ] t : A] -> False.
Proof.
  intros wh; induction wh in A |- *; intros h;
    destruct (_termGen _ _ _ h) as [? [hg _]]; cbn in hg.
  all: try contradiction;
    try (destruct hg as [? [_ _ hin]]; inversion hin; fail).
  all: prod_hyp_splitter; eauto.
Qed.

(** A closed term is reducible at its type, by the fundamental lemma;
    the relation at a type, by the inversions of the logical relation,
    is the one each conclusion below reads. *)
Lemma closed_reducible {A t} : [ε |-[ de ] t : A] ->
  exists l R, LogRel l ε A A R /\ R t t.
Proof.
  intros h.
  destruct (Fundamental (H := DeclarativeTypingProperties))
    as (_ & _ & hfund & _ & _).
  destruct (hfund _ _ _ h) as [l hv].
  destruct (VTmEq_RedTmEq hv) as [R [hR ht]].
  now exists l, R.
Qed.

(** The library's hypotheses at the declarative rules: no neutral is
    typed in the empty context, and a reduction gives a conversion. *)
Local Notation no_neu :=
  (fun _ _ _ hty hne => no_neutral_empty_ctx (convneu_whne hne) hty).
Local Notation Canon X := (X no_neu wfc_nil (fun _ _ h => RedConvTeC h)).

(** No closed term inhabits the empty type. *)
Theorem consistency {t} : [ε |-[ de ] t : tEmpty] -> False.
Proof.
  apply (ConsistencyProp.consistency_prop no_neu); intros u h.
  destruct (closed_reducible h) as (l & R & hR & hu).
  exact (proj1 (LogRel_empty_inv hR _ _) hu).
Qed.

(** Every closed natural number is convertible to a numeral. *)
Theorem nat_canonicity {t} : [ε |-[ de ] t : tNat] ->
  exists n : nat, inhabited ([ε |-[ de ] t ≅ Nat.iter n tSucc tZero : tNat]).
Proof.
  apply (Canon ConsistencyProp.nat_canonicity_prop); intros u h.
  destruct (closed_reducible h) as (l & R & hR & hu).
  exact (proj1 (LogRel_nat_inv hR _ _) hu).
Qed.

(** Every closed boolean is convertible to [tTrue] or to [tFalse]: it
    reduces to a weak-head normal form related to itself at the
    booleans, which is one of them or a neutral, and no neutral is
    typed in the empty context. *)
Theorem bool_canonicity {t} : [ε |-[ de ] t : tBool] ->
  inhabited ([ε |-[ de ] t ≅ tTrue : tBool]) \/
  inhabited ([ε |-[ de ] t ≅ tFalse : tBool]).
Proof.
  intros h.
  destruct (closed_reducible h) as (l & R & hR & ht).
  apply (proj1 (LogRel_bool_inv hR _ _)) in ht.
  destruct ht as [nfL nfR redL _ eq prop].
  pose proof (RedConvTeC (tmr_wf_red redL)) as hred.
  destruct prop as [| |n n' hty _ hne].
  - left; constructor; etransitivity; [exact hred|].
    now eapply convtm_true, wfc_nil.
  - right; constructor; etransitivity; [exact hred|].
    now eapply convtm_false, wfc_nil.
  - exfalso; exact (no_neutral_empty_ctx (convneu_whne hne) hty).
Qed.
