(** Consistency of D3: no neutral term is typed in the empty context,
    so no closed term inhabits the empty type.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationConsequences.v at commit
    9ca549d, its section Consistency. LogRel-Coq normalises the term
    and types its normal form by subject reduction; here the
    fundamental lemma at the declarative instance relates the term at
    the empty type, and the relation there gives a typed neutral
    directly.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.DeclarativeTyping, MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.DeclarativeInduction,
    MLTTUniverses.TypingProperties.WeakDeclarativeInstance,
    MLTTUniverses.LogicalRelation.Definition.Def,
    MLTTUniverses.LogicalRelation.Inversion,
    MLTTUniverses.Validity.Validity, MLTTUniverses.Validity.Escape,
    MLTTUniverses.Fundamental.Definitions,
    MLTTUniverses.Fundamental.Fundamental.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTUniverses.TypingProperties Require Import
  WeakDeclarativeInstance.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import Inversion.
From Loquat.MLTTUniverses.Validity Require Import Validity Escape.
From Loquat.MLTTUniverses.Fundamental Require Import Definitions Fundamental.

Import DeclarativeTypingData WeakDeclarativeTypingProperties
  WeakDeclarativeTypingData.

(** No neutral is typed in the empty context: generation takes each
    eliminator to its neutral argument, down to a variable, which the
    empty context does not have. *)
Lemma no_neutral_empty_ctx {A t} : whne t -> [ε |-[ de ] t : A] -> False.
Proof.
  intros wh; induction wh in A |- *; intros h;
    destruct (_termGen _ _ _ h) as [? [hg _]]; cbn in hg.
  all: try contradiction;
    try (destruct hg as [? [_ _ hin]]; inversion hin; fail).
  all: prod_hyp_splitter; eauto.
Qed.

(** No closed term inhabits the empty type. *)
Theorem consistency {t} : [ε |-[ de ] t : tEmpty] -> False.
Proof.
  intros h.
  destruct (Fundamental (H := DeclarativeTypingProperties))
    as (_ & _ & hfund & _ & _).
  destruct (hfund _ _ _ h) as [l hv].
  destruct (VTmEq_RedTmEq hv) as [R [hR ht]].
  apply LogRel_empty_inv in hR; apply hR in ht.
  destruct ht as [nfL nfR _ _ tyL _ eq].
  exact (no_neutral_empty_ctx (convneu_whne eq) tyL).
Qed.
