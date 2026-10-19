(** Consistency of D2-W: no closed term inhabits the empty type. The
    translation into D2 sends such a term to one of D2, which has none.

    Source: Written here.

    System: MLTTSigmaId_WeakJ_to_MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.DeclarativeTyping, MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId.TypingProperties.Consistency,
    MLTTSigmaId_WeakJ_to_MLTTSigmaId.Syntax,
    MLTTSigmaId_WeakJ_to_MLTTSigmaId.Typing.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.TypingProperties Require Consistency.
From Loquat.MLTTSigmaId_WeakJ_to_MLTTSigmaId Require Syntax Typing.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import DeclarativeTyping DeclarativeInstances.

Import DeclarativeTypingData.

Theorem consistency_closed t : [ε |-[de] t : tEmpty] -> False.
Proof.
  intros Ht.
  apply (Consistency.consistency_closed (Syntax.tr t)).
  destruct Typing.tr_typing as (_ & _ & Htm & _).
  exact (Htm _ _ _ Ht).
Qed.
