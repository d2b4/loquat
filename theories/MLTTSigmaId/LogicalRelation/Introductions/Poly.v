(** Reducibility of a type former with one parameter and one family,
    such as Π, from a reducible polynomial of its domain and codomain.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Poly.v at commit 9ca549d.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId.LogicalRelation,
    MLTTSigmaId.LogicalRelation.Properties.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section PolyValidity.

  Context `{GenericTypingProperties}.

  Lemma mkParamRedTy {T}
    (wtyT : forall Γ A B, [Γ |- A] -> [Γ,, A |- B] -> [Γ |- T A B])
    (convT : forall Γ A A' B B', [Γ |- A] -> [Γ |- A ≅ A'] -> [Γ,, A |- B ≅ B'] -> [Γ |- T A B ≅ T A' B'])
    {Γ l A A' B B'} (wfΓ : [|-Γ]) (PA : PolyRed Γ l A A' B B') :
    ParamRedTy T Γ l (T A B) (T A' B').
  Proof.
    pose proof (instKripke wfΓ PA.(PolyRed.shpRed)).
    pose proof (instKripkeFam wfΓ PA.(PolyRed.posRed)).
    pose proof (instKripkeFamConv wfΓ PA.(PolyRed.posRed)).
    escape.
    exists A A' B B'; tea.
    1,2: econstructor; tea; eapply redtywf_refl; eauto.
    eauto.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

End PolyValidity.
