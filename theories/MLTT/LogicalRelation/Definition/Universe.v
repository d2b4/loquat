(** Reducibility of the universe of the MLTT core, with its two type levels,
    and of terms at the universe.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Universe.v at commit 9ca549d.
    The levels and the records are generic over the terms and come
    from LibLogRel.LogRelUniverse, which this file re-exports; the
    records are named here for this system's universe and weak-head
    normal types.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.LogicalRelation.Definition.Prelude,
    LibLogRel.LogRelUniverse, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll.
From Loquat.MLTT.LogicalRelation.Definition Require Import Prelude.
From Loquat.LibLogRel Require Export LogRelUniverse.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** The records are generic over the terms and come from
    LibLogRel.LogRelUniverse; they are named here for this system's
    universe and weak-head normal types. *)
Notation URedTy := (LogRelUniverse.URedTy.URedTy (term := term) (U := U)).
Notation URedTm :=
  (LogRelUniverse.URedTm.URedTm (term := term) (U := U) (isType := isType)).
Notation URedTmEq :=
  (LogRelUniverse.URedTm.URedTmEq (term := term) (U := U) (isType := isType)).

(** ** Reducibility of the universe *)

Module URedTy.

  Definition whredL `{ta : tag} `{!WfType ta} `{!RedType ta} `{WfContext ta} {l} {Γ : context} {A B : term} :
    URedTy l Γ A B -> [Γ |- A ↘ ].
  Proof. intros []; timeout 1 gen_typing. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition whredR `{ta : tag} `{!WfType ta} `{!RedType ta} `{WfContext ta} {l} {Γ : context} {A B : term} :
    URedTy l Γ A B -> [Γ |- B ↘ ].
  Proof. intros []; timeout 1 gen_typing. Defined. (* data: a witness in Type; matches and projections on it reduce *)

End URedTy.


#[program]
Instance URedTyWhRedTy `{GenericTypingProperties} {Γ l} : WhRedTyRel Γ (URedTy l Γ) :=
 {| whredtyL := fun A B RAB => URedTy.whredL RAB ;
    whredtyR := fun A B RAB => URedTy.whredR RAB ;
 |}.
Next Obligation. destruct h; gtyping. Qed.

Notation "[ Γ ||-U< l > A ≅ B ]" := (URedTy l Γ A B) (at level 0, Γ, l, A, B at level 50).

Import EqNotations.

Lemma level_unique `{ta : tag} `{!WfType ta} `{!RedType ta} `{WfContext ta}
  {Γ lA lB l A A' B B'}
  (RA : [Γ ||-U<lA> A ≅ A'])
  (RB : [Γ ||-U<lB> B ≅ B'])
  (RAB : [Γ ||-U<l> A ≅ B]) : RA.(URedTy.level) = RB.(URedTy.level).
Proof.
  (* If we introduce more universes this lemma should still hold because
    RAB entails that A ⤳* U RAB.(level), B ⤳* U RAB.(level)
    also A ⤳* RA.(level) and B ⤳* RB.(level) and by determinism of reduction
    RA.(level) = RAB.(level) = RB.(level)
  *)
  destruct RA as [? []], RB as [? []]; reflexivity.
Qed.

Lemma level_unique' `{ta : tag} `{!WfType ta} `{!RedType ta} `{WfContext ta}
  {Γ lA lB l A A' B B'}
  (RA : [Γ ||-U<lA> A' ≅ A])
  (RB : [Γ ||-U<lB> B' ≅ B])
  (RAB : [Γ ||-U<l> A ≅ B]) : RA.(URedTy.level) = RB.(URedTy.level).
Proof.
  (* If we introduce more universes this lemma should still hold because
    RAB entails that A ⤳* U RAB.(level), B ⤳* U RAB.(level)
    also A ⤳* RA.(level) and B ⤳* RB.(level) and by determinism of reduction
    RA.(level) = RAB.(level) = RB.(level)
  *)
  destruct RA as [? []], RB as [? []]; reflexivity.
Qed.

Module URedTm.

  Definition whred `{ta : tag} `{Typing ta} `{RedTerm ta}
    {l} {Γ : context} {t: term} :
    URedTm l Γ t -> [Γ |- t ↘  U].
  Proof. intros []; gtyping. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition whredL `{ta : tag} `{WfContext ta} `{WfType ta}
    `{Typing ta} `{ConvTerm ta} `{RedType ta} `{RedTerm ta}
    {l} {rec : forall l', l' << l -> RedRel}
    {Γ : context} {t u A B : term} {R : [Γ ||-U<l> A ≅ B]} :
    URedTmEq rec Γ A B R t u -> [Γ |- t ↘  U].
  Proof. intros []; now eapply whred. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition whredR `{ta : tag} `{WfContext ta} `{WfType ta}
    `{Typing ta} `{ConvTerm ta} `{RedType ta} `{RedTerm ta}
    {l} {rec : forall l', l' << l -> RedRel}
    {Γ : context} {t u A B : term} {R : [Γ ||-U<l> A ≅ B]} :
    URedTmEq rec Γ A B R t u -> [Γ |- u ↘  U].
  Proof. intros []; now eapply whred. Defined. (* data: a witness in Type; matches and projections on it reduce *)

End URedTm.

Notation "[ R | Γ ||-U t ≅ u : A | l ]" := (URedTmEq R Γ A _ l t u) (at level 0, R, Γ, t, u, A, l at level 50).
Notation "[ R | Γ ||-U t ≅ u : A ≅ B | l ]" := (URedTmEq R Γ A B l t u) (at level 0, R, Γ, t, u, A, B, l at level 50).

Instance URedTmWhRed `{GenericTypingProperties} {Γ l} : WhRedTm Γ U (URedTm l Γ) :=
  fun t => URedTm.whred.
