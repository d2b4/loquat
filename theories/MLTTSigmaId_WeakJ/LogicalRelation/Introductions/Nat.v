(** Reducibility of the natural numbers of D2-W, of zero and
    successor, and of the recursor applied to reducible arguments; then
    reducibility of the empty type, and of its eliminator applied to
    reducible arguments.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Nat.v and Empty.v at commit
    9ca549d. The lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroNat and LibLogRel.LogRelIntroEmpty, which this
    file re-exports; natElimRedEq and emptyElimRedEq, headline
    theorems, are restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Export LogRelIntroNat LogRelIntroEmpty.

Set Universe Polymorphism.

(** The natural numbers. The lemmas are generic over the terms and
    come from LibLogRel.LogRelIntroNat, which this file re-exports;
    natElimRedEq, a headline theorem, is stated here for this system's
    logical relation. *)

Section NatElimRedEq.
  Context `{GenericTypingProperties} {Γ l P Q hs hs' hz hz'}
    (NN : [Γ ||-Nat tNat ≅ tNat])
    (RN := LRNat_ _ NN)
    (WtP : [Γ ,, tNat |- P])
    (WtQ : [Γ ,, tNat |- Q])
    (eqPQ : [Γ,, tNat |- P ≅ Q])
    (RPQext : forall n n' (Rn : [Γ ||-<l> n ≅ n' : _ | RN]),
      [Γ ||-<l> P[n..] ≅ Q[n'..]])
    (RPQz := RPQext _ _ zeroRed)
    (Rhz : [Γ ||-<l> hz ≅ hz' : _ | RPQz])
    (RPQs : [Γ ||-<l> elimSuccHypTy P ≅ elimSuccHypTy Q])
    (Rhs : [Γ ||-<l> hs ≅ hs' : _ | RPQs ]) .

  Theorem natElimRedEq :
    (forall n n' (Rnn' : [Γ ||-<l> n ≅ n' : _ | RN]),
      [Γ ||-<l> tNatElim P hz hs n ≅ tNatElim Q hz' hs' n' : _ | RPQext _ _ Rnn' ]).
  Proof. intros; now eapply LogRelIntroNat.natElimRedEq. Qed.
End NatElimRedEq.

(** The empty type, after LogRel-Coq's
    theories/LogicalRelation/Introductions/Empty.v. The lemmas are
    generic over the terms and come from LibLogRel.LogRelIntroEmpty,
    which this file re-exports; emptyElimRedEq, a headline theorem, is
    stated here for this system's logical relation. *)

Section EmptyElimRedEq.
  Context `{GenericTypingProperties} {Γ l P Q}
    (wfΓ : [|- Γ])
    (NN : [Γ ||-Empty tEmpty ≅ tEmpty])
    (RN := LREmpty_ _ NN)
    (WtP : [Γ,, tEmpty |- P])
    (WtQ : [Γ,, tEmpty |- Q])
    (eqPQ : [Γ,, tEmpty |- P ≅ Q])
    (RPQext : forall n n', [Γ ||-<l> n ≅ n' : _ | RN] -> [Γ ||-<l> P[n..] ≅ Q[n'..]]).

  Theorem emptyElimRedEq n n' (Rnn' : [Γ ||-<l> n ≅ n' : _ | RN]) :
    [Γ ||-<l> tEmptyElim P n ≅ tEmptyElim Q n' : _ | RPQext _ _ Rnn' ].
  Proof. now eapply LogRelIntroEmpty.emptyElimRedEq. Qed.
End EmptyElimRedEq.
