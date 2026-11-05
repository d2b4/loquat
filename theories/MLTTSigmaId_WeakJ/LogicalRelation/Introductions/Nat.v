(** Reducibility of the natural numbers of D2-W, of zero and
    successor, and of the recursor applied to reducible arguments.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Nat.v at commit 9ca549d. The
    lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroNat, which this file re-exports;
    natElimRedEq, a headline theorem, is restated here and proved by
    the library's, and elimSuccHypTy_subst, a lemma on this system's
    definition of elimSuccHypTy, stays here.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties, LibLogRel.LogRelIntroNat.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Export LogRelIntroNat.

Set Universe Polymorphism.

(** The substitution of the type of the successor case, by computation
    on this system's definition. *)
Lemma elimSuccHypTy_subst {P} σ :
  elimSuccHypTy P[up_term_term σ] = (elimSuccHypTy P)[σ].
Proof.
  unfold elimSuccHypTy.
  cbn. rewrite shift_up_eq.
  erewrite liftSubstComm.
  rewrite up_liftSubst_eq.
  now rewrite wk1_ren.
  Unshelve. all: tea; constructor.
Qed.

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroNat, which this file re-exports; natElimRedEq,
    a headline theorem, is stated here for this system's logical
    relation. *)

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
