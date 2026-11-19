(** Reducibility of the natural numbers, of zero and successor, and of
    the recursor applied to reducible arguments, and of the empty type
    and of its eliminator applied to reducible arguments; of the
    codomain of a Π type at a reducible argument and of applications of
    reducible functions to reducible arguments; and of Σ types: the
    projections of reducible terms are reducible, pairs of reducible
    components are reducible, and η holds for reducible terms of Σ
    types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Introductions/Nat.v and Empty.v (the first
    part), Application.v (the part on application) and Sigma.v (the
    rest) at commit 9ca549d. The lemmas are generic over the terms and
    come from LibLogRel.LogRelIntroNat, LibLogRel.LogRelIntroEmpty,
    LibLogRel.LogRelIntroApplication, LibLogRel.LogRelIntroSigma (up to
    sndRed) and LibLogRel.LogRelIntroSigmaPair (from pairFstRed to the
    end), which this file re-exports; natElimRedEq, emptyElimRedEq,
    appcongTerm, sndRed, sigEtaRed and pairCongRed, headline theorems,
    are restated here and proved by the library's. The refolding of
    substitution is added by redefining the refolding step instead of
    with the Smpl plugin, after the first part.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Export LogRelIntroNat LogRelIntroEmpty.
From Loquat.LibLogRel Require Export LogRelIntroApplication LogRelIntroSigma
  LogRelIntroSigmaPair.

Set Universe Polymorphism.

(** * The natural numbers and the empty type *)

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

(** * Application *)

Ltac fold_subst_term := fold subst_term in *.

Ltac refold_step ::= first
  [ progress change_well_wk | progress fold_wk_ren
  | progress change_autosubst | progress fold_autosubst
  | progress fold_subst_term ].

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroApplication, which this file re-exports;
    appcongTerm, a headline theorem, is stated here for this system's
    logical relation. *)

Theorem appcongTerm `{GenericTypingProperties} {Γ t t' u u' F F' G G' l l'}
  (RΠ : [Γ ||-<l> tProd F G ≅ tProd F' G'])
  {RF : [Γ ||-<l'> F ≅ F']}
  (Rtt' : [Γ ||-<l> t ≅ t' : tProd F G | RΠ])
  (Ruu' : [Γ ||-<l'> u ≅ u' : F | RF ])
  (RGu : [Γ ||-<l'> G[u..] ≅ G'[u'..]]) :
    [Γ ||-<l'> tApp t u ≅ tApp t' u' : G[u..] | RGu].
Proof. exact (LogRelIntroApplication.appcongTerm RΠ Rtt' Ruu' RGu). Qed.

(** * Σ types *)

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroSigma and LibLogRel.LogRelIntroSigmaPair, which
    this file re-exports; sndRed, sigEtaRed and pairCongRed, headline
    theorems, are stated here for this system's logical relation. *)

Theorem sndRed `{GenericTypingProperties} {l Δ F F' G G'} {p p'}
  (RΣ : [Δ ||-<l> tSig F G ≅ tSig F' G'])
  (RΣn := LRSig' (normRedΣ RΣ))
  (Rp : [Δ ||-<l> p ≅ p' : _ | RΣn])
  (RGfstp : [Δ ||-<l> G[(tFst p)..] ≅ G'[(tFst p')..]]) :
  [Δ ||-<l> tSnd p ≅ tSnd p' : _ | RGfstp].
Proof. exact (LogRelIntroSigma.sndRed RΣ Rp RGfstp). Qed.

Theorem sigEtaRed `{GenericTypingProperties} {Γ A A' B B' l p p'}
  (RΣ0 : [Γ ||-<l> tSig A B ≅ tSig A' B'])
  (RΣn := normRedΣ RΣ0)
  (RΣ := LRSig' RΣn)
  (RA : [Γ ||-<l> A ≅ A'])
  (RBfst : [Γ ||-<l> B[(tFst p)..] ≅ B'[(tFst p')..]])
  (Rp : [Γ ||-<l> p : _ | RΣ])
  (Rp' : [Γ ||-<l> p' : _ | RΣ])
  (Rfstpp' : [Γ ||-<l> tFst p ≅ tFst p' : _ | RA])
  (Rsndpp' : [Γ ||-<l> tSnd p ≅ tSnd p' : _ | RBfst]) :
  [Γ ||-<l> p ≅ p' : _ | RΣ].
Proof.
  exact (LogRelIntroSigmaPair.sigEtaRed RΣ0 RA RBfst Rp Rp' Rfstpp' Rsndpp').
Qed.

Theorem pairCongRed `{GenericTypingProperties} {Γ A A' B B' a a' b b' l}
  (RΣ0 : [Γ ||-<l> tSig A B ≅ tSig A' B'])
  (RΣ := normRedΣ RΣ0)
  (RΣ' := LRSig' RΣ)
  (RA : [Γ ||-<l> A ≅ A'])
  (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
  (Ra : [Γ ||-<l> a ≅ a' : A | RA])
  (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
  [Γ ||-<l> tPair A B a b ≅ tPair A' B' a' b' : _ | RΣ'].
Proof. exact (LogRelIntroSigmaPair.pairCongRed RΣ0 RA RBa Ra Rb). Qed.
