(** Reducibility of pairs: their projections compute to their
    components, η holds for reducible terms of Σ types, and pairs of
    reducible components are reducible.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Sigma.v at commit 9ca549d, from
    pairFstRed to the end; the lemmas before it are in
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Sigma.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Universe, .Poly, .Sigma.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions Require Import Universe Poly Sigma.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section SigmaPair.

Context `{GenericTypingProperties}.
Import LogRelSig.SigRedTmEq(nf, red, ispair, redL, redR, eq, eqFst, eqSnd).

Lemma pairFstRed {Γ A A' B B' a a' b b' l}
  (RA : [Γ ||-<l> A ≅ A'])
  (RB : [Γ ,, A ||-<l> B ≅ B'])
  (WtB' : [Γ ,, A' |- B'])
  (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
  (Ra : [Γ ||-<l> a ≅ a' : A | RA])
  (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
  [Γ ||-<l> tFst (tPair A B a b) ≅ tFst (tPair A' B' a' b') : _ | RA].
Proof.
  escape.
  eapply redSubstTmEq; tea.
  1,2: eapply redtm_fst_beta; tea; now eapply ty_conv.
Qed.

Lemma pairFstRed' {Γ A A' B B' a a' b b' l}
  (RA : [Γ ||-<l> A ≅ A'])
  (RB : [Γ ,, A ||-<l> B ≅ B'])
  (WtB' : [Γ ,, A' |- B'])
  (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
  (Ra : [Γ ||-<l> a ≅ a' : A | RA])
  (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
  [Γ ||-<l> tFst (tPair A B a b) ≅ tFst (tPair A' B' a' b') : _ | RA]
  × [Γ ||-<l> tFst (tPair A B a b) ≅ a : _ | lrefl RA]
  × [Γ ||-<l> tFst (tPair A' B' a' b') ≅ a' : _ | urefl RA ].
Proof.
  escape.
  eapply redSubstTmEq'; tea.
  1,2: eapply redtm_fst_beta; tea; now eapply ty_conv.
Qed.

Lemma pairSndRed {Γ A A' B B' a a' b b' l}
  (RA : [Γ ||-<l> A ≅ A'])
  (RB : [Γ ,, A ||-<l> B ≅ B'])
  (WtB' : [Γ ,, A' |- B'])
  (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
  (RBfst : [Γ ||-<l> B[(tFst (tPair A B a b))..] ≅ B'[(tFst (tPair A' B' a' b'))..]])
  (RBfsta : [Γ ||-<l> B[a..] ≅ B[(tFst (tPair A B a b))..]])
  (Ra : [Γ ||-<l> a ≅ a' : A | RA])
  (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
  [Γ ||-<l> tSnd (tPair A B a b) ≅ tSnd (tPair A' B' a' b') : _ | RBfst ].
Proof.
  escape.
  eapply redSubstTmEq; tea.
  1: now eapply irrLRConv.
  1,2: eapply redtm_snd_beta; tea; now eapply ty_conv.
Qed.


Lemma sigEtaRed {Γ A A' B B' l p p'}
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
  pose proof (redTmFwd' Rp) as [Rpnf _ _ _ _]; pose proof (Rpnf1 := fstRed _ RA Rpnf).
  pose proof (redTmFwd' Rp') as [Rpnf' _ _ _ _]; pose proof (Rpnf1' := fstRed _ RA Rpnf').
  unshelve eapply (build_sigRedTmEq' _ Rp.(redL) Rp'.(redL)).
  - transitivity (tFst p); [symmetry|transitivity (tFst p')]; now eapply irrLR.
  - pose proof (RBB' := instKripkeSubst RΣn.(PolyRed.posRed)).
    pose proof (RB := instKripkeSubst (kripkeLRlrefl RΣn.(PolyRed.posRed))).
    pose proof (RB' := instKripkeSubst (kripkeLRurefl RΣn.(PolyRed.posRed))).
    pose proof (RBpnf1 := RBB' _ _ _ Rpnf1); pose proof (sndRed _ Rpnf RBpnf1).
    pose proof (RBpnf1' := RBB' _ _ _ Rpnf1'); pose proof (sndRed _ Rpnf' RBpnf1').
    cbn in *; eapply irrLR.
    eapply ((transLR _ _).(transRedTm) _ (tSnd p)).
    1: symmetry; eapply irrLRConv; tea; exact (RB _ _ _ Rpnf1).
    eapply ((transLR _ _).(transRedTm) _ (tSnd p')); tea.
    eapply irrLRConv; [|tea].
    eapply RBB', urefl; tea.
    Unshelve.
    3: eapply RB', urefl; tea.
    eapply RB; now symmetry.
Qed.


Lemma mkPair_isLRPair {Γ A A' A1 B B' B1 a1 b1 l}
  (RΣ0 : [Γ ||-<l> tSig A B ≅ tSig A' B'])
  (RΣ := normRedΣ RΣ0)
  (RA1 : [Γ ||-<l> A ≅ A1])
  (RB1 : [Γ ||-<l> B[a1..] ≅ B1[a1..]])
  (Ra1 : [Γ ||-<l> a1 : _ | RA1])
  (Rb1 : [Γ ||-<l> b1 : _ | RB1])
: isLRPair RΣ (tPair A1 B1 a1 b1).
Proof.
  escape.
  unshelve eapply PairLRPair; tea; intros.
  - now unshelve now eapply irrLR, wkLR.
  - now unshelve now eapply irrLREq, wkLR; tea; rewrite subst_ren_subst_mixed.
Qed.

Definition pairSigRedTm {Γ A A' A1 B B' B1 a1 b1 l}
  (RΣ0 : [Γ ||-<l> tSig A B ≅ tSig A' B'])
  (RΣ1 : [Γ ||-<l> tSig A B ≅ tSig A1 B1])
  (RΣ := normRedΣ RΣ0)
  (Ra1 : [Γ ||-<l> a1 : _ | redΣdom RΣ0])
  (Rb1 : [Γ ||-<l> b1 : _ | redΣcodfst RΣ0 Ra1])
: SigRedTm RΣ (tPair A1 B1 a1 b1).
Proof.
  exists (tPair A1 B1 a1 b1); pose proof (RA := redΣdom RΣ1);
    pose proof (RB := redΣcodfst RΣ1 (fst (irrLR _ RA _ _) Ra1)).
  + eapply redtmwf_refl; cbn.
    assert (wfΓ : [|- Γ]) by (escape ; gtyping).
    assert [_ ||-<l> a1 : _ | urefl RA ] by now eapply irrLRConv.
    pose proof (instKripkeFamConv wfΓ (normRedΣ RΣ1).(PolyRed.posRed)).
    assert [_ ||-<l> b1 : _ | urefl RB ] by now eapply irrLRConv.
    escape.
    eapply ty_conv; [ eapply ty_pair; tea| now symmetry].
  + now unshelve now eapply mkPair_isLRPair; eapply irrLR.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma pairCongRed {Γ A A' B B' a a' b b' l}
  (RΣ0 : [Γ ||-<l> tSig A B ≅ tSig A' B'])
  (RΣ := normRedΣ RΣ0)
  (RΣ' := LRSig' RΣ)
  (RA : [Γ ||-<l> A ≅ A'])
  (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
  (Ra : [Γ ||-<l> a ≅ a' : A | RA])
  (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
  [Γ ||-<l> tPair A B a b ≅ tPair A' B' a' b' : _ | RΣ'].
Proof.
  assert (wfΓ : [|-Γ]) by (escape; gtyping).
  pose proof (convtyB := redΣcod RΣ').
  pose proof (wtB' := escape (symmetry (instKripkeFamConv wfΓ RΣ.(PolyRed.posRed)))).
  unshelve epose proof (pairFstRed' RA convtyB wtB' RBa Ra Rb) as (ff'&fa&fa').
  pose proof (RBconv := instKripkeSubst (kripkeLRlrefl RΣ.(PolyRed.posRed)) RA (fst (irrLR _ _ _ _) fa)).

  unshelve eapply build_sigRedTmEq'.
  + unshelve eapply pairSigRedTm; eapply lrefl; tea; now eapply irrLR.
  + unshelve eapply pairSigRedTm; tea; eapply urefl. now eapply irrLR.
    eapply irrLRConv; tea; eapply (instKripkeSubst (kripkeLRlrefl RΣ.(PolyRed.posRed)) RA Ra).
  + cbn; eapply irrLR, pairFstRed; tea.
  + unshelve now cbn; eapply irrLR; eapply pairSndRed; tea; symmetry.
    now eapply (instKripkeSubst RΣ.(PolyRed.posRed)).
Qed.

End SigmaPair.
