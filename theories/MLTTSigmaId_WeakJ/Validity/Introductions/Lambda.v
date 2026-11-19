(** Validity of Π types in D2-W, as terms of the universe, and of the
    rules of their terms: abstraction and its congruence, β-reduction,
    application and its congruence, and η (η-expansion, and equality of
    functions that agree on a fresh variable).

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d:
    file theories/Validity/Introductions/Pi.v for Π types, file
    theories/Validity/Introductions/Lambda.v for abstraction, β and η,
    and file theories/Validity/Introductions/Application.v for
    application. The lemmas are generic over the terms and come from
    LibLogRel.ValidityIntroPi and LibLogRel.ValidityIntroLambda, which
    this file re-exports, and from LibLogRel.ValidityIntroApplication
    and LibLogRel.ValidityIntroEta; PiValidU, lamValid, betaValid,
    appValid and etaValid, headline theorems, are restated here and
    proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Import ValidityDef ValidityIntroUniverse.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Escape.

From Loquat.LibLogRel Require Export ValidityIntroPi ValidityIntroLambda.
From Loquat.LibLogRel Require ValidityIntroApplication ValidityIntroEta.

Set Universe Polymorphism.

Lemma PiValidU `{GenericTypingProperties} {Γ Γ' F F' G G'}
  (VΓ : [||-v Γ ≅ Γ'])
  (VF : [ Γ ||-v< one > F ≅ F' | VΓ ])
  (VΓF := validSnoc VΓ VF)
  (VU : [ Γ ||-v< one > U | VΓ ])
  (VU' : [ Γ ,, F ||-v< one > U | VΓF ])
  (VFU : [ Γ ||-v< one > F ≅ F' : U | VΓ | VU ])
  (VGU : [ Γ ,, F ||-v< one > G ≅ G' : U | VΓF | VU' ]) :
  [ Γ ||-v< one > tProd F G ≅ tProd F' G' : U | VΓ | UValid VΓ ].
Proof. exact (ValidityIntroPi.PiValidU VΓ VF VU VU' VFU VGU). Qed.

Section LambdaValid.
Context `{GenericTypingProperties} {Γ Γ' F F' G G' l}
  {VΓ : [||-v Γ ≅ Γ']}
  (VF : [Γ ||-v<l> F ≅ F' | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F ||-v<l> G ≅ G' | VΓF])
  (VΠFG := PiValid VΓ VF VG).

Lemma lamValid {t t'} (Vtt' : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG]) :
  [Γ ||-v<l> tLambda F t : tProd F G | VΓ | VΠFG ].
Proof. exact (ValidityIntroLambda.lamValid VF VG Vtt'). Qed.

Lemma betaValid {t t' a a'} (Vt : [Γ ,, F ||-v<l> t ≅ t' : G | VΓF | VG])
  (Va : [Γ ||-v<l> a ≅ a' : F | VΓ | VF]) :
  [Γ ||-v<l> tApp (tLambda F t) a ≅ t[a..] : G[a..] | VΓ | substS VG Va].
Proof. exact (ValidityIntroLambda.betaValid VF VG Vt Va). Qed.

End LambdaValid.

Lemma appValid `{GenericTypingProperties} {Γ F G t u l}
  {VΓ : [||-v Γ]}
  {VΠFG : [Γ ||-v<l> tProd F G | VΓ]}
  (Vt : [Γ ||-v<l> t : tProd F G | VΓ | VΠFG])
  (Vu : [Γ ||-v<l> u : F | VΓ | _])
  (VGu := substSΠ VΠFG Vu) :
  [Γ ||-v<l> tApp t u : G[u..] | VΓ | VGu].
Proof. exact (ValidityIntroApplication.appValid Vt Vu). Qed.

Section EtaValid.
Context `{GenericTypingProperties}.

Context {Γ F G l}
  {VΓ : [||-v Γ]}
  (VF : [Γ ||-v<l> F | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F ||-v<l> G | VΓF])
  (VΠFG := PiValid VΓ VF VG).

Lemma etaValid {f} (ρ := @wk1 Γ F)
  (Vf : [Γ ||-v<l> f : tProd F G | VΓ | VΠFG ]) :
  [Γ ||-v<l> (tLambda F (eta_expand f)) ≅ f : tProd F G | VΓ | VΠFG].
Proof. exact (ValidityIntroEta.etaValid VF VG Vf). Qed.

End EtaValid.
