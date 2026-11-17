(** Escape for validity in D2-W: valid contexts are well
    formed, the identity substitution is valid, and valid types and
    terms are reducible and well typed; with weakening, closure under
    expansion and single substitution of valid types and terms; and
    the validity of variables.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d, from soundCtxId to
    the end. The lemmas are generic over the terms and come from
    LibLogRel.ValidityEscape, which this file re-exports; wkValidTm,
    escapeValidTm and substSTm, headline theorems, are restated here
    and proved by the library's. The validity of variables, varnValid,
    a headline theorem, follows file
    theories/Validity/Introductions/Var.v at the same commit, and is
    proved by LibLogRel.ValidityIntroVar's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity.
From Loquat.LibLogRel Require Export ValidityEscape.
From Loquat.LibLogRel Require ValidityIntroVar.

Set Universe Polymorphism.

Section Escape.
Context `{GenericTypingProperties}.

Lemma wkValidTm {l Γ Γ' Δ Δ' A A' t u} (ρ : Δ ≤ Γ)
  (VΓ : [||-v Γ ≅ Γ'])
  (VΔ : [||-v Δ ≅ Δ'])
  (VA : [Γ ||-v<l> A ≅ A' | VΓ])
  (Vt : [Γ ||-v<l> t ≅ u: A | VΓ | VA]) :
  [Δ ||-v<l> t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩ | VΔ | wkValidTy ρ VΓ VΔ VA].
Proof. apply ValidityEscape.wkValidTm, Vt. Qed.

Lemma escapeValidTm {Γ Γ' A A' l t t'} (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' | VΓ ]) :
  [_ ||-v<l> t ≅ t' : _ | _ | VA] -> [Γ |- t : A] × [Γ |- t' : A] × [Γ |- t ≅ t' : A].
Proof. apply ValidityEscape.escapeValidTm. Qed.

Lemma substSTm {Γ Γ' F F' G G' t t' f f' l} (VΓ : [||-v Γ ≅ Γ'])
  (VF : [Γ ||-v<l> F ≅ F' | VΓ])
  (VΓF := validSnoc VΓ VF)
  (VG : [Γ ,, F ||-v<l> G ≅ G' | VΓF])
  (Vtt' : [Γ ||-v<l> t ≅ t' : F | VΓ | VF])
  (Vff' : [Γ ,, F ||-v<l> f ≅ f' : G | VΓF | VG]) :
  [Γ ||-v<l> f[t..] ≅ f'[t'..] : G[t..] | VΓ | substS VG Vtt'].
Proof. apply ValidityEscape.substSTm, Vff'. Qed.

End Escape.

Lemma varnValid `{GenericTypingProperties} {Γ A n} (hin : in_ctx Γ n A) :
  forall l {Γ' A'} (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v<l> A ≅ A' | VΓ]),
  [Γ ||-v<l> tRel n : _ | VΓ | VA ].
Proof. exact (ValidityIntroVar.varnValid hin). Qed.
