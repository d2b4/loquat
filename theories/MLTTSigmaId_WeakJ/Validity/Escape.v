(** Irrelevance and escape for validity in D2-W. Irrelevance: valid
    substitutions do not depend on the witness of validity of their
    context; valid contexts, substitutions, types and terms are each a
    PER; and validity of types and terms is irrelevant to the witnesses
    it is stated over. With it, the tactic for validity, which closes a
    goal of valid context, type or term equality from the validity
    hypotheses by the PER tactic and irrelevance. Escape: valid
    contexts are well formed, the identity substitution is valid, and
    valid types and terms are reducible and well typed; with weakening,
    closure under expansion and single substitution of valid types and
    terms; and the validity of variables.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d:
    the irrelevance part from file theories/Validity/Irrelevance.v,
    whose instances and lemmas are generic over the terms and come from
    LibLogRel.ValidityIrrelevance (up to transValid) and
    LibLogRel.ValidityIrrelevancePER (from perValid to the end), which
    this file re-exports, transValid and transValidTm, headline
    theorems, being restated here and proved by the library's; the
    tactic from theories/Validity/ValidityTactics.v, up to its module
    Examples, by LibLogRel.ValidityTactics, which this file also
    re-exports, the instances of packed validity that the tactic
    resolves being local there and declared here; and the escape part
    from theories/Validity/Properties.v, from soundCtxId to the end,
    whose lemmas are generic over the terms and come from
    LibLogRel.ValidityEscape, which this file re-exports, wkValidTm,
    escapeValidTm and substSTm, headline theorems, being restated here
    and proved by the library's. The validity of variables, varnValid,
    a headline theorem, follows file
    theories/Validity/Introductions/Var.v at the same commit, and is
    proved by LibLogRel.ValidityIntroVar's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import PackedPER.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Import ValidityDef.
From Loquat.LibLogRel Require Export ValidityIrrelevance ValidityIrrelevancePER ValidityTactics.
From Loquat.LibLogRel Require Export ValidityEscape.
From Loquat.LibLogRel Require ValidityIntroVar.

Set Universe Polymorphism.

(** * Irrelevance *)

Lemma transValid `{GenericTypingProperties} {Γ Γ' Γ''} :
  [||-v Γ ≅ Γ'] -> [||-v Γ' ≅ Γ''] -> [||-v Γ ≅ Γ''].
Proof. apply ValidityIrrelevance.transValid. Qed.

Lemma transValidTm `{GenericTypingProperties} {Γ Γ' Γ'' l A A' A'' t t' t''}
  {VΓ : [||-v Γ ≅ Γ']} (VΓ' : [||-v Γ' ≅ Γ'']) (VΓ'' : [||-v Γ ≅ Γ''])
  {VA : [Γ ||-v<l> A ≅ A' | VΓ]} (VA' : [_ ||-v<l> A' ≅ A'' | VΓ']) (VA'' : [_ ||-v<l> A ≅ A'' | VΓ'']) :
  [_ ||-v<l> t ≅ t' : _ | _ | VA] ->
  [_ ||-v<l> t' ≅ t'' : _ | _ | VA'] ->
  [_ ||-v<l> t ≅ t'' : _ | _ | VA''].
Proof. apply ValidityIrrelevancePER.transValidTm. Qed.

(** The library's instances are local; this system declares its own. *)

Instance perValid `{GenericTypingProperties} : PER (VAdequate VR).
Proof. exact ValidityIrrelevancePER.perValid. Defined. (* data: iperValidTy's type names this instance, which must unfold to the library's *)

Instance perSubst `{GenericTypingProperties} {Γ Γ'} (VΓ : [||-v Γ ≅ Γ'])
  {Δ} (wfΔ : [|- Δ]) : PER (VΓ.(VPack.eqSubst) _ wfΔ).
Proof. exact (ValidityIrrelevancePER.perSubst VΓ wfΔ). Qed.

Instance perValidTy `{GenericTypingProperties} {Γ Γ' l} (VΓ : [||-v Γ ≅ Γ']) :
  PER (typeValidity _ _ VΓ l).
Proof. exact (ValidityIrrelevancePER.perValidTy VΓ). Qed.

Instance iperValidTy `{GenericTypingProperties} l :
  IPER (VAdequate VR) (fun _ => term) (fun _ _ VΓ => typeValidity _ _ VΓ l).
Proof. exact (ValidityIrrelevancePER.iperValidTy l). Defined. (* data: a witness in Type; matches and projections on it reduce *)

Instance perValidTm `{GenericTypingProperties} {Γ Γ' l A A'} (VΓ : [||-v Γ ≅ Γ'])
  (VA : [_ ||-v<l> A ≅ A' | VΓ]) : PER (termEqValidity _ _ _ _ _ VΓ VA).
Proof. exact (ValidityIrrelevancePER.perValidTm VΓ VA). Qed.

(** The tactic's instances of packed validity, local in the library too. *)

Instance packed_valid_tyPER `{GenericTypingProperties} l : PER (packed_valid_ty l).
Proof. exact (ValidityTactics.packed_valid_tyPER l). Defined. (* data: iperValidTm's type names this instance, which must unfold to the library's *)

Instance iperValidTm `{GenericTypingProperties} l :
  IPER (packed_valid_ty l) (fun _ => term) (fun _ _ VΓA t u => [_ ||-v<l> t ≅ u : _ | dfst VΓA | dsnd VΓA]).
Proof. exact (ValidityTactics.iperValidTm l). Defined. (* data: a witness in Type; matches and projections on it reduce *)

Instance packed_valid_tmPER `{GenericTypingProperties} l : PER (packed_valid_tm l).
Proof. exact (ValidityTactics.packed_valid_tmPER l). Qed.

(** * Escape *)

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
