(** Sections of renamings, used for strengthening: every well-formed
    weakening of D2-W has a left inverse.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Sections.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: syntax.
    Dependencies: LibLogRel.Syntax.RenamingSections, LibLogRel.Utils,
    LibLogRel.Tactics, MLTTSigmaId_WeakJ.AutoSubst.Extra,
    MLTTSigmaId_WeakJ.Syntax.Context, MLTTSigmaId_WeakJ.Syntax.Weakening,
    MLTTSigmaId_WeakJ.Syntax.WeakeningSimpl, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Nat Morphisms.
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTSigmaId_WeakJ.AutoSubst Require Import Extra.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import Context Weakening
  WeakeningSimpl.
From Loquat.LibLogRel.Syntax Require Export RenamingSections.

Theorem section_wk {Γ Δ} (ρ : Γ ≤ Δ) : section ρ.
Proof.
  destruct ρ as [ρ Hρ].
  induction Hρ ; cbn in *.
  - apply section_id.
  - apply section_compose ; tea.
    apply section_S.
  - now apply section_up.
Defined.

Notation "ρ ⁻¹" := (section_wk ρ) (at level 80).

#[global] Instance Ren1_sec {Y Z : Type} {f : nat -> nat} `(ren : Ren1 (nat -> nat) Y Z) :
  (Ren1 (section f) Y Z) := fun s t => t⟨s.(sec_fun)⟩.

Arguments Ren1_sec {_ _ _} _ _/.

Lemma wk_section {Γ Δ} (ρ : Γ ≤ Δ) (t : term) :
  t⟨ρ⟩⟨ρ⁻¹⟩ = t.
Proof.
  asimpl.
  etransitivity.
  2: apply rinstId'_term.
  eapply extRen_term.
  cbn.
  apply (ρ⁻¹).
Qed.
