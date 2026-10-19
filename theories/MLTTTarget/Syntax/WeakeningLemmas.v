(** Weakenings of D5 and context access, and the equations between
    weakening and substitution that typing proofs rewrite with. The
    equations that mention only contexts, weakenings and renaming, and
    context access, are generic over the terms and come from
    LibLogRel.Syntax.WellWeakeningLemmas; those between weakening and
    substitution that mention no term constructor but the variables
    come from LibLogRel.Syntax.WeakeningSubstLemmas. This file
    re-exports both and names their lemmas for these terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Weakening.v at commit 9ca549d. This file is its last
    part. wk_boolElim, wk_sumElim, wk_cprod and wk_csig are written
    here.

    System: MLTTTarget. Layer: syntax.
    Dependencies: LibLogRel.Syntax.WellWeakeningLemmas,
    LibLogRel.Syntax.WeakeningSubstLemmas, LibLogRel.Utils,
    LibLogRel.Tactics, MLTTTarget.Notations, MLTTTarget.AutoSubst.Extra,
    MLTTTarget.Syntax.Context, MLTTTarget.Syntax.NormalForms,
    MLTTTarget.Syntax.NormalFormsCanonical,
    MLTTTarget.Syntax.NormalFormsRen, MLTTTarget.Syntax.Weakening,
    MLTTTarget.Syntax.WeakeningSimpl, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Lia ssrbool.
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTTarget Require Import Notations.
From Loquat.MLTTTarget.AutoSubst Require Import Extra.
From Loquat.MLTTTarget.Syntax Require Import Context NormalForms
  NormalFormsCanonical NormalFormsRen Weakening WeakeningSimpl.
From Loquat.LibLogRel.Syntax Require Export WellWeakeningLemmas.
From Loquat.LibLogRel.Syntax Require Export WeakeningSubstLemmas.

(** The generic lemmas with these terms filled in, so that rewriting
    with them finds the renaming of these terms. *)
Notation in_ctx_wk :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.in_ctx_wk term Ren_term RenamingLaws_term).
Notation in_ctx_str :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.in_ctx_str term Ren_term RenamingLaws_term).
Notation wk_comp_ren_on :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.wk_comp_ren_on term Ren_term RenamingLaws_term).
Notation wk_id_ren_on :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.wk_id_ren_on term Ren_term RenamingLaws_term).
Notation wk1_ren_on :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.wk1_ren_on term Ren_term RenamingLaws_term).
Notation wk_step_wk1 :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.wk_step_wk1 term Ren_term RenamingLaws_term).
Notation wk_up_wk1 :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.wk_up_wk1 term Ren_term RenamingLaws_term).
Notation wk_comp_lunit :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.wk_comp_lunit term Ren_term RenamingLaws_term).
Notation wk_comp_runit :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.wk_comp_runit term Ren_term RenamingLaws_term).
Notation wk_comp_assoc :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.wk_comp_assoc term Ren_term RenamingLaws_term).
Notation wk1_irr :=
  (@Loquat.LibLogRel.Syntax.WellWeakeningLemmas.wk1_irr term Ren_term RenamingLaws_term).
Notation subst_ren_wk_up :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.subst_ren_wk_up term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation subst1_ren_wk_up :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.subst1_ren_wk_up term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation subst_ren_wk_up2 :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.subst_ren_wk_up2 term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation subst_ren_subst_mixed :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.subst_ren_subst_mixed term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation subst_ren_subst_mixed2 :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.subst_ren_subst_mixed2 term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation wk_up_ren_subst :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.wk_up_ren_subst term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation shift_subst_scons :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.shift_subst_scons term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation shift_subst1 :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.shift_subst1 term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation var0_wk1_id :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.var0_wk1_id term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation eq_subst_scons :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.eq_subst_scons term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation wk1_subst :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.wk1_subst term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation ren_subst :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.ren_subst term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term).
Notation upren_subst_rel0 :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.upren_subst_rel0 term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation shift_upRen :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.shift_upRen term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation wk_up_ren_on :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.wk_up_ren_on term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation wk_up_wk1_ren_on :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.wk_up_wk1_ren_on term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).
Notation liftSubstComm :=
  (@Loquat.LibLogRel.Syntax.WeakeningSubstLemmas.liftSubstComm term Ren_term Subst_term
     VarInstance_term RenamingLaws_term SubstitutionLaws_term subst_term upRen_term_term
     up_term_term SubstFunctionLaws_term).

(** Lemmas for easier rewriting *)

(** Note: should be unnecessary since scons_eta' is in bsimpl now… *)

Lemma wk_arr {A B Γ Δ} (ρ : Δ ≤ Γ) : arr A⟨ρ⟩ B⟨ρ⟩ = (arr A B)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_elimSuccHypTy {P Γ Δ} A (ρ : Δ ≤ Γ) :
  elimSuccHypTy P⟨wk_up A ρ⟩ = (elimSuccHypTy P)⟨ρ⟩.
Proof.
  unfold elimSuccHypTy; cbn; f_equal; now bsimpl.
Qed.

Lemma wk_prod {A B Γ Δ} (ρ : Δ ≤ Γ) : tProd A⟨ρ⟩ B⟨wk_up A ρ⟩ = (tProd A B)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_lam {A t Γ Δ} (ρ : Δ ≤ Γ) : tLambda A⟨ρ⟩ t⟨wk_up A ρ⟩ = (tLambda A t)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_sig {A B Γ Δ} (ρ : Δ ≤ Γ) : tSig A⟨ρ⟩ B⟨wk_up A ρ⟩ = (tSig A B)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_pair {A B a b Γ Δ} (ρ : Δ ≤ Γ) : tPair A⟨ρ⟩ B⟨wk_up A ρ⟩ a⟨ρ⟩ b⟨ρ⟩ = (tPair A B a b)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_fst {p Γ Δ} (ρ : Δ ≤ Γ) : tFst p⟨ρ⟩ = (tFst p)⟨ρ⟩.
Proof. now cbn. Qed.

Lemma wk_snd {p Γ Δ} (ρ : Δ ≤ Γ) : tSnd p⟨ρ⟩ = (tSnd p)⟨ρ⟩.
Proof. now cbn. Qed.

Lemma wk_comp {Γ Δ A f g} (ρ : Δ ≤ Γ) : (comp A f g)⟨ρ⟩ = comp A⟨ρ⟩ f⟨ρ⟩ g⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_Id {A x y Γ Δ} (ρ : Δ ≤ Γ) : tId A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩ = (tId A x y)⟨ρ⟩.
Proof. now cbn. Qed.

Lemma wk_refl {A x Γ Δ} (ρ : Δ ≤ Γ) : tRefl A⟨ρ⟩ x⟨ρ⟩ = (tRefl A x)⟨ρ⟩.
Proof. now cbn. Qed.

Lemma wk_idElim {A x P hr y e Δ Γ} (ρ : Δ ≤ Γ) :
  tIdElim A⟨ρ⟩ x⟨ρ⟩ P⟨wk_up (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) (wk_up A ρ)⟩ hr⟨ρ⟩ y⟨ρ⟩ e⟨ρ⟩ = (tIdElim A x P hr y e)⟨ρ⟩.
Proof.  now cbn. Qed.

Lemma wk_boolElim {P ht hf b Δ Γ} (ρ : Δ ≤ Γ) :
  tBoolElim P⟨wk_up tBool ρ⟩ ht⟨ρ⟩ hf⟨ρ⟩ b⟨ρ⟩ = (tBoolElim P ht hf b)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_sumElim {A B P hl hr s Δ Γ} (ρ : Δ ≤ Γ) :
  tSumElim A⟨ρ⟩ B⟨ρ⟩ P⟨wk_up (tSum A B) ρ⟩ hl⟨wk_up A ρ⟩ hr⟨wk_up B ρ⟩ s⟨ρ⟩
  = (tSumElim A B P hl hr s)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_cprod {a b Γ Δ} (ρ : Δ ≤ Γ) :
  cProd a⟨ρ⟩ b⟨wk_up (tEl a) ρ⟩ = (cProd a b)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_csig {a b Γ Δ} (ρ : Δ ≤ Γ) :
  cSig a⟨ρ⟩ b⟨wk_up (tEl a) ρ⟩ = (cSig a b)⟨ρ⟩.
Proof. now bsimpl. Qed.

