(** Weakenings of D5-Ind and context access, and the equations between
    weakening and substitution that typing proofs rewrite with, D5's at
    D5-Ind's terms: the equations that mention only contexts,
    weakenings and renaming, and context access, are generic over the
    terms and come from LibLogRel.Syntax.WellWeakeningLemmas; those
    between weakening and substitution that mention no term constructor
    but the variables come from LibLogRel.Syntax.WeakeningSubstLemmas.
    This file re-exports both and names their lemmas for these terms.
    With the family's forms, the former, a constructor and the
    eliminator, under a weakening ([wk_ind], [wk_con], [wk_elim]): each
    list of terms they hold is renamed entry by entry, and they bind no
    variable.

    Source: Adapted from D5's file MLTTTarget/Syntax/WeakeningLemmas.v,
    itself adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Weakening.v at commit 9ca549d, as D5's file's header
    and ledger row record. The family's lemmas are written here.

    System: MLTTTarget_Ind. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget_Ind.AutoSubst Require Import Extra.
From Loquat.MLTTTarget_Ind.Syntax Require Import Weakening.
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

Lemma wk_elimSuccHypTy {P Γ Δ} A (ρ : Δ ≤ Γ) :
  elimSuccHypTy P⟨wk_up A ρ⟩ = (elimSuccHypTy P)⟨ρ⟩.
Proof.
  unfold elimSuccHypTy; cbn; f_equal; now bsimpl.
Qed.

Notation wk_prod :=
  (@Loquat.LibLogRel.Syntax.PiLaws.wk_prod term Ren_term Subst_term tRel tProd
     tLambda tApp PiLaws_term).

Notation wk_lam :=
  (@Loquat.LibLogRel.Syntax.PiLaws.wk_lam term Ren_term Subst_term tRel tProd
     tLambda tApp PiLaws_term).

Notation wk_sig :=
  (@Loquat.LibLogRel.Syntax.SigIdLaws.wk_sig term Ren_term Subst_term
     tRel tSig tPair tFst tSnd tId tRefl tIdElim SigIdLaws_term).

Notation wk_pair :=
  (@Loquat.LibLogRel.Syntax.SigIdLaws.wk_pair term Ren_term Subst_term
     tRel tSig tPair tFst tSnd tId tRefl tIdElim SigIdLaws_term).

Notation wk_fst :=
  (@Loquat.LibLogRel.Syntax.SigIdLaws.wk_fst term Ren_term Subst_term
     tRel tSig tPair tFst tSnd tId tRefl tIdElim SigIdLaws_term).

Notation wk_snd :=
  (@Loquat.LibLogRel.Syntax.SigIdLaws.wk_snd term Ren_term Subst_term
     tRel tSig tPair tFst tSnd tId tRefl tIdElim SigIdLaws_term).

Notation wk_Id :=
  (@Loquat.LibLogRel.Syntax.SigIdLaws.wk_Id term Ren_term Subst_term
     tRel tSig tPair tFst tSnd tId tRefl tIdElim SigIdLaws_term).

Notation wk_refl :=
  (@Loquat.LibLogRel.Syntax.SigIdLaws.wk_refl term Ren_term Subst_term
     tRel tSig tPair tFst tSnd tId tRefl tIdElim SigIdLaws_term).

Notation wk_idElim :=
  (@Loquat.LibLogRel.Syntax.SigIdLaws.wk_idElim term Ren_term Subst_term
     RenamingLaws_term tRel tSig tPair tFst tSnd tId tRefl tIdElim
     SigIdLaws_term).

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

(** The family's forms under a weakening. *)

Lemma wk_ind {d ps is Δ Γ} (ρ : Δ ≤ Γ) :
  tInd d (List.map (ren1 ρ) ps) (List.map (ren1 ρ) is) = (tInd d ps is)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_con {d k ps xs Δ Γ} (ρ : Δ ≤ Γ) :
  tCon d k (List.map (ren1 ρ) ps) (List.map (ren1 ρ) xs) = (tCon d k ps xs)⟨ρ⟩.
Proof. now bsimpl. Qed.

Lemma wk_elim {d ps P bs is t Δ Γ} (ρ : Δ ≤ Γ) :
  tElim d (List.map (ren1 ρ) ps) P⟨ρ⟩ (List.map (ren1 ρ) bs) (List.map (ren1 ρ) is) t⟨ρ⟩
  = (tElim d ps P bs is t)⟨ρ⟩.
Proof. now bsimpl. Qed.
