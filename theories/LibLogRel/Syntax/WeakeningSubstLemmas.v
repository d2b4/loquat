(** Lemmas on well-formed weakenings and substitution, generic over
    the terms: renaming by a weakening commutes with single and double
    substitution, a shifted term ignores the first substitute, and
    renaming then substituting is substituting.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Weakening.v at commit 9ca549d: subst_ren_wk_up,
    subst1_ren_wk_up, subst_ren_wk_up2, subst_ren_subst_mixed,
    subst_ren_subst_mixed2, wk_up_ren_subst, shift_subst_scons,
    shift_subst1, var0_wk1_id, eq_subst_scons, wk1_subst and ren_subst.
    Moved here from the copies of Syntax/WeakeningLemmas.v in MLTT,
    MLTTSigmaId, MLTTSigmaId_WeakJ, MLTTUniverses and MLTTTarget, with
    the terms, their renaming, substitution and variables, and the laws
    of renaming and substitution made section variables; the variables
    of the terms are [ids] where the copies wrote their constructor,
    and the proofs that used AutoSubst's simplification use the laws
    instead.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.Utils, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.Syntax.RawWeakening,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.Syntax.WellWeakening.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RawWeakening RenamingLaws
  SubstitutionLaws WellWeakening.
Import UnscopedNotations.

Section WeakeningSubstLemmas.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {SLaws : SubstitutionLaws term}.

(** Every lemma takes every section variable, so that each system
    names it for its terms in the same way. *)
Local Set Default Proof Using "All".

(** Renaming by a well-formed weakening is a substitution. *)
Local Lemma ren_wk_subst {Γ Δ : list term} (ρ : Γ ≤ Δ) (t : term) :
  t⟨ρ⟩ = t[ρ >> ids].
Proof. exact (ren_as_subst _ t). Qed.

(** Turns every renaming into a substitution and composes the
    substitutions, then compares them at each variable, a side with no
    substitution substituted by the variables. *)
Local Ltac subst_step :=
  rewrite ?ren_wk_subst, ?ren_as_subst, ?subst_comp;
  first
    [ reflexivity
    | first
        [ apply subst_ext
        | etransitivity; [|apply subst_ids]; apply subst_ext
        | symmetry; etransitivity; [|apply subst_ids]; apply subst_ext ];
      intros [|[|?]]; cbn;
      rewrite ?wk_compose_compose, ?wk_to_ren_id, ?subst_var; cbn ].

Local Ltac subst_pointwise := subst_step; try subst_step; try reflexivity.

Lemma subst_ren_wk_up {Γ Δ P A n} (ρ : Γ ≤ Δ) :
  P[n..]⟨ρ⟩ = P⟨wk_up A ρ⟩[n⟨ρ⟩..].
Proof. subst_pointwise. Qed.

Lemma subst1_ren_wk_up {Γ Δ P A n} (ρ : Γ ≤ Δ) :
  P[n .: ρ >> ids] = P⟨wk_up A ρ⟩[n..].
Proof. subst_pointwise. Qed.

Lemma subst_ren_wk_up2 {Γ Δ P A B a b} (ρ : Γ ≤ Δ) :
  P[a .: b..]⟨ρ⟩ = P⟨wk_up A (wk_up B ρ)⟩[a⟨ρ⟩ .: b⟨ρ⟩..].
Proof. subst_pointwise. Qed.

Lemma subst_ren_subst_mixed {Γ Δ P n} (ρ : Γ ≤ Δ) :
  P[n..]⟨ρ⟩ = P[n⟨ρ⟩ .: ρ >> ids].
Proof. subst_pointwise. Qed.

Lemma subst_ren_subst_mixed2 {Γ Δ P a b} (ρ : Γ ≤ Δ) :
  P[a .: b..]⟨ρ⟩ = P[a⟨ρ⟩ .: (b⟨ρ⟩ .: ρ >> ids)].
Proof. subst_pointwise. Qed.

Lemma wk_up_ren_subst {Γ Δ Ξ P A n} (ρ : Γ ≤ Δ) (ρ' : Δ ≤ Ξ) :
  P[n .: ρ ∘w ρ' >> ids] = P⟨wk_up A ρ'⟩[n .: ρ >> ids].
Proof. subst_pointwise. Qed.

Lemma shift_subst_scons {B a Γ Δ} (ρ : Δ ≤ Γ) :
  B⟨↑⟩[a .: ρ >> ids] = B⟨ρ⟩.
Proof. subst_pointwise. Qed.

Lemma shift_subst1 {B a} : B⟨↑⟩[a..] = B.
Proof. subst_pointwise. Qed.

Lemma var0_wk1_id {Γ A t} : t[ids 0 .: @wk1 _ _ _ Γ A >> ids] = t.
Proof. subst_pointwise. Qed.

Lemma eq_subst_scons {Γ} a B :
  B[a..] = B[a⟨(wk_id (Γ := Γ))⟩ .: (wk_id (Γ := Γ)) >> ids].
Proof. subst_pointwise. Qed.

Lemma wk1_subst A Γ F σ : (A⟨@wk1 _ _ _ Γ F⟩)[σ] = A[↑ >> σ].
Proof. subst_pointwise. Qed.

Lemma ren_subst {Γ Δ} A (ρ : Γ ≤ Δ) σ : A⟨ρ⟩[σ] = A[ρ >> σ].
Proof. subst_pointwise. Qed.

End WeakeningSubstLemmas.
