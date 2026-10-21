(** Weakenings well-formed between two contexts, generic over the
    terms: the identity weakening, lifting and composition, the
    weakening by one variable, and the section of a well-formed
    weakening, for any terms with a renaming that satisfies the
    renaming laws.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/Syntax/Weakening.v, from _wk_id to wk1_ren, and
    theories/Syntax/Sections.v, from section_wk on, at commit 9ca549d.
    Moved here from the copies of Syntax/Weakening.v and
    Syntax/Sections.v in MLTT, MLTTSigmaId, MLTTSigmaId_WeakJ,
    MLTTUniverses and MLTTTarget, with the terms, their renaming and
    the renaming laws made section variables; the proofs that used
    AutoSubst's simplification use the laws instead.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.Syntax.RawWeakening,
    LibLogRel.Syntax.RenamingSections, LibLogRel.Syntax.RenamingLaws,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Lia.
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RawWeakening RenamingSections
  RenamingLaws.
Import UnscopedNotations.

Reserved Notation "Γ ≤ Δ" (at level 40).
Reserved Notation "ρ ∘w ρ'" (at level 50).

Section WellWeakening.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}.

(** ** The identity weakening of a context *)

Fixpoint _wk_id (Γ : list term) : weakening :=
  match Γ with
    | nil => _wk_empty
    | cons _ Γ' => _wk_up (_wk_id Γ')
  end.

Lemma wk_to_ren_id Γ : (wk_to_ren (_wk_id Γ)) =1 id.
Proof.
  induction Γ.
  1: reflexivity.
  intros [] ; cbn.
  2: rewrite IHΓ.
  all: reflexivity.
Qed.

(** ** Well-formed weakenings between two contexts *)

(** To avoid dependency issues, we define well-formed weakenings as
a predicate on raw weakenings defined above, rather than directly
using indexed weakenings. *)

Inductive well_weakening : weakening -> list term -> list term -> Type :=
  | well_empty : well_weakening _wk_empty nil nil
  | well_step {Γ Δ : list term} (A : term) (ρ : weakening) :
    well_weakening ρ Γ Δ -> well_weakening (_wk_step ρ) (cons A Γ) Δ
  | well_up {Γ Δ : list term} (A : term) (ρ : weakening) :
    well_weakening ρ Γ Δ -> well_weakening (_wk_up ρ) (cons A⟨ρ⟩ Γ) (cons A Δ).

Lemma well_wk_id (Γ : list term) : well_weakening (_wk_id Γ) Γ Γ.
Proof.
  induction Γ as [|d].
  1: econstructor.
  replace d with (d⟨wk_to_ren (_wk_id Γ)⟩) at 2.
  1: now econstructor.
  rewrite (ren_ext _ _ (wk_to_ren_id Γ)).
  apply ren_id.
Qed.

Lemma well_wk_compose {ρ ρ' : weakening} {Δ Δ' Δ'' : list term} :
  well_weakening ρ Δ Δ' -> well_weakening ρ' Δ' Δ'' -> well_weakening (wk_compose ρ ρ') Δ Δ''.
Proof.
  intros H' H''.
  induction H' as [| | ? ? ? ν] in ρ', Δ'', H'' |- *.
  all: cbn.
  - eassumption.
  - econstructor. auto.
  - inversion H'' as [| | ? ? A' ν']; subst ; clear H''.
    1: now econstructor ; auto.
    replace (A'⟨ν'⟩⟨ν⟩) with (A'⟨wk_compose ν ν'⟩).
    1: econstructor ; auto.
    change (A'⟨wk_to_ren (wk_compose ν ν')⟩ = A'⟨wk_to_ren ν'⟩⟨wk_to_ren ν⟩).
    rewrite ren_comp.
    apply ren_ext.
    apply wk_compose_compose.
Qed.

#[projections(primitive)]Record wk_well_wk {Γ Δ : list term} :=
  { wk :> weakening ; well_wk :> well_weakening wk Γ Δ}.

Local Notation "Γ ≤ Δ" := (@wk_well_wk Γ Δ).

(** ** Instance: how to rename by a well-formed weakening. *)

#[global] Instance Ren1_well_wk {Y Z : Type} `{Ren1 (nat -> nat) Y Z} {Γ Δ : list term} :
  (Ren1 (Γ ≤ Δ) Y Z) :=
  fun ρ t => t⟨wk_to_ren ρ.(wk)⟩.

(** Constructors of well-typed weakenings *)

Definition wk_empty : (nil ≤ nil) := {| wk := _wk_empty ; well_wk := well_empty |}.

Definition wk_step {Γ Δ} A (ρ : Γ ≤ Δ) : (cons A Γ) ≤ Δ :=
  {| wk := _wk_step ρ ; well_wk := well_step A ρ ρ |}.

Definition wk_up {Γ Δ} A (ρ : Γ ≤ Δ) : (cons A⟨ρ⟩ Γ) ≤ (cons A Δ) :=
  {| wk := _wk_up ρ ; well_wk := well_up A ρ ρ |}.

Definition wk_id {Γ} : Γ ≤ Γ :=
  {| wk := _wk_id Γ ; well_wk := well_wk_id Γ |}.

Definition wk_well_wk_compose {Γ Γ' Γ'' : list term} (ρ : Γ ≤ Γ') (ρ' : Γ' ≤ Γ'') : Γ ≤ Γ'' :=
  {| wk := wk_compose ρ.(wk) ρ'.(wk) ; well_wk := well_wk_compose ρ.(well_wk) ρ'.(well_wk) |}.

(** ** The ubiquitous operation of adding one variable at the end of a context *)

Definition wk1 {Γ} A : cons A Γ ≤ Γ := wk_step A (wk_id (Γ := Γ)).

Lemma well_length {Γ Δ : list term} (ρ : Γ ≤ Δ) : #|Δ| <= #|Γ|.
Proof.
  destruct ρ as [ρ wellρ].
  induction wellρ.
  all: cbn ; lia.
Qed.

Lemma id_ren (Γ : list term) (ρ : Γ ≤ Γ) : ρ.(wk) = (_wk_id Γ).
Proof.
  destruct ρ as [ρ wellρ] ; cbn.
  pose proof (@eq_refl _ #|Γ|) as eΓ.
  revert eΓ wellρ.
  generalize Γ at 2 4.
  intros Δ e wellρ.
  induction wellρ in e |- *.
  all: cbn.
  - reflexivity.
  - pose proof (well_length {| wk := ρ ; well_wk := wellρ |}).
    now cbn in * ; lia.
  - rewrite IHwellρ.
    2: now cbn in * ; lia.
    reflexivity.
Qed.

Lemma wk1_ren {Γ A} : @wk1 Γ A =1 ↑.
Proof.
  intros ? ; cbv -[wk_to_ren _wk_id]. cbn.
  now rewrite wk_to_ren_id.
Qed.

(** ** The section of a well-formed weakening, used for strengthening *)

Theorem section_wk {Γ Δ} (ρ : Γ ≤ Δ) : section ρ.
Proof.
  destruct ρ as [ρ Hρ].
  induction Hρ ; cbn in *.
  - apply section_id.
  - apply section_compose ; tea.
    apply section_S.
  - now apply section_up.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma wk_section {Γ Δ} (ρ : Γ ≤ Δ) (t : term) :
  t⟨ρ⟩⟨section_wk ρ⟩ = t.
Proof.
  change (t⟨wk_to_ren ρ.(wk)⟩⟨sec_fun (section_wk ρ)⟩ = t).
  rewrite ren_comp.
  etransitivity.
  2: apply ren_id.
  apply ren_ext.
  apply (section_wk ρ).
Qed.

End WellWeakening.

Arguments wk_well_wk {_ _} Γ Δ.
Arguments Build_wk_well_wk {_ _} Γ Δ.
Notation "Γ ≤ Δ" := (wk_well_wk Γ Δ).
Notation "ρ ∘w ρ'" := (wk_well_wk_compose ρ ρ').
Notation "ρ ⁻¹" := (section_wk ρ) (at level 80).

#[global] Hint Resolve well_wk : core.

Arguments Ren1_well_wk {_ _ _ _ _ _ _} _ _/.
