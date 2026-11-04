(** Lemmas on well-formed weakenings that mention only contexts,
    weakenings and renaming, generic over the terms: weakenings act
    well on context access, and renaming by the identity, by the
    weakening by one variable and by compositions of weakenings.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Weakening.v at commit 9ca549d: in_ctx_wk,
    in_ctx_str, wk_comp_ren_on, wk_id_ren_on, wk1_ren_on, wk_step_wk1,
    wk_up_wk1, wk_comp_lunit, wk_comp_runit, wk_comp_assoc and
    wk1_irr. Moved here from the copies of Syntax/WeakeningLemmas.v in
    MLTT, MLTTSigmaId, MLTTSigmaId_WeakJ, MLTTUniverses and
    MLTTTarget, with the terms, their renaming and the renaming laws
    made section variables; the proofs that used AutoSubst's
    simplification use the laws instead.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics,
    LibLogRel.AutoSubst.core, LibLogRel.AutoSubst.unscoped,
    LibLogRel.Syntax.RawWeakening, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.Syntax.ContextAccess, LibLogRel.Syntax.WellWeakening.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RawWeakening RenamingLaws
  ContextAccess WellWeakening.
Import UnscopedNotations.

Section WellWeakeningLemmas.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}.

(** Renamings, one of them or both composites, agree on every term when
    their functions agree pointwise. Applied rather than rewritten, so
    that unification sees through the instances that rename by
    weakenings. *)
Local Lemma ren_ext2 ξ ζ ξ' ζ' (t : term) :
  ξ >> ζ =1 ξ' >> ζ' -> t⟨ξ⟩⟨ζ⟩ = t⟨ξ'⟩⟨ζ'⟩.
Proof. intros; rewrite !ren_comp; now apply ren_ext. Qed.

Local Lemma ren_ext12 ξ ξ' ζ' (t : term) :
  ξ =1 ξ' >> ζ' -> t⟨ξ⟩ = t⟨ξ'⟩⟨ζ'⟩.
Proof. intros; rewrite !ren_comp; now apply ren_ext. Qed.

Local Lemma ren_ext21 ξ ζ ξ' (t : term) :
  ξ >> ζ =1 ξ' -> t⟨ξ⟩⟨ζ⟩ = t⟨ξ'⟩.
Proof. intros; rewrite !ren_comp; now apply ren_ext. Qed.

Local Ltac ren_pointwise :=
  first [ apply ren_ext2 | apply ren_ext12 | apply ren_ext21 | apply ren_ext ];
  intros ?.

(** Replaces the term of a context access by [u], equal to it by
    renaming. *)
Local Ltac in_ctx_ren u :=
  match goal with |- in_ctx _ _ ?t =>
    replace t with u by (ren_pointwise; reflexivity) end.

(** ** Weakenings play well with context access *)

Lemma in_ctx_wk (Γ Δ : list term) n decl (ρ : Δ ≤ Γ) :
in_ctx Γ n decl ->
in_ctx Δ (ρ n) (decl⟨ρ⟩).
Proof.
intros Hdecl.
destruct ρ as [ρ wfρ] ; cbn in *.
induction wfρ in n, decl, Hdecl |- *.
- inversion Hdecl.
- cbn.
  in_ctx_ren (decl⟨ρ⟩⟨↑⟩).
  now econstructor.
- destruct n ; cbn.
  + inversion Hdecl ; subst ; clear Hdecl.
    in_ctx_ren (A⟨ρ⟩⟨↑⟩).
    now constructor.
  + inversion Hdecl ; subst ; cbn in *.
    in_ctx_ren (d⟨ρ⟩⟨↑⟩).
    now econstructor.
Qed.

Lemma in_ctx_str (Γ Δ : list term) n decl (ρ : Δ ≤ Γ) :
in_ctx Δ (ρ n) decl ->
∑ decl', decl = decl'⟨ρ⟩ × in_ctx Γ n decl'.
Proof.
intros Hdecl.
destruct ρ as [ρ wfρ] ; cbn in *.
induction wfρ in n, decl, Hdecl |- *.
- inversion Hdecl.
- cbn in *.
inversion Hdecl ; subst.
edestruct IHwfρ as [? []]; tea ; subst.
eexists ; split ; tea.
ren_pointwise; reflexivity.
- destruct n ; cbn in *.
+ inversion Hdecl ; subst ; clear Hdecl.
  eexists ; split.
  2: now constructor.
  ren_pointwise; reflexivity.
+ inversion Hdecl ; subst ; clear Hdecl ; cbn in *.
  edestruct IHwfρ as [? []]; tea ; subst.
  eexists ; split.
  2: now econstructor.
  ren_pointwise; reflexivity.
Qed.

(** ** Lemmas for easier rewriting *)

Lemma wk_comp_ren_on {Γ Δ Ξ} (H : term) (ρ1 : Γ ≤ Δ) (ρ2 : Δ ≤ Ξ) :
  H⟨ρ2⟩⟨ρ1⟩ = H⟨ρ1 ∘w ρ2⟩.
Proof.
  ren_pointwise; cbn.
  symmetry; apply wk_compose_compose.
Qed.

Lemma wk_id_ren_on Γ (H : term) : H⟨(wk_id (Γ := Γ))⟩ = H.
Proof.
  etransitivity.
  2: apply ren_id.
  apply ren_ext, wk_to_ren_id.
Qed.

Lemma wk1_ren_on Γ F (H : term) : H⟨@wk1 _ _ _ Γ F⟩ = H⟨↑⟩.
Proof.
  ren_pointwise.
  apply wk1_ren.
Qed.

Lemma wk_step_wk1 {A t Γ Δ} (ρ : Δ ≤ Γ) :  t⟨ρ⟩⟨@wk1 _ _ _ Δ A⟩ = t⟨wk_step A ρ⟩.
Proof.
  ren_pointwise; cbn.
  now rewrite wk_to_ren_id.
Qed.

Lemma wk_up_wk1 {A t Γ Δ} (ρ : Δ ≤ Γ) :
  t⟨ρ⟩⟨@wk1 _ _ _ Δ A⟨ρ⟩⟩ = t⟨@wk1 _ _ _ Γ A⟩⟨wk_up A ρ⟩.
Proof.
  ren_pointwise; cbn.
  now rewrite !wk_to_ren_id.
Qed.

(** A shifted term renamed under a binder is the renamed term shifted. *)
Lemma shift_up_ren (t : term) (ρ : nat -> nat) : t⟨↑⟩⟨up_ren ρ⟩ = t⟨ρ⟩⟨↑⟩.
Proof. ren_pointwise; reflexivity. Qed.

(** Renaming by a weakening lifted under a binder is renaming by the
    lifted renaming. *)
Lemma wk_up_up_ren {Γ Δ} F (ρ : Γ ≤ Δ) (t : term) :
  t⟨wk_up F ρ⟩ = t⟨up_ren ρ⟩.
Proof. apply ren_ext; intros [|n]; reflexivity. Qed.

(** The weakening under a binder of a weakening by one type is the
    shift lifted under the binder. *)
Lemma wk_up_wk1_ren {Γ A X} (t : term) :
  t⟨wk_up X (@wk1 _ _ _ Γ A)⟩ = t⟨up_ren ↑⟩.
Proof.
  rewrite wk_up_up_ren; apply ren_ext; intros [|n]; [reflexivity|].
  cbn; now rewrite wk_to_ren_id.
Qed.

Lemma wk_comp_lunit {Γ Δ} (ρ : Δ ≤ Γ) : wk_id ∘w ρ =1 ρ.
Proof.
  intros x; cbn.
  rewrite wk_compose_compose; unfold funcomp.
  now rewrite wk_to_ren_id.
Qed.

Lemma wk_comp_runit {Γ Δ} (ρ : Δ ≤ Γ) : ρ ∘w wk_id =1 ρ.
Proof.
  intros x; cbn.
  rewrite wk_compose_compose; unfold funcomp.
  now rewrite wk_to_ren_id.
Qed.

Lemma wk_comp_assoc {Γ Δ Ξ ζ} (ρ : Δ ≤ Γ) (ρ' : Ξ ≤ Δ) (ρ'' : ζ ≤ Ξ) :
  (ρ'' ∘w ρ') ∘w ρ =1 ρ'' ∘w (ρ' ∘w ρ).
Proof.
  intros x; cbn.
  now rewrite !wk_compose_compose.
Qed.

Lemma wk1_irr {Γ Γ' A A' t} : t⟨@wk1 _ _ _ Γ A⟩ = t⟨@wk1 _ _ _ Γ' A'⟩.
Proof. intros; now rewrite 2!wk1_ren_on. Qed.

End WellWeakeningLemmas.
