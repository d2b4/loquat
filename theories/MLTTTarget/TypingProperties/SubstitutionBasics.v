(** Well-typed substitutions of D5 under weakening and binders: a
    well-typed substitution stays well-typed when its target context is
    weakened or when it is lifted under a binder, and the identity and
    single substitutions are well-typed.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    lemmas subst_wk, well_subst_up and id_subst, which here need only
    weakening and not the stability under substitution they follow in
    that file. well_subst_lift and well_subst_single are written here.
    The file is D3's MLTTUniverses.TypingProperties.SubstitutionBasics,
    unchanged but for its imports, which give D5's terms and judgments.

    The five lemmas are instances of LibLogRel's SubstBasics, where
    their proofs are, generic over the terms.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping.
From Loquat.MLTTTarget.TypingProperties Require Import WeakDeclarativeInstance.
From Loquat.LibLogRel Require SubstBasics.

Import WeakDeclarativeTypingProperties.

(** The library's hypotheses at the declarative rules. *)
Local Notation h_var := (fun _ _ _ wfΓ hin => wfVar wfΓ hin).
Local Lemma h_cons Γ A : [|- Γ ,, A] -> [|- Γ] × [Γ |- A].
Proof. intros h; inversion h; split; assumption. Qed.

Lemma subst_wk (Γ Δ Δ' : context) (ρ : Δ' ≤ Δ) σ :
  [|- Δ'] ->
  [Δ |-s σ : Γ] ->
  [Δ' |-s σ⟨ρ⟩ : Γ].
Proof. exact (SubstBasics.subst_wk ρ σ). Qed.

Corollary well_subst_up (Γ Δ : context) A σ :
  [Δ |- A] ->
  [Δ |-s σ : Γ] ->
  [Δ ,, A |-s σ⟨↑⟩ : Γ].
Proof. exact (SubstBasics.well_subst_up A σ). Qed.

(** A well-typed substitution lifted under a binder. *)
Lemma well_subst_lift (Γ Δ : context) A σ :
  [Δ |- A[σ]] ->
  [Δ |-s σ : Γ] ->
  [Δ ,, A[σ] |-s up_term_term σ : Γ ,, A].
Proof. exact (SubstBasics.well_subst_lift h_var A σ). Qed.

Lemma id_subst (Γ : context) :
  [|- Γ] ->
  [Γ |-s tRel : Γ].
Proof. exact (SubstBasics.id_subst h_var h_cons). Qed.

(** The substitution of one term for the last variable. *)
Lemma well_subst_single (Γ : context) A a :
  [|- Γ] ->
  [Γ |- a : A] ->
  [Γ |-s a.. : Γ ,, A].
Proof. exact (SubstBasics.well_subst_single h_var h_cons A a). Qed.
