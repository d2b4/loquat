(** The laws of C2-Plain's relations of NbePer.v, by name: [cper] at a
    closure equal to some closure is a partial equivalence, the same as
    at that closure; equality of type closures is reflexive where it
    holds; and equality of environments at a context and valid
    contexts.

    Source: Written here, following C2's NbeCtx.v (CartesianGlue) for
    the fragment, unchanged but for its imports and without the law of
    families, which only C2's Π and Σ use, and the laws of equality of
    environments, which nothing in C2-Plain reads. C2's file follows Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, §4.4 (p. 46): valid contexts
    [⊨ Γ, T] and their PERs of environments [(ρ, a) = (ρ', a') ∈ ⟦Γ, T⟧],
    defined by induction on the length of the context.

    System: CartesianGlue_Plain. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Export NbePerLaws NbeRegular.
Import ListNotations.

(** * Partial equivalence *)

Corollary cper_teq A rho delta A' rho' delta' c c' :
  cteq A rho delta A' rho' delta' ->
  cper A rho delta c c' <-> cper A' rho' delta' c c'.
Proof. intros H; apply (cteq_claws _ _ _ _ _ _ H). Qed.

Corollary cper_sym A rho delta A' rho' delta' c c' :
  cteq A rho delta A' rho' delta' -> cper A rho delta c c' -> cper A rho delta c' c.
Proof. intros H; apply (cteq_claws _ _ _ _ _ _ H). Qed.

Corollary cper_trans A rho delta A' rho' delta' c c' c'' :
  cteq A rho delta A' rho' delta' ->
  cper A rho delta c c' -> cper A rho delta c' c'' -> cper A rho delta c c''.
Proof. intros H; apply (cteq_claws _ _ _ _ _ _ H). Qed.

Corollary cper_refl A rho delta A' rho' delta' c c' :
  cteq A rho delta A' rho' delta' -> cper A rho delta c c' -> cper A rho delta c c.
Proof. intros H; apply (claws_refl _ _ _ _ _ _ _ c' (cteq_claws _ _ _ _ _ _ H)). Qed.

Corollary cper_refl_r A rho delta A' rho' delta' c c' :
  cteq A rho delta A' rho' delta' -> cper A rho delta c c' -> cper A rho delta c' c'.
Proof. intros H P; exact (cper_trans _ _ _ _ _ _ _ _ _ H (cper_sym _ _ _ _ _ _ _ _ H P) P). Qed.

(** * Equality of type closures *)

Corollary cteq_refl A rho delta A' rho' delta' :
  cteq A rho delta A' rho' delta' -> cteq A rho delta A rho delta.
Proof. intros H; eapply cteq_trans; [exact H | apply cteq_sym, H]. Qed.

(** * Environments of a context *)

Definition ctl (rho : cenv) : cenv := fun k => rho (S k).

(** [cenv_per Γ δ ρ ρ']: the environments are equal at [Γ], each type
    read under the left environment of the context before it, as
    Abel's [(ρ, a) = (ρ', a') ∈ ⟦Γ, T⟧]. *)
Fixpoint cenv_per (Gamma : list ty) (delta : stage) (rho rho' : cenv) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      cenv_per Gamma delta (ctl rho) (ctl rho') /\
      cper A (ctl rho) delta (rho 0) (rho' 0)
  end.

(** [Γ] is valid at [δ]: each type, read under equal regular
    environments of the context before it, gives equal closures, as
    Abel's [⊨ Γ, T]. *)
Fixpoint cctx (Gamma : list ty) (delta : stage) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      cctx Gamma delta /\
      forall rho rho', cereg rho -> cereg rho' -> cenv_per Gamma delta rho rho' ->
        cteq A rho delta A rho' delta
  end.

