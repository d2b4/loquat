(** Examples of the logical relation of D2-W at the declarative
    instance: the natural numbers, the empty type and the Σ type of two
    copies of the natural numbers are reducible types at level zero, and
    zero is a reducible natural number.

    Source: Written here, following the logical relation of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTTSigmaId_WeakJ.LogicalRelation.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.TypingProperties.WeakDeclarativeInstance.

    License: MIT. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping
  DeclarativeInstances LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import WeakDeclarativeInstance.
Import WeakDeclarativeTypingProperties.

Definition lr_nat : [ ε ||-< zero > tNat ].
Proof.
  apply LRNat_; constructor; apply redtywf_refl; exact (wfTypeNat connil).
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Example lr_zero : [ ε ||-< zero > tZero : tNat | lr_nat ].
Proof.
  cbn. econstructor.
  1,2: apply redtmwf_refl; exact (wfTermZero connil).
  - exact (TermRefl (wfTermZero connil)).
  - constructor.
Qed.

Example lr_empty : [ ε ||-< zero > tEmpty ].
Proof.
  apply LREmpty_; constructor; apply redtywf_refl; exact (wfTypeEmpty connil).
Qed.

(** ℕ is reducible in every well-formed context, and the Σ type of two
    copies of ℕ is reducible at level zero. *)
Lemma lr_nat_ctx {Γ} : [|- Γ] -> [ Γ ||-< zero > tNat ].
Proof.
  intros; apply LRNat_; constructor; apply redtywf_refl; now apply wfTypeNat.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Example lr_sig_nat : [ ε ||-< zero > tSig tNat tNat ].
Proof.
  apply LRSig'.
  assert (wfN : forall Γ, [|- Γ] -> [Γ |-[de] tNat]) by (intros; now apply wfTypeNat).
  assert (wfN1 : [ε ,, tNat |-[de] tNat]) by (apply wfN, concons; [apply connil | apply wfN, connil]).
  assert (wfS : [ε |-[de] tSig tNat tNat]) by (apply wfTypeSig; [apply wfN, connil | exact wfN1]).
  unshelve econstructor.
  1-4: exact tNat.
  all: cbn.
  1,2: constructor; [now apply redtywf_refl | apply wfN, connil | exact wfN1].
  1: now apply TypeRefl, wfN, connil.
  1: now apply TypeRefl.
  unshelve econstructor.
  - intros Δ ρ wfΔ; cbn; exact (lr_nat_ctx wfΔ).
  - intros Δ a b ρ wfΔ _; cbn; exact (lr_nat_ctx wfΔ).
Qed.
