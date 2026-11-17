(** Reducible telescopes, for the case of inductive families in the
    logical relation of D5-Ind, generic over the terms: a telescope's
    reducibility is a Kripke pack for its first entry, as in LibLogRel's
    PolyRedPack, and for every pair of terms related at it in a weaker
    context, the reducibility of the rest of the telescope instantiated
    by them there. The entries are instantiated by a substitution for
    the outer variables, extended at each step by the related term, the
    outer one weakened. Two lists of terms are related at a pack when
    their heads are related at the head's pack, at the identity
    weakening, and their tails at the pack of the rest. A pack is
    adequate to a relation when each of its packs is.

    Source: Written here, following LibLogRel's PolyRedPack and
    PolyRedPackAdequate (LibLogRel/LogRelPoly.v, adapted from LogRel-Coq
    at commit 9ca549d) iterated along a telescope, and the relation of
    prefixes PreRel of the experiment "Inductive families on a small
    system" (docs/experiments/inductive-families.md, its scratch
    Model.v), made Kripke (docs/plans/d5-families.md, part (i4a)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments LogRelPrelude.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws RawWeakening WellWeakening.
Import UnscopedNotations.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Section TeleRed.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} `{ta : tag} `{!WfContext term ta}.

(** [TeleRedPack Γ σ σ' D D']: the telescopes [D] and [D'], their outer
    variables instantiated by [σ] and [σ'], are reducible in [Γ]: a pack
    for the first entries in every weaker context, and for every two
    terms related there, a pack for the rest instantiated by them. *)
Fixpoint TeleRedPack@{i j} (Γ : list term) (σ σ' : nat -> term) (D D' : list term)
  : Type@{j} :=
  match D, D' with
  | nil, nil => unit
  | A :: D, A' :: D' =>
      { hd : forall Δ (ρ : Δ ≤ Γ), [ |- Δ ] -> LRPack@{i} Δ (A[σ])⟨ρ⟩ (A'[σ'])⟨ρ⟩ &
        forall Δ a b (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
          [ hd Δ ρ h | Δ ||- a ≅ b : (A[σ])⟨ρ⟩ ≅ (A'[σ'])⟨ρ⟩ ] ->
          TeleRedPack Δ (a .: (σ >> ren1 ρ)) (b .: (σ' >> ren1 ρ)) D D' }
  | _, _ => Empty_set
  end.

(** [TeleRedEq Γ h σ σ' D D' P ts us]: the lists [ts] and [us] are
    related entry by entry at the pack [P], each head at the identity
    weakening, the tails at the pack the heads give. *)
Fixpoint TeleRedEq@{i j} (Γ : list term) (h : [ |- Γ ]) (σ σ' : nat -> term)
  (D D' : list term) {struct D}
  : TeleRedPack@{i j} Γ σ σ' D D' -> list term -> list term -> Type@{i} :=
  match D, D' return TeleRedPack@{i j} Γ σ σ' D D' -> list term -> list term -> Type@{i} with
  | nil, nil => fun _ ts us =>
      match ts, us with nil, nil => unit | _, _ => Empty_set end
  | A :: D, A' :: D' => fun P ts us =>
      match ts, us with
      | t :: ts, u :: us =>
          { ht : [ projT1 P Γ wk_id h | Γ ||- t ≅ u : (A[σ])⟨wk_id⟩ ≅ (A'[σ'])⟨wk_id⟩ ] &
            TeleRedEq Γ h _ _ D D' (projT2 P Γ t u wk_id h ht) ts us }
      | _, _ => Empty_set
      end
  | _, _ => fun _ _ _ => Empty_set
  end.

(** [TeleRedAdequate R Γ σ σ' D D' P]: every pack of [P] is adequate to
    the relation [R], as PolyRedPackAdequate asks of a polynomial's. *)
Fixpoint TeleRedAdequate@{i j k} (R : list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{k})
  (Γ : list term) (σ σ' : nat -> term) (D D' : list term) {struct D}
  : TeleRedPack@{i j} Γ σ σ' D D' -> Type@{k} :=
  match D, D' return TeleRedPack@{i j} Γ σ σ' D D' -> Type@{k} with
  | nil, nil => fun _ => unit
  | A :: D, A' :: D' => fun P =>
      prod (forall Δ (ρ : Δ ≤ Γ) (h : [ |- Δ ]), LRPackAdequate R (projT1 P Δ ρ h))
        (forall Δ a b (ρ : Δ ≤ Γ) (h : [ |- Δ ]) ha,
           TeleRedAdequate R Δ _ _ D D' (projT2 P Δ a b ρ h ha))
  | _, _ => fun _ => unit
  end.

(** A telescope of one entry: two terms related at its pack, at the
    identity weakening. *)
Example TeleRedEq_one Γ h σ σ' A A' (P : TeleRedPack Γ σ σ' (A :: nil) (A' :: nil)) t u :
  TeleRedEq Γ h σ σ' _ _ P (t :: nil) (u :: nil) =
  { ht : [ projT1 P Γ wk_id h | Γ ||- t ≅ u : (A[σ])⟨wk_id⟩ ≅ (A'[σ'])⟨wk_id⟩ ] & unit }.
Proof. reflexivity. Qed.

(** Related lists have the telescope's length. *)
Lemma TeleRedEq_length Γ h σ σ' D D' (P : TeleRedPack Γ σ σ' D D') ts us :
  TeleRedEq Γ h σ σ' D D' P ts us -> length ts = length D /\ length us = length D.
Proof.
  revert Γ h σ σ' D' P ts us; induction D as [|A D IH];
    intros Γ h σ σ' [|A' D'] P [|t ts] [|u us] H; cbn in *; try contradiction.
  - split; reflexivity.
  - destruct H as [ht H]. destruct (IH _ _ _ _ _ _ _ _ H). split; f_equal; assumption.
Qed.

End TeleRed.
