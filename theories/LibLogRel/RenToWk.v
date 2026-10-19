(** A tactic that turns renamings by shifts back into well-formed
    weakenings, so that stability under weakening applies, generic over
    the terms: it takes the renaming function and the lifting of
    renamings that AutoSubst generates for them, and each system
    defines its renToWk by applying it to its own.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: renToWk0 and renToWk.
    Moved here from the copies of GenericTypingRenToWk.v in MLTT,
    MLTTSigmaId, MLTTSigmaId_WeakJ, MLTTUniverses and MLTTTarget, with
    upRen_term_term and ren_term made arguments.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.JudgmentNotations, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations,
    LibLogRel.Syntax.RawWeakening, LibLogRel.Syntax.WellWeakening,
    LibLogRel.Syntax.WellWeakeningLemmas,
    LibLogRel.Syntax.WeakeningSubstLemmas, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.LibLogRel Require Import JudgmentNotations.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RawWeakening WellWeakening
  WellWeakeningLemmas WeakeningSubstLemmas.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

(** A tactic to transform applications of (untyped) renamings back to (well-typed) weakenings,
so that we can use stability by weakening. *)

Ltac renToWk0_with upr judg :=
  lazymatch judg with
  (** Type judgement, weakening *)
  | [?X ,, ?Y |- ?T⟨↑⟩ ] =>
    replace T⟨↑⟩ with T⟨@wk1 _ _ _ X Y⟩ by apply (wk1_ren_on X Y T)
  (** Type judgement, lifting of weakening *)
  | [?X ,, ?Y ,, ?Z⟨↑⟩ |- _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 _ _ _ X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- ?T⟨upr ↑⟩ ] =>
    replace T⟨upr ↑⟩ with T⟨wk_up Z (@wk1 _ _ _ X Y)⟩ by apply (wk_up_wk1_ren_on _ upr _)
  (* Type judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩  |- ?T⟨upr _⟩ ] =>
    replace T⟨upr r⟩ with T⟨wk_up Y r⟩ by apply (wk_up_wk1_ren_on _ upr _)

  (** Type conversion judgement, weakening *)
  | [?X ,, ?Y |- ?T⟨↑⟩ ≅ _ ] =>
    replace T⟨↑⟩ with T⟨@wk1 _ _ _ X Y⟩ by apply (wk1_ren_on X Y T)
  | [?X ,, ?Y |- _ ≅ ?T⟨↑⟩ ] =>
    replace T⟨↑⟩ with T⟨@wk1 _ _ _ X Y⟩ by apply (wk1_ren_on X Y T)
  (** Type conversion judgement, lifting of weakening *)
  | [?X ,, ?Y ,, ?Z⟨↑⟩ |- _ ≅ _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 _ _ _ X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- ?T⟨upr ↑⟩ ≅ _ ] =>
    replace T⟨upr ↑⟩ with T⟨wk_up Z (@wk1 _ _ _ X Y)⟩ by apply (wk_up_wk1_ren_on _ upr _)
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- _ ≅ ?T⟨upr ↑⟩ ] =>
    replace T⟨upr ↑⟩ with T⟨wk_up Z (@wk1 _ _ _ X Y)⟩ by apply (wk_up_wk1_ren_on _ upr _)
  (* Type conversion judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩  |- ?T⟨upr _⟩ ≅ _ ] =>
    replace T⟨upr r⟩ with T⟨wk_up Y r⟩ by apply (wk_up_wk1_ren_on _ upr _)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩  |- _ ≅ ?T⟨upr _⟩ ] =>
    replace T⟨upr r⟩ with T⟨wk_up Y r⟩ by apply (wk_up_wk1_ren_on _ upr _)

  (** Term judgement, weakening *)
  | [?X ,, ?Y |- _ : ?T⟨↑⟩ ] =>
    replace T⟨↑⟩ with T⟨@wk1 _ _ _ X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y |- ?t⟨↑⟩ : _ ] =>
    replace t⟨↑⟩ with t⟨@wk1 _ _ _ X Y⟩ by apply wk1_ren_on
  (** Term judgement, lifting of weakening *)
  | [?X ,, ?Y ,, ?Z⟨↑⟩ |- _ : _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 _ _ _ X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- _ : ?T⟨upr ↑⟩ ] =>
    replace T⟨upr ↑⟩ with T⟨wk_up Z (@wk1 _ _ _ X Y)⟩ by apply (wk_up_wk1_ren_on _ upr _)
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- ?t⟨upr ↑⟩ : _ ] =>
    replace t⟨upr ↑⟩ with t⟨wk_up Z (@wk1 _ _ _ X Y)⟩ by apply (wk_up_wk1_ren_on _ upr _)
  (** Term judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ |- _ : ?T⟨upr _⟩ ] =>
    replace T⟨upr r⟩ with T⟨wk_up Y r⟩ by apply (wk_up_ren_on _ upr _)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ |- ?t⟨upr _⟩ : _ ] =>
    replace t⟨upr r⟩ with t⟨wk_up Y r⟩ by apply (wk_up_ren_on _ upr _)

  (** Term conversion judgement, weakening *)
  | [?X ,, ?Y |- _ ≅ _ : ?T⟨↑⟩ ] =>
    replace T⟨↑⟩ with T⟨@wk1 _ _ _ X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y |- ?t⟨↑⟩ ≅ _ : _ ] =>
    replace t⟨↑⟩ with t⟨@wk1 _ _ _ X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y |- _ ≅ ?t⟨↑⟩ : _ ] =>
    replace t⟨↑⟩ with t⟨@wk1 _ _ _ X Y⟩ by apply wk1_ren_on
  (** Term conversion judgement, lifting of weakening *)
  | [?X ,, ?Y ,, ?Z⟨↑⟩ |- _ ≅ _ : _ ] =>
    replace Z⟨↑⟩ with Z⟨@wk1 _ _ _ X Y⟩ by apply wk1_ren_on
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- _ ≅ _ : ?T⟨upr ↑⟩ ] =>
    replace T⟨upr ↑⟩ with T⟨wk_up Z (@wk1 _ _ _ X Y)⟩ by apply (wk_up_wk1_ren_on _ upr _)
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- ?t⟨upr ↑⟩ ≅ _ : _ ] =>
    replace t⟨upr ↑⟩ with t⟨wk_up Z (@wk1 _ _ _ X Y)⟩ by apply (wk_up_wk1_ren_on _ upr _)
  | [?X ,, ?Y ,, ?Z⟨_⟩ |- _ ≅ ?t⟨upr ↑⟩ : _ ] =>
    replace t⟨upr ↑⟩ with t⟨wk_up Z (@wk1 _ _ _ X Y)⟩ by apply (wk_up_wk1_ren_on _ upr _)
  (** Term conversion judgement, lifting *)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ |- _ ≅ _ : ?T⟨upr _⟩ ] =>
    replace T⟨upr r⟩ with T⟨wk_up Y r⟩ by apply (wk_up_ren_on _ upr _)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ |- ?t⟨upr _⟩ ≅ _ : _ ] =>
    replace t⟨upr r⟩ with t⟨wk_up Y r⟩ by apply (wk_up_ren_on _ upr _)
  | [?X ,, ?Y⟨wk_to_ren ?r⟩ |- _ ≅ ?t⟨upr _⟩ : _ ] =>
    replace t⟨upr r⟩ with t⟨wk_up Y r⟩ by apply (wk_up_ren_on _ upr _)


  end.

Ltac renToWk_with ren upr :=
  fold ren;
  repeat change (ren ?x ?y) with y⟨x⟩;
  repeat change S with ↑;
  repeat lazymatch goal with
  | [ _ : _ |- ?G] => renToWk0_with upr G
  end.
