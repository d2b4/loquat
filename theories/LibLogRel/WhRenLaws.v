(** Weak-head normal forms under renaming, generic over the terms: a
    term is a neutral, a weak-head normal form, a type or a positive
    type exactly when its renaming is. Each system's
    LogicalRelation/Definition/Prelude.v gives an instance, from its
    Syntax/NormalFormsRen.v.

    Source: Written here, for the deduplication of the systems built
    from LogRel-Coq: the fields are the statements of whne_ren,
    whnf_ren, isType_ren and isPosType_ren of LogRel-Coq's
    theories/Syntax/NormalForms.v at commit 9ca549d, which the systems'
    Syntax/NormalFormsRen.v prove.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.Utils, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.

Open Scope asubst_scope.

Class WhRenLaws {term : Set} `{RenT : Ren1 (nat -> nat) term term}
  (isType isPosType whnf whne : term -> Type) := {
  whne_ren_iff (ρ : nat -> nat) t : whne t⟨ρ⟩ <~> whne t ;
  whnf_ren_iff (ρ : nat -> nat) t : whnf t⟨ρ⟩ <~> whnf t ;
  isType_ren_iff (ρ : nat -> nat) A : isType A⟨ρ⟩ <~> isType A ;
  isPosType_ren_iff (ρ : nat -> nat) A : isPosType A⟨ρ⟩ <~> isPosType A }.
