(** Three laws of renaming that the files generic over the terms
    assume: renaming respects pointwise equality of renamings, renaming
    by the identity does nothing, and two renamings compose. Each system
    built from LogRel-Coq gives an instance from the lemmas its
    AutoSubst files generate (extRen_term, rinstId'_term and
    renRen_term).

    Source: Written here, following the renaming lemmas that
    Autosubst 2 (Stark, Schäfer and Kaiser, CPP 2019) generates for
    LogRel-Coq's terms.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.Utils, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
Import UnscopedNotations.

Class RenamingLaws (term : Set) `{Ren1 (nat -> nat) term term} := {
  ren_ext (ξ ζ : nat -> nat) : ξ =1 ζ -> forall t : term, t⟨ξ⟩ = t⟨ζ⟩ ;
  ren_id (t : term) : t⟨id⟩ = t ;
  ren_comp (ξ ζ : nat -> nat) (t : term) : t⟨ξ⟩⟨ζ⟩ = t⟨ξ >> ζ⟩
}.
