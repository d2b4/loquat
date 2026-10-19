(** Notations for renaming and substitution that mention no terms:
    composition, extension, renaming and substitution by the classes of
    Autosubst 2, single substitution and shift, with the renaming of
    substitutions, shared by the systems built from LogRel-Coq.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/AutoSubst/Extra.v at commit 9ca549d, the parts that do not
    mention terms. Moved here from the copies of AutoSubst/Extra.v in
    MLTT, MLTTSigmaId, MLTTSigmaId_WeakJ, MLTTUniverses and MLTTTarget
    on 2026-10-19.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.AutoSubst.core, LibLogRel.AutoSubst.unscoped.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel.AutoSubst Require Import core unscoped.

Declare Scope asubst_scope.
Delimit Scope asubst_scope with asub.

Arguments funcomp {X Y Z}%_type_scope (g f)%_function_scope.

Notation "f >> g" := (funcomp g f) (at level 50) : function_scope.

Notation "s .: sigma" := (scons s sigma) (at level 55, sigma at next level, right associativity) : asubst_scope.

Notation "s ⟨ xi1 ⟩" := (ren1 xi1 s) (at level 7, left associativity, format "s ⟨ xi1 ⟩") : asubst_scope.
(* Notation "⟨ xi ⟩" := (ren1 xi) (at level 1, left associativity, format "⟨ xi ⟩") : function_scope. *)

Notation "s [ sigma ]" := (subst1 sigma s) (at level 7, left associativity, format "s '/' [ sigma ]") : asubst_scope.

Notation "s '..'" := (scons s ids) (at level 1, format "s ..") : asubst_scope.

Notation "↑" := (shift) : asubst_scope.

#[global] Open Scope asubst_scope.

#[global] Instance Ren1_subst {Y Z : Type} `{Ren1 (nat -> nat) Y Z} :
  (Ren1 (nat -> nat) (nat -> Y) (nat -> Z)) :=
  fun ρ σ i => (σ i)⟨ρ⟩.

Arguments ren1 {_ _ _}%_type_scope {Ren1} _ !_/.
Arguments Ren1_subst {_ _ _} _ _/.
