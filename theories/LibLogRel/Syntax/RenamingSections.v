(** Sections of renamings: a renaming with a left inverse is injective,
    and sections are closed under identity, composition, the successor
    and lifting under a binder, and a section renames whatever a
    renaming does. They mention no terms, so the systems built from
    LogRel-Coq share them.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Sections.v at commit 9ca549d, up to section_wk, and
    its instance Ren1_sec.
    Moved here unchanged from the copies of Syntax/Sections.v in MLTT,
    MLTTSigmaId, MLTTSigmaId_WeakJ, MLTTUniverses and MLTTTarget.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.Utils, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Nat Morphisms.
From Loquat.LibLogRel Require Import Utils.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
Import UnscopedNotations.

Arguments id {_} _/.
Arguments Datatypes.id {_} _/.
Arguments funcomp {X Y Z}%_type_scope (g f)%_function_scope _/.

Record section {A B : Type} {f : A -> B} :=
  { sec_fun :> B -> A ; sec_ok : f >> sec_fun =1 id }.

Arguments section {_ _} _.

Lemma section_inj {A B} (f : A -> B) (x x' : A) :
  section f ->
  f x = f x' ->
  x = x'.
Proof.
  intros [? sec] ? ; red in sec ; cbn in *.
  rewrite <- (sec x), <- (sec x').
  now f_equal.
Qed.

Lemma section_id {A : Type} : section (@id A).
Proof.
  exists id.
  reflexivity.
Qed.

Lemma section_compose {A B C : Type} (f : A -> B) (g : B -> C) :
  section f -> section g -> section (f >> g).
Proof.
  intros [f' Hf] [g' Hg].
  exists (g' >> f').
  intros ?.
  red in Hf, Hg ; cbn in *.
  now rewrite Hg, Hf.
Qed.

Lemma section_S : section S.
Proof.
  exists pred.
  reflexivity.
Qed.

Lemma section_up f : section f -> section (up_ren f).
Proof.
  intros [f' Hf].
  exists (up_ren f').
  intros [] ; cbn.
  1: reflexivity.
  red in Hf ; cbn in *.
  now rewrite Hf.
Qed.

#[global] Instance Ren1_sec {Y Z : Type} {f : nat -> nat} `(ren : Ren1 (nat -> nat) Y Z) :
  (Ren1 (section f) Y Z) := fun s t => t⟨s.(sec_fun)⟩.

Arguments Ren1_sec {_ _ _} _ _/.
