(** The type of the successor case of the recursor on the natural
    numbers, generic over the terms: a class stating it as the Π type
    it unfolds to and the substitution of the successor, and the
    substitution of a term for the variable of the lifted substitution
    in it.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024): the definition
    elimSuccHypTy of theories/AutoSubst/Extra.v, stated here as the
    class's law, and the lemma liftSubst_singleSubst_eq of
    theories/LogicalRelation/Introductions/Nat.v, at commit 9ca549d.
    Moved here from the copies of LogicalRelation/Introductions/Nat.v
    in MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a
    parameter and the proof by AutoSubst's simplification replaced by
    the laws of substitution; each of those systems instantiates the
    class by computation on its definition of elimSuccHypTy.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.TermFormers, LibLogRel.AutoSubst.core,
    LibLogRel.AutoSubst.unscoped, LibLogRel.AutoSubst.SubstNotations,
    LibLogRel.Syntax.SubstitutionLaws.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import SubstitutionLaws.
Import UnscopedNotations.

Open Scope asubst_scope.

(** The type of the successor case is the Π type over the natural
    numbers of the arrow from the motive to the motive at the
    successor of the variable, and substitution goes under the
    successor. *)
Class ElimSuccHypLaws {term : Set} `{Rel : HasRel term} `{Prod : HasProd term}
  `{Nat : HasNat term} `{Succ : HasSucc term}
  `{RenT : Ren1 (nat -> nat) term term}
  `{SubstT : Subst1 (nat -> term) term term} `{VarT : Var nat term}
  (elimSuccHypTy : term -> term) := {
  elimSuccHypTy_eq P : elimSuccHypTy P =
    Prod Nat (Prod P (P[Succ (Rel 0) .: ↑ >> ids])⟨↑⟩) ;
  Succ_subst n (σ : nat -> term) : (Succ n)[σ] = Succ n[σ] }.

Section ElimSuccLaws.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {SLaws : SubstitutionLaws term}.

(** Substituting a term for the first variable, keeping the others,
    then substituting for that variable, is substituting the first
    substitute substituted. *)
Lemma liftSubst_singleSubst_eq {t u v : term} :
  t[u .: ↑ >> ids][v..] = t[u[v..]..].
Proof.
  rewrite subst_comp; apply subst_ext; intros [|n]; cbv [funcomp shift];
    cbn; [reflexivity|].
  now rewrite subst_var.
Qed.

End ElimSuccLaws.
