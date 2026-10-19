(** The reducibility of the type of natural numbers and of terms at it,
    for the logical relations of the systems built from LogRel-Coq,
    generic over the terms. Each system's
    LogicalRelation/Definition/Nat.v re-exports these definitions, names
    them for its natural numbers, gives the access to their weak-head
    normal forms, whose proofs use its normal-form constructors, and
    proves its induction principle NatRedEqInduction from the combined
    scheme here.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Nat.v at commit 9ca549d: the
    record NatRedTy, the mutual inductive NatRedTmEq and NatPropEq, and
    their schemes.
    Moved here from the copies of that file in MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter and ℕ, zero and
    successor made implicit arguments. The lemma NatRedEqInduction, a
    headline theorem of each system, stays in each system's file.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.LogRelNe.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments LogRelNe.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of natural number type *)
Module NatRedTy.

  Record NatRedTy {term : Set} {Nat : term} `{ta : tag}
    `{!WfType term ta} `{!RedType term ta}
    {Γ : list term} {A B : term}
  : Set :=
  {
    redL : [Γ |- A :⤳*: Nat] ;
    redR : [Γ |- B :⤳*: Nat]
  }.

  Arguments NatRedTy {_ _ _ _ _}.

End NatRedTy.

Export NatRedTy(NatRedTy, Build_NatRedTy).


Module NatRedTmEq.
Section NatRedTmEq.
  Context {term : Set} {Nat Zero : term} {Succ : term -> term} `{ta : tag}
    `{!Typing term ta} `{!ConvNeuConv term ta} `{!ConvTerm term ta}
    `{!RedTerm term ta} {Γ : list term}.

  Inductive NatRedTmEq : term -> term -> Set :=
  | Build_NatRedTmEq {t u}
    (nfL nfR : term)
    (redL : [Γ |- t :⤳*: nfL : Nat])
    (redR : [Γ |- u :⤳*: nfR : Nat ])
    (eq : [Γ |- nfL ≅ nfR : Nat])
    (prop : NatPropEq nfL nfR) : NatRedTmEq t u

  with NatPropEq : term -> term -> Set :=
  | zeroReq :
    NatPropEq Zero Zero
  | succReq {n n'} :
    NatRedTmEq n n' ->
    NatPropEq (Succ n) (Succ n')
  | neReq {ne ne'} : NeNf.RedTmEq Γ Nat ne ne' -> NatPropEq ne ne'.

Scheme NatRedTmEq_mut_rect := Induction for NatRedTmEq Sort Type with
    NatPropEq_mut_rect := Induction for NatPropEq Sort Type.

Combined Scheme _NatRedInduction from
  NatRedTmEq_mut_rect,
  NatPropEq_mut_rect.

Combined Scheme _NatRedEqInduction from
  NatRedTmEq_mut_rect,
  NatPropEq_mut_rect.

End NatRedTmEq.
Arguments NatRedTmEq {_ _ _ _ _ _ _ _ _}.
Arguments NatPropEq {_ _ _ _ _ _ _ _ _}.
End NatRedTmEq.

Export NatRedTmEq(NatRedTmEq,Build_NatRedTmEq, NatPropEq).
