(** The reducibility of the natural numbers and of terms at them, in
    Prop, for the logical relations of D3 and D5, generic over the
    terms: types that reduce to the natural numbers, and the reducible
    equality of their terms, which reduce to zero, to successors of
    related terms, or to convertible neutrals. Each of those systems'
    LogicalRelation/Definition/Nat.v re-exports these and names them
    for its natural numbers.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Nat.v at commit 9ca549d, its
    NatRedTy, NatRedTmEq and NatPropEq, here in Prop. Moved here from
    the copies of that file in MLTTUniverses and MLTTTarget, with the
    terms made a parameter and the natural numbers, zero and the
    successor made implicit arguments.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments.

Section Nat.
  Context {term : Set} {Nat Zero : term} {Succ : term -> term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Record NatRedTy (Γ : list term) (A B : term) : Set := {
    NatRedTy_redL : [Γ |- A :⤳*: Nat] ;
    NatRedTy_redR : [Γ |- B :⤳*: Nat] ;
  }.

  Variable (Γ : list term).

  Inductive NatRedTmEq : term -> term -> Prop :=
  | Build_NatRedTmEq {t u} (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : Nat])
      (redR : [Γ |- u :⤳*: nfR : Nat])
      (eq : [Γ |- nfL ≅ nfR : Nat])
      (prop : NatPropEq nfL nfR) : NatRedTmEq t u
  with NatPropEq : term -> term -> Prop :=
  | zeroReq : NatPropEq Zero Zero
  | succReq {n n'} : NatRedTmEq n n' -> NatPropEq (Succ n) (Succ n')
  | neReq {n n'} :
      [Γ |- n : Nat] -> [Γ |- n' : Nat] -> [Γ |- n ~ n' : Nat] ->
      NatPropEq n n'.

  Scheme NatRedTmEq_mut_ind := Induction for NatRedTmEq Sort Prop
    with NatPropEq_mut_ind := Induction for NatPropEq Sort Prop.

End Nat.
