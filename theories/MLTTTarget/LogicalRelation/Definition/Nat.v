(** Reducibility of D5's natural numbers: types that reduce to [tNat],
    and the reducible equality of their terms, which reduce to zero, to
    successors of related terms, or to convertible neutrals.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Nat.v at commit 9ca549d, its
    NatRedTy, NatRedTmEq and NatPropEq, here in Prop.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Nat,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.

Section Nat.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Record NatRedTy (Γ : context) (A B : term) : Set := {
    NatRedTy_redL : [Γ |- A :⤳*: tNat] ;
    NatRedTy_redR : [Γ |- B :⤳*: tNat] ;
  }.

  Variable (Γ : context).

  Inductive NatRedTmEq : term -> term -> Prop :=
  | Build_NatRedTmEq {t u} (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : tNat])
      (redR : [Γ |- u :⤳*: nfR : tNat])
      (eq : [Γ |- nfL ≅ nfR : tNat])
      (prop : NatPropEq nfL nfR) : NatRedTmEq t u
  with NatPropEq : term -> term -> Prop :=
  | zeroReq : NatPropEq tZero tZero
  | succReq {n n'} : NatRedTmEq n n' -> NatPropEq (tSucc n) (tSucc n')
  | neReq {n n'} :
      [Γ |- n : tNat] -> [Γ |- n' : tNat] -> [Γ |- n ~ n' : tNat] ->
      NatPropEq n n'.

  Scheme NatRedTmEq_mut_ind := Induction for NatRedTmEq Sort Prop
    with NatPropEq_mut_ind := Induction for NatPropEq Sort Prop.

End Nat.
