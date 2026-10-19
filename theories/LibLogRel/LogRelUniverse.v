(** The two type levels of the logical relations of the systems built
    from LogRel-Coq, and the reducibility of the universe and of terms
    at the universe, generic over the terms. Each system's
    LogicalRelation/Definition/Universe.v re-exports these definitions,
    names the records for its universe and weak-head normal types, and
    gives the access to their weak-head normal forms, whose proofs use
    its normal-form constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Universe.v at commit 9ca549d:
    TypeLevel, TypeLevelLt, LtSubst, elim, ltInd, the records URedTy,
    URedTm and URedTmEq, and URedTy.wfCtx.
    Moved here from the copies of that file in MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the universe
    and the weak-head normal types made implicit arguments, and the
    type of the reducibility relation written out in place of RedRel.
    The lemmas level_unique and level_unique', headline theorems of each
    system, stay in each system's file.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.GenericProperties,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude, LibLogRel.AutoSubst,
    LibLogRel.Syntax.RenamingLaws.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics JudgmentNotations GenericJudgments
  GenericProperties NotationsLogRel LogRelPrelude.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Universe levels *)

Inductive TypeLevel : Set :=
  | zero : TypeLevel
  | one  : TypeLevel.

Inductive TypeLevelLt : TypeLevel -> TypeLevel -> Set :=
  | Oi : TypeLevelLt zero one.

Notation "A << B" := (TypeLevelLt A B).

Definition LtSubst {l} (h : l = one) : zero << l.
Proof.
  rewrite h.
  constructor.
Qed.

Definition elim {l : TypeLevel} (h : l << zero) : False :=
  match h in _ << lz return (match lz with | zero => False | one => True end) with
    | Oi => I
  end.

Definition ltInd (P : TypeLevel -> Type) (ih : (forall l, (forall l', l' << l -> P l') -> P l))
  : forall l, P l.
Proof.
  assert (P zero) by (apply ih; intros ? []%elim).
  intros []; tea; apply ih; intros ? h; now inversion h.
Qed.

(** ** Reducibility of the universe *)

Module URedTy.

  Record URedTy {term : Set} {U : term} `{ta : tag} `{!WfType term ta}
    `{!RedType term ta} {l} {Γ : list term} {A B : term}
  : Set := {
    level  : TypeLevel;
    lt  : level << l;
    redL : [ Γ |- A  :⤳*: U ] ;
    redR : [ Γ |- B  :⤳*: U ] ;
  }.

  Arguments URedTy {_ _ _ _ _}.

  Definition wfCtx {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term} {U : term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term)}
    {l} {Γ : list term} {A B : term} : URedTy (U := U) l Γ A B -> [|- Γ].
  Proof. intros []; timeout 1 gen_typing. Qed.

End URedTy.

Export URedTy(URedTy,Build_URedTy).

Module URedTm.

  Record URedTm {term : Set} {U : term} {isType : term -> Set} `{ta : tag}
    `{!Typing term ta} `{!RedTerm term ta}
    {level : TypeLevel} {Γ : list term} {t : term}
  : Set := {
    te : term;
    red : [ Γ |- t :⤳*: te : U (* level *) ];
    type : isType te;
  }.

  Arguments URedTm {_ _ _ _ _ _}.

  Record URedTmEq@{i j} {term : Set} {U : term} {isType : term -> Set}
    `{ta : tag} `{!WfType term ta}
    `{!Typing term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    {l} {rec : forall {l'}, l' << l ->
      list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{j}}
    {Γ : list term} {A B : term} {R : URedTy (U := U) l Γ A B} {t u}
  : Type@{j} := {
      redL : URedTm (U := U) (isType := isType) R.(URedTy.level) Γ t ;
      redR : URedTm (U := U) (isType := isType) R.(URedTy.level) Γ u ;
      eq   : [ Γ |- redL.(te) ≅ redR.(te) : U ];
      relEq : [ rec R.(URedTy.lt) | Γ ||- t ≅ u ] ;
  }.

  Arguments URedTmEq {_ _ _ _ _ _ _ _ _ _} rec.

End URedTm.

Export URedTm(URedTm,Build_URedTm,URedTmEq,Build_URedTmEq).
