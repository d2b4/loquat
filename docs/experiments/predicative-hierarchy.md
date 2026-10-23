# Predicative hierarchy for D3's relation

## Question

Can D3's logical relation be defined in Rocq predicatively (no
quantification over large types inside `Prop`) with an unbounded
hierarchy (a universe `U j` for every natural number `j`, not a fixed
number of levels)? This is the owner's requirement of 2026-10-19
([decisions](../process/decisions.md)). The experiment informs the choice
of D3's relation, which D3's Stab under substitution, Safe, Norm, Cons
and Dec wait on, and with them the later cells of D4 and D5.

LogRel-Coq's reducibility is an inductive relation indexed by the
predicate that decodes a reducible type, and the decoding of `U j` at a
level above `j` is the reducibility of level `j`. So the predicate of
`U j` lives one Rocq universe above the predicates of level `j`, and a
relation indexed by a natural-number level would need every level in
one Rocq universe. Agda avoids this with induction-recursion
(`graded-type-theory`); McTT avoids it with an impredicative `Prop`.

## Variants

Each variant is a scratch model, not a directory under `theories/`:
four of the five do not build, and none is a system. They were compiled
on 2026-10-19 with Rocq 9.1.1 and Equations from the repository's
switch, and are reproduced in full at the end of this note. They share
a closed language (`Common.v`) with variables, `U j`, Π, a unit type
`Top` with its element `tt`, λ and application, and instantiation of
the outermost variable. Each model decodes types into predicates on
terms (`tm -> Type`) or relations (`tm -> tm -> Type`) and has the
universe, unit and Π cases; reduction, contexts and weakening are left
out, since the question is only where the definitions fit in Rocq's
universes.

- (A) One inductive relation `LR : nat -> tm -> (tm -> Type) -> Type`,
  whose universe case decodes `U j` as the reducible types of level
  `j`, `{R & LR j a R}`.
- (B) LogRel-Coq's shape: one inductive `LRc l rec` per level, over the
  decodings `rec` of the levels below, tied by recursion on the level.
- (C) McTT's shape (option 2 of the backlog): PERs on the domain,
  `per_univ_elem` by well-founded recursion on the level as in McTT's
  `theories/Core/Semantic/PER/Definitions.v` (commit `2643df3`), with
  its `exists R'` read predicatively, as a Σ over relations in `Type`.
- (D) `graded-type-theory`'s shape: a kit `{Ty; Tm}` per level by
  well-founded recursion, with its induction-recursion encoded as an
  inductive family indexed by the decoding, and `Ty` packing the
  family with its index.
- (E) Codes stratified by ordinal stages. Within a level, a Π code at
  stage `Os o` takes its domain and codomain codes from stage `o`, so
  no definition refers to the decoding being defined; the codes of a
  level are the codes at some stage, and every level's codes and
  decodings live in one Rocq universe `a`. A lift brings the codes of
  lower levels in at stage 0.

## Measures

| Variant | Lines | Definition | `U j` a type at level `l > j` | `U 0 : U 1` | Π closed under any codomain family |
| --- | --- | --- | --- | --- | --- |
| (A) | 9 | rejected | | | |
| (B), fixed universes | 17 | rejected | | | |
| (B), inferred universes | 18 + 10 | accepted | yes | rejected | not reached |
| (C) | 24 | rejected | | | |
| (D) | 17 + 10 | accepted | rejected | | |
| (E) | 59 | accepted | yes | yes | needs a stage bound; adding it is rejected (`E2.v`, 46) |

Lines count each file with `wc -l`, plus `Common.v` (11 lines) for
each. The errors:

- (A): `Non strictly positive occurrence of "LR"`: the universe case
  mentions `LR` in its own index.
- (B) with explicit universes `a` for predicates and `b` for the
  relation: the Σ `{R : tm -> Type@{a} & LR l' a R}` has type
  `Type@{max(Set,a+1,b)}` where `Type@{a}` is expected
  (`Cannot enforce a < a`).
- (B) with universes left to Rocq: the fixpoint is accepted, because
  Rocq gives the Σ's relations a universe `LR.u3` below the index
  universe. Each `U j` is then a type at each level above `j`, but the
  derivation that `U 0` is an element of `U 1` needs the predicate of
  `U 0`, which lives above `LR.u3`, as one of those relations:
  `Cannot enforce LR.u3 = ... because ... < LR.u3`. This is the failure
  the backlog line of 2026-10-19 recorded.
- (C): McTT's `relation` is one definition, in one universe, so the Σ
  over relations is not a relation: `Cannot enforce relation.u0 <
  relation.u0`. McTT itself quantifies over `relation domain` inside
  `Prop` (`per_univ`, and the constructor arguments of
  `per_univ_elem_core`), which needs `Prop`'s impredicativity, so
  option 2 as it stands does not meet the requirement.
- (D): the kit is accepted, as (B) is, with the packed predicates in a
  universe below the kit's. The universe case then fails earlier than
  in (B): `U 1` is not a type of level 2, since the decoding of `U 1`
  is a field of the kit, `cannot ensure that "tm -> Type@{Kit.u0}" is
  a subtype of "tm -> Type@{kit_functional.u0}"`. Encoding
  induction-recursion as an inductive family indexed by the decoding
  needs the decoding's type to be small, and `tm -> Type` is not.
- (E): the definition, `U 0 : U 1` at level 2 (`U0_in_U1`) and
  `Π (X : U 0). X` at level 1 (`pi_U0_ty`) are accepted, all in one
  universe `a`. A Π code needs one stage for all its codomain codes. In
  `pi_U0_ty` the lift gives every code of level 0 at stage 0, so one
  exists; in general the codomain codes vary with the argument and its
  evidence, and their bound is a limit over the evidence of the domain,
  a type of the level. Adding such limits, `Olim (X : Type@{a}) (f : X
  -> Ord)`, puts the ordinals in `Type@{a+1}`: `Universe
  inconsistency. Cannot enforce a < a`. Limits over `nat`, or over
  terms, stay in `Type@{a}`.

Effort: one session, about an hour of model building, after reading
McTT's PER definitions.

## What broke or surprised

- Universe inference hides the failure. (B) and (D) are accepted as
  definitions because Rocq picks smaller universes for the quantified
  predicates; the failure appears only in a derivation that puts a
  universe inside a larger one. A model of this question has to derive
  `U 0 : U 1`, not just define the relation.
- McTT's well-founded recursion on the level, the first candidate the
  owner named, is the same construction as (B) and (C): recursion on
  the level does not change where the decoding of `U j` lives.
- (E) moves the obstacle from the definition to the fundamental lemma.
  Its definitions fit in one universe, but proving that every
  well-formed Π type has a code needs, for the codomain, a stage bound
  computed from data whose type is small: the term substituted, or
  natural numbers, rather than the evidence that it is reducible. The
  model did not try to compute such a bound. With large elimination
  from `ℕ` the stages of a family can grow with its argument, so the
  bound needs at least limits over `ℕ`.
- The Russell surface over a Tarski core (backlog, candidate work) does
  not change the question: the core's universes are D3's, and its
  relation is the one in question here.

## Verdict

No candidate meets the requirement as tested. (A), (B), (C) and (D)
fail at the universe case for the same reason: the decoding of `U j` is
the type of level `j`'s reducible types, which is one Rocq universe
above level `j`'s decodings, and recursion on the level, McTT's model
and the inductive-family encoding of induction-recursion each keep it
there. (E) is the only one that gets past the universe case, and its
open step is a fundamental lemma whose Π case bounds the stages of the
codomain codes by limits over small types. That is research, not
adaptation: no development found does it, and it is not known here
whether it can be done.

D3's relation therefore stays blocked on the owner. The choices this
leaves: develop (E), starting with its Π case on this model with a
natural-number type and large elimination; allow `Prop`'s
impredicativity, as McTT; or bound the hierarchy. Confidence is high
for the four failures, which are Rocq's universe checker's errors, and
low for (E), whose decisive step was not attempted.

**Decision (2026-10-19, owner, recorded in `docs/process/decisions.md`).** Option (C)
as McTT writes it was chosen: the requirement is about D3, which has a
universe for every level and no impredicative sort, and D3's
metatheory may use `Prop`'s impredicativity, as McTT's PER model does.
The failure of (C) above is that of its reading in `Type`.

## The models

### `Common.v`

```coq
From Stdlib Require Import PeanoNat.
Inductive tm : Set :=
| var (n : nat) | tU (j : nat) | tPi (A B : tm) | tTop | ttt
| tlam (t : tm) | tapp (t u : tm).
Fixpoint inst (k : nat) (a t : tm) : tm :=
  match t with
  | var n => if Nat.eqb n k then a else var n
  | tU j => tU j | tPi A B => tPi (inst k a A) (inst (S k) a B)
  | tTop => tTop | ttt => ttt
  | tlam t => tlam (inst (S k) a t) | tapp t u => tapp (inst k a t) (inst k a u)
  end.
```

### (A) `A.v`

```coq
Require Import Common.
(* (A) one inductive relation indexed by the level, the universe case
   carrying the reducibility of the level below. *)
Inductive LR : nat -> tm -> (tm -> Type) -> Type :=
| LRU l j : j < l -> LR l (tU j) (fun a => { R : tm -> Type & LR j a R })
| LRTop l : LR l tTop (fun t => t = ttt)
| LRPi l A B (RA : tm -> Type) (RB : forall a, RA a -> tm -> Type) :
    LR l A RA -> (forall a (e : RA a), LR l (inst 0 a B) (RB a e)) ->
    LR l (tPi A B) (fun f => forall a (e : RA a), RB a e (tapp f a)).
```

### (B) `B.v`, with fixed universes

```coq
Require Import Common.
From Stdlib Require Import Arith.
(* (B) each level an instance of one inductive over the levels below,
   the levels tied by recursion on the level. *)
Universes a b.
Inductive LRc (l : nat) (rec : forall j, j < l -> tm -> Type@{a})
  : tm -> (tm -> Type@{a}) -> Type@{b} :=
| LRU j (h : j < l) : LRc l rec (tU j) (rec j h)
| LRTop : LRc l rec tTop (fun t => t = ttt)
| LRPi A B (RA : tm -> Type@{a}) (RB : forall a, RA a -> tm -> Type@{a}) :
    LRc l rec A RA -> (forall a (e : RA a), LRc l rec (inst 0 a B) (RB a e)) ->
    LRc l rec (tPi A B) (fun f => forall a (e : RA a), RB a e (tapp f a)).
Fixpoint LR (l : nat) : tm -> (tm -> Type@{a}) -> Type@{b} :=
  match l with
  | 0 => LRc 0 (fun j h => False_rect _ (Nat.nlt_0_r j h))
  | S l' => LRc (S l') (fun j h a => { R : tm -> Type@{a} & LR l' a R })
  end.
```

`B2.v` is `B.v` with the universe annotations and the `Universes` line
removed, followed by:

```coq
Lemma U0_at_1 : { R : tm -> Type & LR 1 (tU 0) R }.
Proof. exists (fun a => { R : tm -> Type & LR 0 a R }). simpl. exact (LRU 1 _ 0 (Nat.lt_0_succ 0)). Qed.
```

### (B) `B4.v`

```coq
Require Import Common B2.
Local Open Scope type_scope.
(* U 0 is an element of U 1: the predicate of U 1 at level 2 holds of tU 0. *)
Lemma U0_in_U1 : { R : tm -> Type & LR 2 (tU 1) R * R (tU 0) }.
Proof.
  exists (fun a => { R : tm -> Type & LR 1 a R }). split.
  - exact (LRU 2 _ 1 (le_n 2)).
  - exists (fun a => { R : tm -> Type & LR 0 a R }).
    exact (LRU 1 _ 0 (le_n 1)).
Qed.
```

### (C) `C.v`

```coq
Require Import Common.
From Stdlib Require Import Arith.
From Equations Require Import Equations.
Local Open Scope type_scope.
(* (C) McTT's PER model, per_univ_elem by well-founded recursion on the
   level, with `exists R'` read as a Σ in Type. *)
Definition relation := tm -> tm -> Type.
Inductive per_core (i : nat) (rec : forall j, j < i -> relation)
  : relation -> tm -> tm -> Type :=
| per_univ j (lt : j < i) : per_core i rec (rec j lt) (tU j) (tU j)
| per_top : per_core i rec (fun t t' => (t = ttt) * (t' = ttt)) tTop tTop
| per_pi A B A' B' (RA : relation) (RB : forall c c', RA c c' -> relation) :
    per_core i rec RA A A' ->
    (forall c c' (e : RA c c'), per_core i rec (RB c c' e) (inst 0 c B) (inst 0 c' B')) ->
    per_core i rec (fun f f' => forall c c' (e : RA c c'), RB c c' e (tapp f c) (tapp f' c'))
      (tPi A B) (tPi A' B').
Equations per_univ_elem (i : nat) : relation -> tm -> tm -> Type by wf i lt :=
| i => per_core i (fun j lt a a' => { R' : relation & per_univ_elem j R' a a' }).
Definition per_univ (i : nat) : relation := fun a a' => { R' : relation & per_univ_elem i R' a a' }.
Lemma U0_in_U1 : per_univ 1 (tU 0) (tU 0).
Proof.
  exists (fun a a' => { R' : relation & per_univ_elem 0 R' a a' }).
  rewrite per_univ_elem_equation_1. exact (per_univ 1 _ 0 (le_n 1)).
Qed.
```

### (D) `D.v` and `D2.v`

```coq
Require Import Common.
From Stdlib Require Import Arith.
From Equations Require Import Equations.
(* (D) graded-type-theory's kit, with its induction-recursion encoded as
   an inductive family indexed by the decoding (Hancock et al.'s
   encoding): Ty packs the family with its index. *)
Record Kit := { Ty : tm -> Type ; Tm : forall A, Ty A -> tm -> Type }.
Inductive LRf (l : nat) (rec : forall j, j < l -> Kit)
  : tm -> (tm -> Type) -> Type :=
| LRU j (lt : j < l) : LRf l rec (tU j) (Ty (rec j lt))
| LRTop : LRf l rec tTop (fun t => t = ttt)
| LRPi A B (RA : tm -> Type) (RB : forall a, RA a -> tm -> Type) :
    LRf l rec A RA -> (forall a (e : RA a), LRf l rec (inst 0 a B) (RB a e)) ->
    LRf l rec (tPi A B) (fun f => forall a (e : RA a), RB a e (tapp f a)).
Equations kit (l : nat) : Kit by wf l lt :=
| l => {| Ty := fun A => { R : tm -> Type & LRf l (fun j lt => kit j) A R } ;
          Tm := fun A d t => projT1 d t |}.
```

```coq
Require Import Common D.
From Equations Require Import Equations.
Local Open Scope type_scope.
Lemma U0_in_U1 : { d : Ty (kit 2) (tU 1) & Tm (kit 2) (tU 1) d (tU 0) }.
Proof.
  rewrite !kit_equation_1. cbn.
  unshelve eexists. { eexists. exact (LRU 2 _ 1 (le_n 2)). }
  cbn. rewrite !kit_equation_1. cbn.
  eexists. exact (LRU 1 _ 0 (le_n 1)).
Qed.
```

### (E) `E.v`

```coq
Require Import Common.
From Stdlib Require Import Arith.
From Equations Require Import Equations.
Local Open Scope type_scope.
(* (E) codes stratified by ordinal stages: within a level, Π's codomain
   codes come from the stage below, so no definition refers to itself;
   a level's codes are the codes at some stage, all in one universe. *)
Universe a.
Record Kit := { Code : tm -> Type@{a} ; El : forall A, Code A -> tm -> Type@{a} }.
Inductive Ord : Type@{a} := O0 | Os (o : Ord) | Onat (f : nat -> Ord).
Section Level.
Context (l : nat) (rec : forall j, j < l -> Kit).
Section Step.
Context (C : tm -> Type@{a}) (E : forall A, C A -> tm -> Type@{a}).
Inductive Step : tm -> Type@{a} :=
| sOld A (c : C A) : Step A
| sU j (lt : j < l) : Step (tU j)
| sLift j (lt : j < l) A (c : Code (rec j lt) A) : Step A
| sTop : Step tTop
| sPi A B (dA : C A) (dB : forall a, E A dA a -> C (inst 0 a B)) : Step (tPi A B).
Definition ElStep A (s : Step A) : tm -> Type@{a} :=
  match s with
  | sOld A c => E A c
  | sU j lt => Code (rec j lt)
  | sLift j lt A c => El (rec j lt) A c
  | sTop => fun t => t = ttt
  | sPi A B dA dB => fun f => forall a (e : E A dA a), E _ (dB a e) (tapp f a)
  end.
End Step.
Fixpoint stage (o : Ord) : { C : tm -> Type@{a} & forall A, C A -> tm -> Type@{a} } :=
  match o with
  | O0 => existT _ (Step (fun _ => Empty_set) (fun _ e => match e with end))
                   (ElStep _ _)
  | Os o => existT _ (Step (projT1 (stage o)) (projT2 (stage o))) (ElStep _ _)
  | Onat f => existT _ (fun A => { n : nat & projT1 (stage (f n)) A })
                   (fun A c => projT2 (stage (f (projT1 c))) A (projT2 c))
  end.
Definition levelKit : Kit :=
  {| Code := fun A => { o : Ord & projT1 (stage o) A } ;
     El := fun A c => projT2 (stage (projT1 c)) A (projT2 c) |}.
End Level.
Equations kit (l : nat) : Kit by wf l lt :=
| l => levelKit l (fun j _ => kit j).

(* U 0 is an element of U 1, both read at level 2. *)
Lemma U0_in_U1 : { d : Code (kit 2) (tU 1) & El (kit 2) (tU 1) d (tU 0) }.
Proof.
  rewrite kit_equation_1. exists (existT _ O0 (sU _ _ _ _ 1 (le_n 2))). cbn.
  rewrite kit_equation_1. exact (existT _ O0 (sU _ _ _ _ 0 (le_n 1))).
Qed.

(* Π (X : U 0). X is a type of level 1: its codomain ranges over every
   code of level 0, at one stage, through the lift. *)
Lemma pi_U0_ty : Code (kit 1) (tPi (tU 0) (var 0)).
Proof.
  rewrite kit_equation_1. exists (Os O0). cbn.
  unshelve eapply sPi. { exact (sU _ _ _ _ 0 (le_n 1)). }
  intros X eX. exact (sLift _ _ _ _ 0 (le_n 1) X eX).
Qed.
```

`E2.v` is `E.v` before its lemmas, with the constructor `Olim (X :
Type@{a}) (f : X -> Ord)` added to `Ord` and its case to `stage`.
