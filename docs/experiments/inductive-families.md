# Inductive families on a small system

In progress, batch 4 of at most six, 2026-11-16. Item 8 of the owner's
decision of 2026-11-16 ([decisions](../process/decisions.md)):
inductive types, experiment first, on a small system, then a variant
of D5 with them, its schema and technique chosen under the
reversible-decision rule. Like [route (g)](cubical-reuse-route-g.md)
and the [predicative hierarchy](predicative-hierarchy.md), it works on
scratch files outside the repository and changes no file under
`theories/`; they are reproduced in full under "Scratch code", so that
the next batch starts from them.

## Question

Can a schema of parameterized and indexed inductive families, with
eliminators that compute judgmentally on constructors, be specified
and its metatheory proved on a small dependent system; and which
representation should D5's variant take?

- (A) A schema of global declarations: each family is a former
  `Ind d ps is` with constructors `Con d k ps xs` and an eliminator
  `Elim d ps P bs is t`, typed from its declaration, as in Rocq and
  Agda.
- (B) One former of indexed W-types, trees whose node shapes and
  branchings depend on an index, into which each declared family
  elaborates, its indices constrained by identity types, so that the
  ι-rules hold judgmentally through J's computation on `refl`.

Outcomes. If (A)'s model and its eliminator's case go through on the
small system, D5's variant takes (A). If (A) fails there and (B) goes
through, D5's variant takes (B), with a tag that keeps elaborated
families apart (below). If neither goes through within the budget, the
experiment is inconclusive, records what was learned, and the variant
waits.

One point against (B) is known before it is built: elaborated
families are not generative. A parameter that no constructor uses
leaves no trace in the W-type, so `GraphQuotient A R` and
`GraphQuotient A R'` (item 9 of the same decision, whose point
constructor ignores `R`) would elaborate to one type, and the path
axiom of the full relation would identify the points of the quotient
by the empty one, whose eliminator separates them. Batch 5 checks this
on the small system.

Left out by the small system, so not shown by the result: universes
beyond one (D5 has a cumulative hierarchy of Tarski universes with
codes, so large elimination is untested); Σ with η, unit, booleans
and sums as D5 has them natively; neutral terms and reduction (the
model is of closed terms, so normalisation of open terms and the
deciders are untested); mutual and nested families; and argument
types that are not small. Not decided by it: how D5's variant reuses
D5, whose syntax is closed, so that a variant with a new former cannot
import D5's files and would restate them, against the rule of
`systems-and-layers.md` that no new system starts from a copy; the
batch that plans the variant settles that.

## Plan

The open batches; batches 1 to 4 are recorded below.

5. (A)'s fundamental lemma over the model of batch 4: a context's
   relation on closing substitutions, a partial equivalence like the
   types'; the judgments' meanings (`Γ ⊨ A ≡ B` when, at related
   substitutions, both instances are reducible with equivalent
   relations, and `Γ ⊨ t ≡ u : A` when, besides, the instances of the
   terms are related); the rules of Π and the universe; then the
   schema's, family by family as the revision allows: the former, the
   constructors, and the eliminator by induction on `IndRel`, its
   ι-rule by weak-head expansion. Its likely cost is showing that the
   computed types (`motive_ty`, `branch_ty`, iterated Π-types) carry
   the relations the family's case carries (`RI`, `RA`). Then
   canonicity, a closed term of a family reducing to a constructor,
   and consistency, no closed term of the empty type. If the budget
   runs out here, the experiment records how far it reached and stops.
6. (B), as a probe: indexed W-types in the same language, their model's case, the
   natural numbers, vectors and the identity family elaborated with
   their ι-rules checked, and the generativity point above.
   Then the measures, the verdict, and the decision entry for D5's
   variant.

## Method

Scratch files `Syntax.v`, `Typing.v`, `Examples.v`, `Laws.v`,
`Inst.v`, `SchemaSubst.v`, `Subst.v`, `Model.v`, `ModelProps.v` and
`ModelExamples.v` import only `Stdlib`, under the
logical prefix `IF`, compiled in that order with
`rocq compile -Q . IF` from the repository's switch, Rocq 9.1.1. Lines
are counted without blank lines and comments.

## Batch 1: (A)'s specification

The language has variables, one universe `U` à la Russell, Π with
unannotated λ and η, and the schema's three forms. Terms are de Bruijn
indices with renaming and substitution written by hand; the schema's
forms hold lists of terms, a nested inductive, which `map` inside the
two `Fixpoint`s handles without a custom recursor.

A declaration has a parameter telescope, an index telescope over it,
and constructors, each a list of arguments and the indices it returns.
An argument is non-recursive, of a small type, or recursive, at given
indices and optionally under one binder (an infinitary argument, as
W's). A signature is a list of declarations, and a declaration names
only the families before it, so its family occurs in its constructors
only as a recursive argument's type, which gives strict positivity
syntactically.

The eliminator holds its motive and branches as terms of Π-types, not
as terms under binders: substitution then needs no arity from the
signature. The motive's type, each branch's type (arguments, then one
induction hypothesis per recursive argument) and the induction
hypotheses of the ι-rule are computed from the declaration, by
`motive_ty`, `branch_ty` and `ih_vals`. The judgments are typed:
`wf_ctx`, `wf_ty`, `ty`, `eq_ty` and `eq`, and `tys` and `eqs` for a
list against a telescope, each entry instantiated by the terms before
it. The ι-rule is typed: the eliminator of `Con d k ps xs` at the
constructor's indices equals the `k`-th branch applied to `xs` and to
the induction hypotheses.

Examples, all closed: the natural numbers, vectors over them, the
identity family, W-types and the empty type, as declarations; the
signature of the five well formed (`wf_Σ0`); `1 : ℕ`; a vector of
length one; `refl : Id ℕ 0 0`; a W node from a variable for its
branches, whose domain `(λ _. ℕ) 0` needs β; and the ι-step
`elim (succ 0) ≡ b1 0 (elim 0)` for a motive and branches given as
variables. The computed branch types of vectors and W-types were also
read off by `Eval cbn` and checked by hand.

Measures: `Syntax.v` 132 lines, `Typing.v` 113, `Examples.v` 149.

What surprised:

- A list of branches is checked against a telescope whose entries do
  not depend on each other; `branch_tys` lifts the `k`-th entry over
  the `k` branches before it, which the telescope's instantiation then
  drops, rather than adding a second list judgment.
- `eapply` of the constructor's or the ι-rule's typing does not unify
  with a goal whose type is computed, while the constructor is still
  an evar; the examples go through `ty_Con'`, which names it and takes
  the type as an equation, and `refine` with every argument given.
- The de Bruijn arithmetic of the computed types is the schema's main
  cost so far: an induction hypothesis lives under the arguments and
  the hypotheses before it, and an infinitary one under its binder too
  (`ih_ty`).
- A scratch file required as `Syntax` without a prefix loads Stdlib's
  `Syntax`; the files are required with `From IF`.

## Batch 2: (A)'s stability

Weakening and substitution of every judgment, closed under the global
context: `subst_judgments` proves, by one mutual induction over the
seven judgments, that each is stable under any class of substitutions
that types the variables and goes under a binder; `ty_weak` and
`wf_ty_weak` instantiate it with renamings, and `ty_subst1` with typed
substitutions, whose binder case uses weakening. A list judged against
a telescope goes to the telescope substituted under its entries
(`tele_subst`), which leaves a declaration's own telescopes unchanged.

The specification changed in three ways. The declaration's
well-formedness gained a scoping check (`decl_closed`): each telescope
entry, argument and return index has its free variables among the
parameters and the arguments before it, which substitution needs to
leave them alone and which typing in the telescope's context does not
give without a lemma of its own. `ty_lam` and `eq_beta` gained the
premise that the domain is a type, whose induction hypothesis the
binder case needs. The telescope operations recur on a counter
(`mapi`, `recs_from`) instead of pairing a list with its positions, so
that their lemmas go by induction on the list.

Measures, lines without blank lines and comments: syntax laws, an
induction principle for the nested syntax and the four composition
laws (`Laws.v`), 100; substitution through instantiation, closed terms
and telescopes (`Inst.v`), 141; the schema's computed forms commuting
with substitution (`SchemaSubst.v`), 200; the judgments' stability
(`Subst.v`), 248, of which the schema's six cases (former, constructor,
eliminator, their congruences and ι) take 62. The specification is now
`Syntax.v` 164 and `Typing.v` 114.

What surprised:

- Every computed form commutes with substitution with no condition but
  the declaration's scoping and the lengths of the parameter and
  argument lists, which the list judgments give
  (`motive_ty_subst`, `branch_ty_subst`, `ih_vals_subst`). The one
  general fact behind them is that substituting after instantiating a
  telescope by `ts` is instantiating by the substituted `ts` after
  substituting under `length ts` binders (`inst_subst`), which needs no
  scoping at all.
- The cost is de Bruijn arithmetic: an induction hypothesis's type
  lives under the arguments and the hypotheses before it, so each
  lifting has to be moved past `upn (n + r)`, split as `w + j`, by
  `subst_lift_at` and `subst_lift_under`; that and `rewrite` choosing
  the first `subst (upn _ _) _` in a goal took most of the batch.
- The ι-rule's case is no harder than the eliminator's: once the
  induction hypotheses commute with substitution, the substituted
  instance is the rule's own instance at the substituted terms.

## Batch 3: the schema revised, and the model defined

The revision planned after batch 2. A constructor is now a telescope
of non-recursive arguments, then its recursive arguments, whose
domains and indices depend on the parameters and the non-recursive
arguments only, as do its return indices (`c_args`, `c_recs`,
`c_ret`); a constructor's term still takes all its arguments in one
list, the non-recursive first. A declaration is well formed over the
signature's prefix before it (`wf_decl` uses `firstn d Σ`), which
replaces the check that it names only earlier families, and
`sig_weaken` carries any derivation over a prefix to the whole
signature. All five example families keep their form, and every
result of batches 1 and 2 was carried over; the induction-hypothesis
types got simpler, since every one now lives under the same arguments
(`ih_ty`, the argument at `var (m - 1)`).

The model, in `Model.v`, is a relation `LR rec A B R` on closed types,
in `Prop`, with the term relation `R` as an argument, as D5's is, and
two levels: `LR0` for the small types and `LR1`, whose universe case
decodes `LR0`. Its cases are the universe, Π, and the family's
(`LRInd`), which holds when both types are judgmentally a family's
former at equal parameters and indices related at the index telescope,
and carries one relation for each non-recursive argument type of each
constructor at each related prefix (`RA`) and one for each infinitary
argument's domain (`RD`), with premises that these are reducible and
that every return index and recursive argument's index list is related.
Its term relation, `IndRel`, is inductive, together with `RecRel` for
the recursive arguments: two terms are related when both are
judgmentally the same constructor with related non-recursive arguments
(`PreRel`) and recursive arguments related by `IndRel` again, an
infinitary one at every related pair of points. The revision is what
makes this definable: `RA` and `RD` are given before `IndRel`, since
no argument type depends on a recursive argument.

`ModelExamples.v` checks the definition on the natural numbers: `ℕ` is
reducible at level 0 (`N_red`), and `0` and `1` are in its relation.

Measures: the revision left the specification at `Syntax.v` 152 and
`Typing.v` 115 lines, and took `SchemaSubst.v` to 230 and `Subst.v` to
280, of which signature weakening is 34. The model is 86 lines, of
which the family's case and its relations are 58, against 7 for Π.

What surprised:

- Rocq rejected the first `LRInd` as not strictly positive: one premise
  was a `match` on whether a recursive argument has a domain, and the
  positivity check does not look into a `match` on a variable. Split
  into one premise per kind of argument, it is accepted, as is the
  relation's occurrence as the argument of `TeleRel`, a nested
  inductive. That nesting means Rocq's generated induction principle
  gives no hypothesis for the index telescopes, so batch 4 writes its
  own.
- A family's case has eleven premises against Π's five, because it has to
  carry the meaning of every type its constructors mention, at every
  prefix that can instantiate it.

## Batch 4: the model revised, and its properties

The model of batch 3 chose a type's case by judgmental equality (`conv
A (Pi A0 B0)`). Its properties could not be proved that way: the
conversion rule needs a type's relation to be unique (irrelevance), and
that needs a type equal to a Π-type to be neither the universe nor a
family, and `Pi A0 B0 ≡ Pi A1 B1` to give `A0 ≡ A1`, which are
injectivity and no-confusion of judgmental equality, facts that only a
model proves. Its two-sided family case also related the two sides'
constructors at their own parameters, so that its symmetry needed the
parameter lists' equality `eqs` to be symmetric, which is conversion
under equal substitutions, not proved in batch 2. The model was
revised (decision entry of 2026-11-16 in
[decisions](../process/decisions.md)):

- A closed weak-head reduction `red` (β, ι, and the head positions of
  an application and an eliminator) chooses a type's case, as D5's
  relation does; it is deterministic (`red_det`), so a type reduces to
  at most one head form (`reds_det`), and the cases cannot overlap.
- The relation is one-sided, `LR rec A R`, and `R` is a relation on
  untyped terms, as in PER models of type theory: a judgmental
  equality is read as relatedness, and the model checks no typing. A
  Π-type's case gains the premise that related arguments give
  equivalent codomain relations.
- The family's case carries relations for its index telescope (`RI`),
  as it does for the constructors' arguments (`RA`), in place of
  `TeleRel`; its relation `IndRel` asks both terms to reduce to the
  same constructor, the arguments related, and the family's indices
  related to the constructor's return indices at the left arguments
  (the identity family's indices to `refl`'s point). No occurrence of
  the relation is nested any more, so Rocq's generated induction
  principle reaches every premise, and the principle planned for this
  batch is not needed.

Proved, closed under the global context (`ModelProps.v`): every
relation is a partial equivalence and a type's relation is unique up to
equivalence (`LR_per_irr`, one induction, at a level whose small types
satisfy the same, so at both, `LR0_per_irr` and `LR1_per_irr`); the
relations can be replaced by equivalent ones (`LR_equiv`), types are
closed under reduction backwards (`LR_reds`) and terms under weak-head
expansion on either side (`LR_expand`); small types are types
(`LR_cumul`), with the same relation (`LR01_irr`). The family's part
is `IndRel_sym`, `IndRel_trans`, `IndRel_idx` (related indices give the
same relation) and `IndRel_transport` (equivalent carried relations
give the same relation), each by the mutual scheme of `IndRel` and
`RecRel`. The plan's "invariance under judgmental equality" became the
closure under expansion: the relations are untyped, and the
fundamental lemma meets β and ι as expansions. `ModelExamples.v` now
also shows `0` and `1` unrelated, and a β-redex related to `0`.

What the revision costs: the model says nothing about judgmental
equality, so canonicity becomes "a closed term of a family reduces to
a constructor"; consistency follows as before. Canonicity up to
judgmental equality would need subject reduction, which needs
injectivity of Π, which this model gives only after the fundamental
lemma.

Measures, lines without blank lines and comments: `Model.v` 96, of
which the family's relation is 26 and its case 33, against 6 for Π;
`ModelProps.v` 378: reduction 37, prefixes 40, the family's relation
151, and in the main induction the universe 9, Π 16 and the family 37;
`ModelExamples.v` 54.

What surprised:

- The batch-3 model's typed, two-sided relation hid the need for
  injectivity: its definition went through, and only its first
  property showed that nothing could compare two of its cases.
- The family takes most of the proof, as it took most of the
  definition: 188 of the main results' lines against Π's 16. The cost
  is in the bookkeeping of prefixes and of which recursive argument a
  `RecRel` step is at (`skipn r (c_recs c)`), not in any one step.
- The carried relations' premises quantify over every related pair of
  prefixes, not over the diagonal; then comparing two derivations of
  one family needs no partial equivalence of the second's relations,
  for which no induction hypothesis exists (`PreRel_transport`).
- `IndRel`'s transitivity changes no index; its symmetry does, through
  the case's premises on the return and recursive indices.

## Scratch code

As of batch 4.

### Syntax.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): syntax of a small dependent language, Π, one Russell universe
    and a schema of global inductive declarations, with de Bruijn
    renaming and substitution written by hand. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Local Open Scope bool_scope.

Inductive tm : Type :=
| var (n : nat)
| U
| Pi (A B : tm)
| lam (t : tm)
| app (t u : tm)
(** [Ind d ps is]: the family [d] at parameters [ps] and indices [is]. *)
| Ind (d : nat) (ps is : list tm)
(** [Con d k ps xs]: constructor [k] of [d] at [ps], arguments [xs]. *)
| Con (d k : nat) (ps xs : list tm)
(** [Elim d ps P bs is t]: [t : Ind d ps is] eliminated into the
    motive [P], a function of the indices and [t], with one branch,
    a function of the arguments and the induction hypotheses, for each
    constructor. *)
| Elim (d : nat) (ps : list tm) (P : tm) (bs is : list tm) (t : tm).

(** ** Renaming and substitution *)

Definition up_ren (r : nat -> nat) : nat -> nat :=
  fun n => match n with 0 => 0 | S n => S (r n) end.

Fixpoint ren (r : nat -> nat) (t : tm) : tm :=
  match t with
  | var n => var (r n)
  | U => U
  | Pi A B => Pi (ren r A) (ren (up_ren r) B)
  | lam t => lam (ren (up_ren r) t)
  | app t u => app (ren r t) (ren r u)
  | Ind d ps is => Ind d (map (ren r) ps) (map (ren r) is)
  | Con d k ps xs => Con d k (map (ren r) ps) (map (ren r) xs)
  | Elim d ps P bs is t =>
      Elim d (map (ren r) ps) (ren r P) (map (ren r) bs) (map (ren r) is) (ren r t)
  end.

(** [lift n t]: [t] under [n] more binders. *)
Definition lift (n : nat) : tm -> tm := ren (fun i => n + i).

Definition up (s : nat -> tm) : nat -> tm :=
  fun n => match n with 0 => var 0 | S n => lift 1 (s n) end.

Fixpoint upn (n : nat) (s : nat -> tm) : nat -> tm :=
  match n with 0 => s | S n => up (upn n s) end.

Fixpoint subst (s : nat -> tm) (t : tm) : tm :=
  match t with
  | var n => s n
  | U => U
  | Pi A B => Pi (subst s A) (subst (up s) B)
  | lam t => lam (subst (up s) t)
  | app t u => app (subst s t) (subst s u)
  | Ind d ps is => Ind d (map (subst s) ps) (map (subst s) is)
  | Con d k ps xs => Con d k (map (subst s) ps) (map (subst s) xs)
  | Elim d ps P bs is t =>
      Elim d (map (subst s) ps) (subst s P) (map (subst s) bs)
        (map (subst s) is) (subst s t)
  end.

(** [inst ts]: the substitution that instantiates a telescope's
    variables by [ts], in order, the last of [ts] for [var 0]. *)
Definition inst (ts : list tm) : nat -> tm :=
  fun i => if i <? length ts then nth (length ts - 1 - i) ts U
           else var (i - length ts).

(** [t[u]]: the outermost variable instantiated by [u]. *)
Definition subst1 (u t : tm) : tm := subst (inst [u]) t.

(** [below d t]: every family that [t] names comes before [d]. *)
Fixpoint below (d : nat) (t : tm) : bool :=
  match t with
  | var _ | U => true
  | Pi A B => below d A && below d B
  | lam t => below d t
  | app t u => below d t && below d u
  | Ind e ps is => (e <? d) && forallb (below d) ps && forallb (below d) is
  | Con e _ ps xs => (e <? d) && forallb (below d) ps && forallb (below d) xs
  | Elim e ps P bs is t =>
      (e <? d) && forallb (below d) ps && below d P && forallb (below d) bs
      && forallb (below d) is && below d t
  end.

(** [closedb n t]: [t]'s free variables are below [n]. *)
Fixpoint closedb (n : nat) (t : tm) : bool :=
  match t with
  | var i => i <? n
  | U => true
  | Pi A B => closedb n A && closedb (S n) B
  | lam t => closedb (S n) t
  | app t u => closedb n t && closedb n u
  | Ind _ ps is => forallb (closedb n) ps && forallb (closedb n) is
  | Con _ _ ps xs => forallb (closedb n) ps && forallb (closedb n) xs
  | Elim _ ps P bs is t =>
      forallb (closedb n) ps && closedb n P && forallb (closedb n) bs
      && forallb (closedb n) is && closedb n t
  end.

(** [tele_closed n D]: the [j]-th entry of the telescope [D] is
    closed below [n + j]. *)
Fixpoint tele_closed (n : nat) (D : list tm) : bool :=
  match D with [] => true | A :: D => closedb n A && tele_closed (S n) D end.

(** ** Iterated forms *)

Definition Pis (D : list tm) (B : tm) : tm := fold_right Pi B D.
Definition apps (t : tm) (us : list tm) : tm := fold_left app us t.

(** [vars n]: the variables of a telescope of length [n], the first
    one outermost. *)
Fixpoint vars (n : nat) : list tm :=
  match n with 0 => [] | S n => map (lift 1) (vars n) ++ [var 0] end.

(** [mapi f j l]: [f] applied to each element of [l] and its position,
    counted from [j]. *)
Fixpoint mapi {A B : Type} (f : nat -> A -> B) (j : nat) (l : list A) : list B :=
  match l with [] => [] | x :: l => f j x :: mapi f (S j) l end.

(** [inst_tele ps D]: the telescope [D], whose [j]-th entry lives under
    the parameters and the [j] entries before it, with the parameters
    instantiated by [ps]. *)
Definition inst_tele (ps : list tm) (D : list tm) : list tm :=
  mapi (fun j A => subst (upn j (inst ps)) A) 0 D.

(** ** The schema *)

(** A recursive argument, at indices [ix] and, if [dom] is [Some A],
    under a binder of type [A] (an infinitary argument, as [W]'s). [A]
    lives under the parameters and the constructor's non-recursive
    arguments, [ix] under them and [A]'s binder when there is one. *)
Definition recarg : Type := option tm * list tm.

(** A constructor: its non-recursive arguments, a telescope under the
    parameters; its recursive arguments, which come after them and
    depend on them only; and its return indices, under the parameters
    and the non-recursive arguments. *)
Record ctor : Type := { c_args : list tm; c_recs : list recarg; c_ret : list tm }.

(** A declaration: parameter types, each under the ones before;
    index types, under the parameters and the indices before; and the
    constructors. *)
Record decl : Type := { d_pars : list tm; d_idx : list tm; d_ctors : list ctor }.

Section Schema.
  Variable (d : nat) (D : decl).
  Let np := length (d_pars D).

  (** The type of a recursive argument, under the parameters and the
      [n] non-recursive arguments. *)
  Definition rec_ty (n : nat) (ra : recarg) : tm :=
    match ra with
    | (None, ix) => Ind d (map (lift n) (vars np)) ix
    | (Some A, ix) => Pi A (Ind d (map (lift (S n)) (vars np)) ix)
    end.

  (** All of a constructor's arguments as a telescope: the [r]-th
      recursive argument's type is lifted over the [r] before it. *)
  Definition arg_tele (c : ctor) : list tm :=
    let n := length (c_args c) in
    c_args c ++ mapi (fun r ra => lift r (rec_ty n ra)) 0 (c_recs c).

  (** The return indices at parameters [ps] and arguments [xs]. *)
  Definition con_ret (c : ctor) (ps xs : list tm) : list tm :=
    map (subst (inst (ps ++ firstn (length (c_args c)) xs))) (c_ret c).

  (** The motive's type at parameters [ps]: a function of the indices
      and of an element of the family at them, into the universe. *)
  Definition motive_ty (ps : list tm) : tm :=
    let ni := length (d_idx D) in
    Pis (inst_tele ps (d_idx D))
      (Pi (Ind d (map (lift ni) ps) (vars ni)) U).

  (** The type of the induction hypothesis for the [r]-th recursive
      argument, under [Γ], the [n] non-recursive and [m] recursive
      arguments and the [r] hypotheses before it, for the motive [P]
      and parameters [ps] in [Γ]. The argument is [var (m - 1)] there. *)
  Definition ih_ty (ps : list tm) (P : tm) (n m r : nat) (ra : recarg) : tm :=
    let w := m + r in
    match ra with
    | (None, ix) =>
        apps (lift (n + w) P)
          (map (fun t => lift w (subst (upn n (inst ps)) t)) ix ++ [var (m - 1)])
    | (Some A, ix) =>
        Pi (lift w (subst (upn n (inst ps)) A))
          (apps (lift (S (n + w)) P)
             (map (fun t => ren (up_ren (fun i => w + i)) (subst (upn (S n) (inst ps)) t)) ix
                ++ [app (var m) (var 0)]))
    end.

  Definition ih_tele (ps : list tm) (P : tm) (c : ctor) : list tm :=
    mapi (ih_ty ps P (length (c_args c)) (length (c_recs c))) 0 (c_recs c).

  (** The type of the branch for the constructor [k], [c]. *)
  Definition branch_ty (ps : list tm) (P : tm) (k : nat) (c : ctor) : tm :=
    let n := length (c_args c) in
    let m := length (c_recs c) in
    Pis (inst_tele ps (arg_tele c))
      (Pis (ih_tele ps P c)
         (apps (lift (n + (m + m)) P)
            (map (fun t => lift (m + m) (subst (upn n (inst ps)) t)) (c_ret c)
               ++ [Con d k (map (lift (n + (m + m))) ps) (map (lift m) (vars (n + m)))]))).

  (** As a telescope: the [k]-th entry is lifted over the [k] branches
      before it, which its instantiation drops again. *)
  Definition branch_tys (ps : list tm) (P : tm) : list tm :=
    mapi (fun k c => lift k (branch_ty ps P k c)) 0 (d_ctors D).

  (** The induction hypotheses of the ι-rule, for arguments [xs]. *)
  Definition ih_val (ps : list tm) (P : tm) (bs : list tm) (n : nat) (xs : list tm)
      (r : nat) (ra : recarg) : tm :=
    let pre := ps ++ firstn n xs in
    let x := nth (n + r) xs U in
    match ra with
    | (None, ix) => Elim d ps P bs (map (subst (inst pre)) ix) x
    | (Some _, ix) =>
        lam (Elim d (map (lift 1) ps) (lift 1 P) (map (lift 1) bs)
               (map (subst (up (inst pre))) ix) (app (lift 1 x) (var 0)))
    end.

  Definition ih_vals ps P bs (c : ctor) xs : list tm :=
    mapi (ih_val ps P bs (length (c_args c)) xs) 0 (c_recs c).

  (** Each recursive argument closed below the parameters and the [n]
      non-recursive arguments, its indices below them and its binder. *)
  Definition rec_closed (n : nat) (ra : recarg) : bool :=
    match ra with
    | (None, ix) => forallb (closedb (np + n)) ix
    | (Some A, ix) => closedb (np + n) A && forallb (closedb (S (np + n))) ix
    end.

  Definition decl_closed : bool :=
    tele_closed 0 (d_pars D) && tele_closed np (d_idx D)
    && forallb (fun c => let n := length (c_args c) in
                 tele_closed np (c_args c)
                 && forallb (rec_closed n) (c_recs c)
                 && forallb (closedb (np + n)) (c_ret c))
         (d_ctors D).
End Schema.
```

### Typing.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): the judgments over a global signature [Σ], a list of
    declarations, the family [d] being the [d]-th. Types are judged by
    [wf_ty] and [eq_ty], terms by [ty] and [eq]; a list of terms is
    judged against a telescope by [tys] and [eqs], whose entries are
    instantiated by the terms [pre] before them. *)
From Stdlib Require Import List.
Import ListNotations.
From IF Require Import Syntax.

Section Judgments.
  Variable Σ : list decl.

  Definition ctor_of (d k : nat) (D : decl) (c : ctor) : Prop :=
    nth_error Σ d = Some D /\ nth_error (d_ctors D) k = Some c.

  Inductive wf_ctx : list tm -> Prop :=
  | wf_nil : wf_ctx []
  | wf_cons Γ A : wf_ty Γ A -> wf_ctx (A :: Γ)

  with wf_ty : list tm -> tm -> Prop :=
  | wf_U Γ : wf_ctx Γ -> wf_ty Γ U
  | wf_Pi Γ A B : wf_ty Γ A -> wf_ty (A :: Γ) B -> wf_ty Γ (Pi A B)
  | wf_small Γ A : ty Γ A U -> wf_ty Γ A

  with ty : list tm -> tm -> tm -> Prop :=
  | ty_var Γ n A : wf_ctx Γ -> nth_error Γ n = Some A -> ty Γ (var n) (lift (S n) A)
  | ty_Pi Γ A B : ty Γ A U -> ty (A :: Γ) B U -> ty Γ (Pi A B) U
  | ty_lam Γ A B t : wf_ty Γ A -> ty (A :: Γ) t B -> ty Γ (lam t) (Pi A B)
  | ty_app Γ A B t u : ty Γ t (Pi A B) -> ty Γ u A -> ty Γ (app t u) (subst1 u B)
  | ty_Ind Γ d D ps is :
      nth_error Σ d = Some D ->
      tys Γ [] ps (d_pars D) -> tys Γ ps is (d_idx D) ->
      ty Γ (Ind d ps is) U
  | ty_Con Γ d k D c ps xs :
      ctor_of d k D c ->
      tys Γ [] ps (d_pars D) -> tys Γ ps xs (arg_tele d D c) ->
      ty Γ (Con d k ps xs) (Ind d ps (con_ret c ps xs))
  | ty_Elim Γ d D ps P bs is t :
      nth_error Σ d = Some D ->
      tys Γ [] ps (d_pars D) ->
      ty Γ P (motive_ty d D ps) ->
      tys Γ [] bs (branch_tys d D ps P) ->
      ty Γ t (Ind d ps is) ->
      ty Γ (Elim d ps P bs is t) (apps P (is ++ [t]))
  | ty_conv Γ t A B : ty Γ t A -> eq_ty Γ A B -> ty Γ t B

  with eq_ty : list tm -> tm -> tm -> Prop :=
  | eq_ty_U Γ : wf_ctx Γ -> eq_ty Γ U U
  | eq_ty_Pi Γ A A' B B' :
      wf_ty Γ A -> eq_ty Γ A A' -> eq_ty (A :: Γ) B B' -> eq_ty Γ (Pi A B) (Pi A' B')
  | eq_ty_small Γ A B : eq Γ A B U -> eq_ty Γ A B
  | eq_ty_sym Γ A B : eq_ty Γ A B -> eq_ty Γ B A
  | eq_ty_trans Γ A B C : eq_ty Γ A B -> eq_ty Γ B C -> eq_ty Γ A C

  with eq : list tm -> tm -> tm -> tm -> Prop :=
  | eq_refl Γ t A : ty Γ t A -> eq Γ t t A
  | eq_sym Γ t u A : eq Γ t u A -> eq Γ u t A
  | eq_trans Γ t u v A : eq Γ t u A -> eq Γ u v A -> eq Γ t v A
  | eq_conv Γ t u A B : eq Γ t u A -> eq_ty Γ A B -> eq Γ t u B
  | eq_Pi Γ A A' B B' :
      ty Γ A U -> eq Γ A A' U -> eq (A :: Γ) B B' U -> eq Γ (Pi A B) (Pi A' B') U
  | eq_lam Γ A B t t' : wf_ty Γ A -> eq (A :: Γ) t t' B -> eq Γ (lam t) (lam t') (Pi A B)
  | eq_app Γ A B t t' u u' :
      eq Γ t t' (Pi A B) -> eq Γ u u' A -> eq Γ (app t u) (app t' u') (subst1 u B)
  | eq_beta Γ A B t u :
      wf_ty Γ A -> ty (A :: Γ) t B -> ty Γ u A -> eq Γ (app (lam t) u) (subst1 u t) (subst1 u B)
  | eq_eta Γ A B t : ty Γ t (Pi A B) -> eq Γ (lam (app (lift 1 t) (var 0))) t (Pi A B)
  | eq_Ind Γ d D ps ps' is is' :
      nth_error Σ d = Some D ->
      eqs Γ [] ps ps' (d_pars D) -> eqs Γ ps is is' (d_idx D) ->
      eq Γ (Ind d ps is) (Ind d ps' is') U
  | eq_Con Γ d k D c ps ps' xs xs' :
      ctor_of d k D c ->
      eqs Γ [] ps ps' (d_pars D) -> eqs Γ ps xs xs' (arg_tele d D c) ->
      eq Γ (Con d k ps xs) (Con d k ps' xs')
        (Ind d ps (con_ret c ps xs))
  | eq_Elim Γ d D ps ps' P P' bs bs' is is' t t' :
      nth_error Σ d = Some D ->
      eqs Γ [] ps ps' (d_pars D) ->
      eq Γ P P' (motive_ty d D ps) ->
      eqs Γ [] bs bs' (branch_tys d D ps P) ->
      eqs Γ ps is is' (d_idx D) ->
      eq Γ t t' (Ind d ps is) ->
      eq Γ (Elim d ps P bs is t) (Elim d ps' P' bs' is' t') (apps P (is ++ [t]))
  (** ι: the eliminator on a constructor applies the constructor's
      branch to its arguments and to the induction hypotheses. *)
  | eq_iota Γ d k D c ps P bs b xs :
      ctor_of d k D c ->
      tys Γ [] ps (d_pars D) ->
      ty Γ P (motive_ty d D ps) ->
      tys Γ [] bs (branch_tys d D ps P) ->
      nth_error bs k = Some b ->
      tys Γ ps xs (arg_tele d D c) ->
      let is := con_ret c ps xs in
      eq Γ (Elim d ps P bs is (Con d k ps xs)) (apps b (xs ++ ih_vals d ps P bs c xs))
        (apps P (is ++ [Con d k ps xs]))

  (** [tys Γ pre ts Δ]: each [t] of [ts] has the type of its entry of
      [Δ], instantiated by [pre] and the terms of [ts] before it. *)
  with tys : list tm -> list tm -> list tm -> list tm -> Prop :=
  | tys_nil Γ pre : wf_ctx Γ -> tys Γ pre [] []
  | tys_cons Γ pre t ts A Δ :
      ty Γ t (subst (inst pre) A) -> tys Γ (pre ++ [t]) ts Δ -> tys Γ pre (t :: ts) (A :: Δ)

  with eqs : list tm -> list tm -> list tm -> list tm -> list tm -> Prop :=
  | eqs_nil Γ pre : wf_ctx Γ -> eqs Γ pre [] [] []
  | eqs_cons Γ pre t t' ts ts' A Δ :
      eq Γ t t' (subst (inst pre) A) -> eqs Γ (pre ++ [t]) ts ts' Δ ->
      eqs Γ pre (t :: ts) (t' :: ts') (A :: Δ).

  (** [small Γ Δ]: each entry of the telescope [Δ] is a small type in
      [Γ] and the entries before it. *)
  Inductive small : list tm -> list tm -> Prop :=
  | small_nil Γ : wf_ctx Γ -> small Γ []
  | small_cons Γ A Δ : ty Γ A U -> small (A :: Γ) Δ -> small Γ (A :: Δ).
End Judgments.

(** ** Well-formed signatures *)

(** A declaration is well formed when it is scoped, and, over the
    declarations before it: its telescopes are, its constructors'
    non-recursive arguments are small, the domains of their recursive
    arguments are small types and their indices fit the index
    telescope, as do the return indices. The family is named only in
    its recursive arguments' types, which gives strict positivity, and
    nothing a constructor's types depend on names it. *)
Definition wf_rec (Σ : list decl) (D : decl) (Γ : list tm) (n : nat) (ra : recarg) : Prop :=
  let pv k := map (lift k) (vars (length (d_pars D))) in
  match ra with
  | (None, ix) => tys Σ Γ (pv n) ix (d_idx D)
  | (Some A, ix) => ty Σ Γ A U /\ tys Σ (A :: Γ) (pv (S n)) ix (d_idx D)
  end.

Definition wf_decl (Σ : list decl) (d : nat) (D : decl) : Prop :=
  let Σd := firstn d Σ in
  let pars := rev (d_pars D) in
  decl_closed D = true /\
  wf_ctx Σd (rev (d_idx D) ++ pars) /\
  Forall (fun c =>
    let n := length (c_args c) in
    let Γ := rev (c_args c) ++ pars in
    small Σd pars (c_args c) /\
    Forall (wf_rec Σd D Γ n) (c_recs c) /\
    tys Σd Γ (map (lift n) (vars (length (d_pars D)))) (c_ret c) (d_idx D))
    (d_ctors D).

Definition wf_sig (Σ : list decl) : Prop :=
  forall d D, nth_error Σ d = Some D -> wf_decl Σ d D.
```

### Examples.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): five declarations, the natural numbers, vectors, the identity
    family, W-types and the empty type, with derivations of their
    formers and constructors and of one ι-step. *)
From Stdlib Require Import List.
Import ListNotations.
From IF Require Import Syntax Typing.

(** [ℕ], index 0: [zero] and [succ (n : ℕ)]. *)
Definition natD : decl :=
  {| d_pars := []; d_idx := [];
     d_ctors := [ {| c_args := []; c_recs := []; c_ret := [] |};
                  {| c_args := []; c_recs := [(None, [])]; c_ret := [] |} ] |}.
(** [Vec (A : U) : ℕ -> U], index 1: [nil : Vec A 0] and
    [cons (n : ℕ) (a : A) (v : Vec A n) : Vec A (succ n)]. *)
Definition vecD : decl :=
  {| d_pars := [U]; d_idx := [Ind 0 [] []];
     d_ctors := [ {| c_args := []; c_recs := []; c_ret := [Con 0 0 [] []] |};
                  {| c_args := [Ind 0 [] []; var 1]; c_recs := [(None, [var 1])];
                     c_ret := [Con 0 1 [] [var 1]] |} ] |}.
(** [Id (A : U) (a : A) : A -> U], index 2: [refl : Id A a a]. *)
Definition idD : decl :=
  {| d_pars := [U; var 0]; d_idx := [var 1];
     d_ctors := [ {| c_args := []; c_recs := []; c_ret := [var 0] |} ] |}.
(** [W (A : U) (B : A -> U)], index 3:
    [sup (a : A) (f : B a -> W A B)]. *)
Definition wD : decl :=
  {| d_pars := [U; Pi (var 0) U]; d_idx := [];
     d_ctors := [ {| c_args := [var 1]; c_recs := [(Some (app (var 1) (var 0)), [])];
                     c_ret := [] |} ] |}.
(** [⊥], index 4, with no constructor. *)
Definition emptyD : decl := {| d_pars := []; d_idx := []; d_ctors := [] |}.

Definition Σ0 : list decl := [natD; vecD; idD; wD; emptyD].

Notation N := (Ind 0 [] []).
Notation zero := (Con 0 0 [] []).
Notation succ n := (Con 0 1 [] [n]).

(** [ty_Con] with its constructor named and its type computed. *)
Lemma ty_Con' Σ Γ d k D c ps xs T :
  nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c ->
  T = Ind d ps (con_ret c ps xs) ->
  tys Σ Γ [] ps (d_pars D) -> tys Σ Γ ps xs (arg_tele d D c) ->
  ty Σ Γ (Con d k ps xs) T.
Proof. intros h1 h2 -> h3 h4. eapply ty_Con; [split|..]; eauto. Qed.

Lemma wf_nil' : wf_ctx Σ0 [].
Proof. constructor. Qed.

Lemma ty_N Γ : wf_ctx Σ0 Γ -> ty Σ0 Γ N U.
Proof. intros h. eapply ty_Ind; [reflexivity | cbn; constructor; auto | cbn; constructor; auto]. Qed.

Lemma wf_N Γ : wf_ctx Σ0 Γ -> wf_ty Σ0 Γ N.
Proof. intros h. apply wf_small, ty_N, h. Qed.

Lemma ty_zero Γ : wf_ctx Σ0 Γ -> ty Σ0 Γ zero N.
Proof.
  intros h. eapply (ty_Con' _ _ 0 0 natD); [reflexivity | reflexivity | reflexivity | cbn; cbn; constructor; auto | cbn; constructor; auto].
Qed.

Lemma ty_succ Γ n : ty Σ0 Γ n N -> wf_ctx Σ0 Γ -> ty Σ0 Γ (succ n) N.
Proof.
  intros hn h. eapply (ty_Con' _ _ 0 1 natD); [reflexivity | reflexivity | reflexivity | cbn; cbn; constructor; auto |].
  cbn. constructor; [exact hn | cbn; constructor; auto].
Qed.

Example ty_one : ty Σ0 [] (succ zero) N.
Proof. apply ty_succ; [apply ty_zero|]; constructor. Qed.

(** A vector of length one over [ℕ]: [cons 0 0 nil : Vec ℕ 1]. *)
Example ty_vec_one :
  ty Σ0 [] (Con 1 1 [N] [zero; zero; Con 1 0 [N] []]) (Ind 1 [N] [succ zero]).
Proof.
  pose proof wf_nil' as h.
  assert (hp : tys Σ0 [] [] [N] [U]) by (constructor; [apply ty_N, h | cbn; constructor; auto]).
  eapply (ty_Con' _ _ 1 1 vecD); [reflexivity | reflexivity | reflexivity | cbn; exact hp |].
  cbn. constructor; [apply ty_zero, h|].
  constructor; [cbn; apply ty_zero, h|].
  constructor; [|cbn; constructor; auto]. cbn.
  eapply (ty_Con' _ _ 1 0 vecD); [reflexivity | reflexivity | reflexivity | cbn; exact hp | cbn; constructor; auto].
Qed.

(** [refl : Id ℕ 0 0]. *)
Example ty_refl_zero : ty Σ0 [] (Con 2 0 [N; zero] []) (Ind 2 [N; zero] [zero]).
Proof.
  pose proof wf_nil' as h.
  eapply (ty_Con' _ _ 2 0 idD); [reflexivity | reflexivity | reflexivity | | cbn; constructor; auto].
  constructor; [apply ty_N, h|]. constructor; [cbn; apply ty_zero, h|]. cbn; constructor; auto.
Qed.

(** [W ℕ (λ _. ℕ) : U], and a node of it from a variable [f] for its
    branches: the branches' domain [(λ _. ℕ) 0] is [ℕ] by β. *)
Example ty_sup :
  ty Σ0 [Pi N (Ind 3 [N; lam N] [])] (Con 3 0 [N; lam N] [zero; var 0]) (Ind 3 [N; lam N] []).
Proof.
  assert (h0 : wf_ctx Σ0 []) by constructor.
  assert (hN : ty Σ0 [N] N U) by (apply ty_N; constructor; apply wf_N, h0).
  assert (hp : forall Γ, wf_ctx Σ0 Γ -> tys Σ0 Γ [] [N; lam N] [U; Pi (var 0) U]).
  { intros Γ h. constructor; [apply ty_N, h|]. constructor; [|cbn; constructor; auto].
    cbn. apply ty_lam; [apply wf_N, h|]. apply ty_N. constructor. apply wf_N, h. }
  assert (hW : ty Σ0 [] (Ind 3 [N; lam N] []) U)
    by (eapply ty_Ind; [reflexivity | apply hp, h0 | cbn; constructor; auto]).
  assert (h1 : wf_ctx Σ0 [Pi N (Ind 3 [N; lam N] [])]).
  { constructor. apply wf_Pi; [apply wf_N, h0|]. apply wf_small.
    eapply ty_Ind; [reflexivity | apply hp | cbn; constructor; auto]; constructor; apply wf_N, h0. }
  eapply (ty_Con' _ _ 3 0 wD); [reflexivity | reflexivity | reflexivity | cbn; apply hp, h1 |].
  cbn. constructor; [apply ty_zero, h1|]. constructor; [|cbn; constructor; auto]. cbn.
  eapply ty_conv; [eapply ty_var; [exact h1 | reflexivity] |]. cbn.
  apply eq_ty_Pi; [apply wf_N, h1 | |].
  - apply eq_ty_small, eq_sym.
    change N with (subst1 zero N) at 1.
    apply (eq_beta _ _ N U); [apply wf_N, h1 | apply ty_N | apply ty_zero, h1].
    constructor. apply wf_N, h1.
  - apply eq_ty_small, eq_refl. eapply ty_Ind; [reflexivity | apply hp | cbn; constructor; auto];
      constructor; apply wf_N, h1.
Qed.

(** [ty_var] and [ty_app] with their types computed. *)
Lemma ty_var' Σ Γ n A T :
  wf_ctx Σ Γ -> nth_error Γ n = Some A -> T = lift (S n) A -> ty Σ Γ (var n) T.
Proof. intros h1 h2 ->. apply ty_var; auto. Qed.

Lemma ty_app' Σ Γ A B t u T :
  ty Σ Γ t (Pi A B) -> ty Σ Γ u A -> T = subst1 u B -> ty Σ Γ (app t u) T.
Proof. intros h1 h2 ->. eapply ty_app; eauto. Qed.

(** One ι-step, for a motive [P] and branches [b0] and [b1] given as
    variables: [elim (succ 0) ≡ b1 0 (elim 0)]. *)
Section Iota.
  Let Pty := Pi N U.
  (** The context [P : ℕ -> U, b0 : P 0, b1 : Π (n : ℕ). P n -> P (succ n)],
      the last entry first. *)
  Let B1 := Pi N (Pi (app (var 2) (var 0)) (app (var 3) (succ (var 1)))).
  Let Γ := [B1; app (var 0) zero; Pty].
  Let elim t := Elim 0 [] (var 2) [var 1; var 0] [] t.

  Example iota_one :
    eq Σ0 Γ (elim (succ zero)) (apps (var 0) [zero; elim zero]) (app (var 2) (succ zero)).
  Proof.
    assert (h0 : wf_ctx Σ0 [Pty]).
    { constructor. apply wf_Pi; [apply wf_N; constructor | apply wf_U; constructor; apply wf_N; constructor]. }
    assert (h1 : wf_ctx Σ0 [app (var 0) zero; Pty]).
    { constructor. apply wf_small.
      eapply ty_app'; [eapply ty_var'; [exact h0 | reflexivity | reflexivity] | apply ty_zero, h0 | reflexivity]. }
    assert (h2 : wf_ctx Σ0 [N; app (var 0) zero; Pty]) by (constructor; apply wf_N, h1).
    assert (h3 : wf_ctx Σ0 [app (var 2) (var 0); N; app (var 0) zero; Pty]).
    { constructor. apply wf_small.
      eapply ty_app'; [eapply ty_var'; [exact h2 | reflexivity | reflexivity]
                      | eapply ty_var'; [exact h2 | reflexivity | reflexivity] | reflexivity]. }
    assert (hΓ : wf_ctx Σ0 Γ).
    { constructor. apply wf_Pi; [apply wf_N, h1|]. apply wf_Pi; [apply wf_small|].
      - eapply ty_app'; [eapply ty_var'; [exact h2 | reflexivity | reflexivity]
                        | eapply ty_var'; [exact h2 | reflexivity | reflexivity] | reflexivity].
      - apply wf_small. eapply ty_app'; [eapply ty_var'; [exact h3 | reflexivity | reflexivity] | |reflexivity].
        apply ty_succ; [|exact h3]. eapply ty_var'; [exact h3 | reflexivity | reflexivity]. }
    refine (eq_iota Σ0 Γ 0 1 natD {| c_args := []; c_recs := [(None, [])]; c_ret := [] |}
              [] (var 2) [var 1; var 0] (var 0) [zero] _ _ _ _ _ _);
      [split; reflexivity | cbn; constructor; exact hΓ | | | reflexivity | ].
    - eapply ty_var'; [exact hΓ | reflexivity | reflexivity].
    - cbn. constructor; [eapply ty_var'; [exact hΓ | reflexivity | reflexivity]|].
      constructor; [|constructor; exact hΓ].
      eapply ty_var'; [exact hΓ | reflexivity | reflexivity].
    - cbn. constructor; [apply ty_zero, hΓ | constructor; exact hΓ].
  Qed.
End Iota.

(** A tactic for the derivations below: typing by the syntax, save
    applications, which are given by hand. *)
Ltac tstep :=
  cbn; first
  [ apply wf_nil | apply wf_cons | apply wf_U
  | apply wf_Pi
  | apply small_nil | apply small_cons | apply tys_nil | apply tys_cons
  | apply ty_Pi
  | eapply ty_Ind; [reflexivity | |]
  | eapply ty_var'; [ | reflexivity | reflexivity ]
  | apply wf_small ].

(** The signature is well formed. *)
Lemma wf_Σ0 : wf_sig Σ0.
Proof.
  intros d D hd.
  destruct d as [|[|[|[|[|d]]]]]; cbn in hd; inversion hd; subst; clear hd;
    [| | | | | destruct d; discriminate].
  all: split; [reflexivity|]; split; [repeat tstep|].
  all: repeat (constructor || split); cbn.
  all: repeat tstep.
  all: try (eapply (ty_Con' _ _ 0 1 natD); [reflexivity | reflexivity | reflexivity | |]; repeat tstep).
  all: try (eapply (ty_Con' _ _ 0 0 natD); [reflexivity | reflexivity | reflexivity | |]; repeat tstep).
  all: try (eapply ty_app'; [eapply ty_var'; [ | reflexivity | reflexivity] | | reflexivity]; repeat tstep).
Qed.
```

### Laws.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): an induction principle for the nested syntax, and the laws of
    renaming and substitution. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
From IF Require Import Syntax.

(** ** Induction with lists of subterms *)

Section TmInd.
  Variable P : tm -> Prop.
  Hypotheses
    (hvar : forall n, P (var n)) (hU : P U)
    (hPi : forall A B, P A -> P B -> P (Pi A B))
    (hlam : forall t, P t -> P (lam t))
    (happ : forall t u, P t -> P u -> P (app t u))
    (hInd : forall d ps is, Forall P ps -> Forall P is -> P (Ind d ps is))
    (hCon : forall d k ps xs, Forall P ps -> Forall P xs -> P (Con d k ps xs))
    (hElim : forall d ps Q bs is t, Forall P ps -> P Q -> Forall P bs -> Forall P is ->
               P t -> P (Elim d ps Q bs is t)).

  Fixpoint tm_ind' (t : tm) : P t :=
    let fix list_ind (l : list tm) : Forall P l :=
      match l with
      | [] => Forall_nil _
      | t :: l => Forall_cons _ (tm_ind' t) (list_ind l)
      end in
    match t with
    | var n => hvar n
    | U => hU
    | Pi A B => hPi _ _ (tm_ind' A) (tm_ind' B)
    | lam t => hlam _ (tm_ind' t)
    | app t u => happ _ _ (tm_ind' t) (tm_ind' u)
    | Ind d ps is => hInd d _ _ (list_ind ps) (list_ind is)
    | Con d k ps xs => hCon d k _ _ (list_ind ps) (list_ind xs)
    | Elim d ps Q bs is t =>
        hElim d _ _ _ _ _ (list_ind ps) (tm_ind' Q) (list_ind bs) (list_ind is) (tm_ind' t)
    end.
End TmInd.

Lemma map_Forall_ext (f g : tm -> tm) l :
  Forall (fun t => f t = g t) l -> map f l = map g l.
Proof. induction 1; cbn; f_equal; auto. Qed.

Lemma map_Forall_id (f : tm -> tm) l : Forall (fun t => f t = t) l -> map f l = l.
Proof. induction 1; cbn; f_equal; auto. Qed.

(** Every case of a law by [tm_ind']: the lists by [map_map] and
    [map_Forall_ext], the rest by rewriting. *)
Ltac laws ih :=
  intros; cbn; f_equal;
  repeat match goal with
         | h : Forall _ ?l |- context [map _ (map _ ?l)] => rewrite map_map
         end;
  try (apply map_Forall_ext; eapply Forall_impl; [|eassumption]; cbn; intros);
  eauto.

(** ** Renaming *)

Lemma up_ren_ext r r' : (forall n, r n = r' n) -> forall n, up_ren r n = up_ren r' n.
Proof. intros h [|n]; cbn; auto. Qed.

Lemma ren_ext t : forall r r', (forall n, r n = r' n) -> ren r t = ren r' t.
Proof.
  induction t using tm_ind'; intros r r' h; cbn; f_equal; auto using up_ren_ext;
    apply map_Forall_ext; eapply Forall_impl; eauto; cbn; auto.
Qed.

Lemma ren_ren t : forall r r', ren r (ren r' t) = ren (fun n => r (r' n)) t.
Proof.
  induction t using tm_ind'; intros r r'; cbn; f_equal;
    try (rewrite map_map; apply map_Forall_ext; eapply Forall_impl; eauto; cbn; auto);
    try (rewrite IHt || rewrite IHt2 || rewrite IHt0; apply ren_ext; intros [|n]; reflexivity);
    auto.
Qed.

(** ** Substitution *)

Ltac lists :=
  try (rewrite map_map; apply map_Forall_ext; eapply Forall_impl; [|eassumption]; cbn; intros);
  try (apply map_Forall_ext; eapply Forall_impl; [|eassumption]; cbn; intros);
  try (apply map_Forall_id; eapply Forall_impl; [|eassumption]; cbn; intros).

Lemma up_ext s s' : (forall n, s n = s' n) -> forall n, up s n = up s' n.
Proof. intros h [|n]; cbn; f_equal; auto. Qed.

Lemma subst_ext t : forall s s', (forall n, s n = s' n) -> subst s t = subst s' t.
Proof.
  induction t using tm_ind'; intros s s' h; cbn; f_equal; lists; eauto using up_ext.
Qed.

Lemma ren_as_subst t : forall r, ren r t = subst (fun n => var (r n)) t.
Proof.
  induction t using tm_ind'; intros r; cbn; f_equal; lists; eauto;
    match goal with h : forall r, ren r ?t = _ |- _ =>
      rewrite h; apply subst_ext; intros [|n]; reflexivity end.
Qed.

Lemma subst_ren t : forall s r, subst s (ren r t) = subst (fun n => s (r n)) t.
Proof.
  induction t using tm_ind'; intros s r; cbn; f_equal; lists; eauto;
    match goal with h : forall s r, subst s (ren r ?t) = _ |- _ =>
      rewrite h; apply subst_ext; intros [|n]; reflexivity end.
Qed.

Lemma ren_subst t : forall r s, ren r (subst s t) = subst (fun n => ren r (s n)) t.
Proof.
  induction t using tm_ind'; intros r s; cbn; f_equal; lists; eauto;
    match goal with h : forall r s, ren r (subst s ?t) = _ |- _ =>
      rewrite h; apply subst_ext; intros [|n]; cbn; [reflexivity|];
      unfold lift; rewrite !ren_ren; reflexivity end.
Qed.

Lemma subst_subst t : forall s s', subst s (subst s' t) = subst (fun n => subst s (s' n)) t.
Proof.
  induction t using tm_ind'; intros s s'; cbn; f_equal; lists; eauto;
    match goal with h : forall s s', subst s (subst s' ?t) = _ |- _ =>
      rewrite h; apply subst_ext; intros [|n]; cbn; [reflexivity|];
      unfold lift; rewrite subst_ren, ren_subst; reflexivity end.
Qed.

Lemma subst_var t : subst var t = t.
Proof.
  induction t using tm_ind'; cbn; f_equal; lists; eauto;
    match goal with h : subst var ?t = ?t |- _ =>
      rewrite <- h at 2; apply subst_ext; intros [|n]; reflexivity end.
Qed.
```

### Inst.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): substitution through telescope instantiation, closed terms, and
    the computed forms of the schema. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From IF Require Import Syntax Laws.

(** ** Lifting under [upn] *)

Lemma upn_add k m s i : upn (k + m) s i = upn k (upn m s) i.
Proof. induction k as [|k ih] in i |- *; cbn; [reflexivity|]. apply up_ext; auto. Qed.

Lemma upn_lt n s i : i < n -> upn n s i = var i.
Proof.
  induction n as [|n ih] in i |- *; intros h; [lia|].
  destruct i as [|i]; cbn; [reflexivity|]. rewrite ih by lia. reflexivity.
Qed.

Lemma upn_ge n s i : upn n s (n + i) = lift n (s i).
Proof.
  induction n as [|n ih]; cbn.
  - unfold lift. rewrite ren_as_subst. symmetry.
    transitivity (subst var (s i)); [apply subst_ext; reflexivity | apply subst_var].
  - rewrite ih. unfold lift. rewrite ren_ren. reflexivity.
Qed.

Lemma upn_ext n s s' : (forall i, s i = s' i) -> forall i, upn n s i = upn n s' i.
Proof. induction n; cbn; auto. intros h. apply up_ext; auto. Qed.

(** A renaming [r] carried past a substitution. *)
Lemma subst_ren_commute s s' r t :
  (forall i, s' (r i) = ren r (s i)) -> subst s' (ren r t) = ren r (subst s t).
Proof.
  intros h. rewrite subst_ren, ren_subst. apply subst_ext. auto.
Qed.

Lemma subst_lift n s t : subst (upn n s) (lift n t) = lift n (subst s t).
Proof. apply subst_ren_commute. intros i. apply upn_ge. Qed.

Lemma subst_inst_lift ts t : subst (inst ts) (lift (length ts) t) = t.
Proof.
  unfold lift. rewrite subst_ren.
  transitivity (subst var t); [|apply subst_var]. apply subst_ext. intros i.
  unfold inst. destruct (Nat.ltb_spec (length ts + i) (length ts)); [lia|].
  f_equal. lia.
Qed.

(** ** Substitution through an instantiation *)

Lemma inst_subst_var s ts i :
  subst s (inst ts i) = subst (inst (map (subst s) ts)) (upn (length ts) s i).
Proof.
  destruct (Nat.ltb_spec i (length ts)) as [h|h].
  - rewrite upn_lt by auto. cbn [subst]. unfold inst. rewrite length_map.
    rewrite (proj2 (Nat.ltb_lt _ _) h).
    change U with (subst s U) at 2. rewrite map_nth. reflexivity.
  - unfold inst at 1. rewrite (proj2 (Nat.ltb_ge _ _) h). cbn [subst].
    replace i with (length ts + (i - length ts)) at 2 by lia.
    rewrite upn_ge.
    pose proof (subst_inst_lift (map (subst s) ts) (s (i - length ts))) as e.
    rewrite length_map in e. rewrite e. reflexivity.
Qed.

Lemma upn_comp j s s' i :
  subst (upn j s) (upn j s' i) = upn j (fun n => subst s (s' n)) i.
Proof.
  induction j as [|j ih] in i |- *; cbn; [reflexivity|].
  destruct i as [|i]; cbn; [reflexivity|].
  rewrite <- ih. apply (subst_lift 1).
Qed.

Lemma inst_subst s ts j t :
  subst (upn j s) (subst (upn j (inst ts)) t)
  = subst (upn j (inst (map (subst s) ts))) (subst (upn (j + length ts) s) t).
Proof.
  rewrite !subst_subst. apply subst_ext. intros i.
  rewrite upn_add, !upn_comp. apply upn_ext. apply inst_subst_var.
Qed.

(** With [j = 0]. *)
Lemma inst_subst0 s ts t :
  subst s (subst (inst ts) t) = subst (inst (map (subst s) ts)) (subst (upn (length ts) s) t).
Proof. apply (inst_subst s ts 0). Qed.

(** ** Closed terms *)

Lemma closed_subst t : forall n s, closedb n t = true ->
  (forall i, i < n -> s i = var i) -> subst s t = t.
Proof.
  induction t using tm_ind'; intros m s hc hs; cbn -[Nat.ltb] in *;
    [apply hs; apply Nat.ltb_lt; exact hc|..];
    repeat rewrite andb_true_iff in hc; f_equal;
    repeat match goal with
    | h : _ /\ _ |- _ => destruct h
    | h : forallb _ _ = true |- _ => rewrite forallb_forall in h
    end;
    try (apply map_Forall_id; rewrite Forall_forall in *; intros; eauto; fail);
    eauto.
  - eapply IHt2; eauto. intros [|i] hi; cbn; [reflexivity|]. rewrite hs by lia. reflexivity.
  - eapply IHt; eauto. intros [|i] hi; cbn; [reflexivity|]. rewrite hs by lia. reflexivity.
Qed.

Lemma closed_upn n s t : closedb n t = true -> subst (upn n s) t = t.
Proof. intros h. eapply closed_subst; eauto. intros. apply upn_lt; auto. Qed.

Lemma closedb_ren t : forall n m r, closedb n t = true -> (forall i, i < n -> r i < m) ->
  closedb m (ren r t) = true.
Proof.
  induction t using tm_ind'; intros n0 m r hc hr; cbn -[Nat.ltb] in *;
    repeat rewrite andb_true_iff in *;
    repeat match goal with
    | h : _ /\ _ |- _ => destruct h
    | h : forallb _ _ = true |- _ => rewrite forallb_forall in h
    end;
    repeat split;
    try (rewrite forallb_forall; intros x hx; apply in_map_iff in hx as [y [<- hy]];
         rewrite Forall_forall in *; eauto; fail);
    eauto.
  - apply Nat.ltb_lt. apply hr. apply Nat.ltb_lt. assumption.
  - eapply IHt2; eauto. intros [|i] hi; cbn; [lia|]. specialize (hr i). lia.
  - eapply IHt; eauto. intros [|i] hi; cbn; [lia|]. specialize (hr i). lia.
Qed.

Lemma closedb_lift k n t : closedb n t = true -> closedb (k + n) (lift k t) = true.
Proof. intros h. eapply closedb_ren; eauto. intros. lia. Qed.

Lemma vars_closed n : forallb (closedb n) (vars n) = true.
Proof.
  induction n as [|n ih]; cbn; [reflexivity|].
  rewrite forallb_app. apply andb_true_iff. split.
  - rewrite forallb_forall in *. intros x hx. apply in_map_iff in hx as [y [<- hy]].
    apply (closedb_lift 1). auto.
  - reflexivity.
Qed.

Lemma map_closed_upn n s l : forallb (closedb n) l = true -> map (subst (upn n s)) l = l.
Proof.
  intros h. apply map_Forall_id. rewrite Forall_forall. rewrite forallb_forall in h.
  intros. apply closed_upn. auto.
Qed.

(** ** Telescopes *)

Fixpoint tele_subst (b : nat) (s : nat -> tm) (D : list tm) : list tm :=
  match D with [] => [] | A :: D => subst (upn b s) A :: tele_subst (S b) s D end.

Lemma tele_closed_subst b s D : tele_closed b D = true -> tele_subst b s D = D.
Proof.
  induction D as [|A D ih] in b |- *; cbn; [reflexivity|].
  intros h. apply andb_true_iff in h as [h1 h2]. rewrite closed_upn, ih; auto.
Qed.

Lemma Pis_subst b s D B :
  subst (upn b s) (Pis D B) = Pis (tele_subst b s D) (subst (upn (b + length D) s) B).
Proof.
  induction D as [|A D ih] in b |- *; cbn.
  - rewrite Nat.add_0_r. reflexivity.
  - f_equal. rewrite <- Nat.add_succ_comm. apply (ih (S b)).
Qed.

Lemma apps_subst s t us : subst s (apps t us) = apps (subst s t) (map (subst s) us).
Proof. induction us as [|u us ih] in t |- *; cbn; auto. apply ih. Qed.

Lemma mapi_length {A B} (f : nat -> A -> B) j l : length (mapi f j l) = length l.
Proof. induction l in j |- *; cbn; auto. Qed.

Lemma inst_tele_subst s ps j0 D :
  tele_closed (length ps + j0) D = true ->
  tele_subst j0 s (mapi (fun j A => subst (upn j (inst ps)) A) j0 D)
  = mapi (fun j A => subst (upn j (inst (map (subst s) ps))) A) j0 D.
Proof.
  induction D as [|A D ih] in j0 |- *; cbn; [reflexivity|].
  intros h. apply andb_true_iff in h as [h1 h2]. f_equal.
  - rewrite inst_subst, (closed_upn (j0 + length ps)); [reflexivity|].
    rewrite Nat.add_comm. exact h1.
  - apply ih. rewrite Nat.add_succ_r. exact h2.
Qed.
```

### SchemaSubst.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): the schema's computed types and induction hypotheses commute
    with substitution, for a declaration closed in its telescopes. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From IF Require Import Syntax Laws Inst.

Lemma map_subst_lift n s l : map (subst (upn n s)) (map (lift n) l) = map (lift n) (map (subst s) l).
Proof. rewrite !map_map. apply map_ext. intros. apply subst_lift. Qed.

Section Schema.
  Variables (d : nat) (D : decl).
  Let np := length (d_pars D).

  Lemma motive_ty_subst s ps :
    length ps = np -> tele_closed np (d_idx D) = true ->
    subst s (motive_ty d D ps) = motive_ty d D (map (subst s) ps).
  Proof.
    intros hl hc. unfold motive_ty. change (subst s) with (subst (upn 0 s)) at 1.
    rewrite Pis_subst. unfold inst_tele. rewrite mapi_length. f_equal.
    - apply inst_tele_subst. rewrite hl, Nat.add_0_r. exact hc.
    - cbn. rewrite map_subst_lift, map_closed_upn by apply vars_closed. reflexivity.
  Qed.

  Lemma upn_shift n r w j s i : n + r = w + j -> upn (n + r) s (w + i) = lift w (upn j s i).
  Proof. intros e. rewrite e, upn_add, upn_ge. reflexivity. Qed.

  Lemma subst_lift_at n r w j s X :
    n + r = w + j -> subst (upn (n + r) s) (lift w X) = lift w (subst (upn j s) X).
  Proof.
    intros e. apply subst_ren_commute. intros i. exact (upn_shift n r w j s i e).
  Qed.

  Lemma subst_lift_under n r w j s X :
    n + r = w + j ->
    subst (upn (S (n + r)) s) (ren (up_ren (fun i => w + i)) X)
    = ren (up_ren (fun i => w + i)) (subst (upn (S j) s) X).
  Proof.
    intros e. apply subst_ren_commute. intros [|i]; cbn; [reflexivity|].
    rewrite (upn_shift n r w j s i e). unfold lift. rewrite !ren_ren. reflexivity.
  Qed.

  Lemma inst_closed s ps j t :
    length ps = np -> closedb (np + j) t = true ->
    subst (upn j s) (subst (upn j (inst ps)) t) = subst (upn j (inst (map (subst s) ps))) t.
  Proof.
    intros hl hc. rewrite inst_subst, (closed_upn (j + length ps)); [reflexivity|].
    rewrite hl, Nat.add_comm. exact hc.
  Qed.


  Lemma tele_closed_app b l1 l2 :
    tele_closed b (l1 ++ l2) = tele_closed b l1 && tele_closed (b + length l1) l2.
  Proof.
    induction l1 as [|A l1 ih] in b |- *; cbn.
    - rewrite Nat.add_0_r. reflexivity.
    - rewrite ih, Nat.add_succ_r, andb_assoc. reflexivity.
  Qed.

  Lemma rec_ty_closed n ra : rec_closed D n ra = true -> closedb (np + n) (rec_ty d D n ra) = true.
  Proof.
    pose proof (vars_closed np) as hv. rewrite forallb_forall in hv.
    destruct ra as [[A|] ix]; cbn [rec_closed rec_ty closedb]; fold np; intros h.
    - apply andb_true_iff in h as [h1 h2]. rewrite h1. cbn.
      rewrite h2, andb_true_r. rewrite forallb_forall. intros x hx.
      apply in_map_iff in hx as [y [<- hy]].
      replace (S (np + n)) with (S n + np) by lia. apply closedb_lift. auto.
    - rewrite h, andb_true_r. rewrite forallb_forall. intros x hx.
      apply in_map_iff in hx as [y [<- hy]].
      replace (np + n) with (n + np) by lia. apply closedb_lift. auto.
  Qed.

  Lemma recs_tele_closed n r0 rs :
    forallb (rec_closed D n) rs = true ->
    tele_closed (np + n + r0) (mapi (fun r ra => lift r (rec_ty d D n ra)) r0 rs) = true.
  Proof.
    induction rs as [|ra rs ih] in r0 |- *; cbn; [reflexivity|].
    intros h. apply andb_true_iff in h as [h1 h2].
    replace (S (np + n + r0)) with (np + n + S r0) by lia. rewrite ih by exact h2.
    rewrite andb_true_r. replace (np + n + r0) with (r0 + (np + n)) by lia.
    apply closedb_lift, rec_ty_closed, h1.
  Qed.

  Lemma arg_tele_closed c :
    tele_closed np (c_args c) = true -> forallb (rec_closed D (length (c_args c))) (c_recs c) = true ->
    tele_closed np (arg_tele d D c) = true.
  Proof.
    intros h1 h2. unfold arg_tele. rewrite tele_closed_app, h1. cbn.
    pose proof (recs_tele_closed _ 0 _ h2) as h. rewrite Nat.add_0_r in h. exact h.
  Qed.

  Lemma ih_ty_subst s ps P n m r ra :
    length ps = np -> r < m -> rec_closed D n ra = true ->
    subst (upn (n + (m + r)) s) (ih_ty ps P n m r ra)
    = ih_ty (map (subst s) ps) (subst s P) n m r ra.
  Proof.
    intros hl hr hc. assert (e : n + (m + r) = (m + r) + n) by lia.
    destruct ra as [[A|] ix]; cbn [ih_ty rec_closed] in *; fold np in hc.
    - apply andb_true_iff in hc as [hA hix]. cbn [subst]. f_equal.
      + rewrite (subst_lift_at n (m + r) (m + r) n s) by exact e. rewrite inst_closed; auto.
      + change (up (upn (n + (m + r)) s)) with (upn (S (n + (m + r))) s).
        rewrite apps_subst, map_app, map_map. f_equal.
        * apply (subst_lift (S (n + (m + r)))).
        * f_equal.
          -- apply map_ext_in. intros t ht.
             rewrite (subst_lift_under n (m + r) (m + r) n s) by exact e.
             rewrite forallb_forall in hix.
             rewrite (inst_closed s ps (S n)); auto. rewrite Nat.add_succ_r. auto.
          -- cbn [map subst].
             rewrite (upn_lt (S (n + (m + r))) s m), (upn_lt (S (n + (m + r))) s 0) by lia.
             reflexivity.
    - rewrite apps_subst, map_app, map_map. f_equal.
      + apply subst_lift.
      + f_equal.
        * apply map_ext_in. intros t ht.
          rewrite (subst_lift_at n (m + r) (m + r) n s) by exact e.
          rewrite forallb_forall in hc. rewrite inst_closed; auto.
        * cbn [map subst]. rewrite upn_lt by lia. reflexivity.
  Qed.

  Lemma ih_tele_subst s ps P n m r0 rs :
    length ps = np -> r0 + length rs <= m -> forallb (rec_closed D n) rs = true ->
    tele_subst (n + (m + r0)) s (mapi (ih_ty ps P n m) r0 rs)
    = mapi (ih_ty (map (subst s) ps) (subst s P) n m) r0 rs.
  Proof.
    intros hl. induction rs as [|ra rs ih] in r0 |- *; cbn; [reflexivity|].
    intros hm h. apply andb_true_iff in h as [h1 h2]. f_equal.
    - apply ih_ty_subst; auto. lia.
    - replace (S (n + (m + r0))) with (n + (m + S r0)) by lia. apply ih; auto. lia.
  Qed.

  Lemma branch_ty_subst s ps P k c :
    length ps = np -> tele_closed np (c_args c) = true ->
    forallb (rec_closed D (length (c_args c))) (c_recs c) = true ->
    forallb (closedb (np + length (c_args c))) (c_ret c) = true ->
    subst s (branch_ty d D ps P k c)
    = branch_ty d D (map (subst s) ps) (subst s P) k c.
  Proof.
    intros hl ha hrc hr. unfold branch_ty.
    set (n := length (c_args c)). set (m := length (c_recs c)).
    assert (hlt : length (inst_tele ps (arg_tele d D c)) = n + m).
    { unfold inst_tele, arg_tele. rewrite mapi_length, length_app, mapi_length. reflexivity. }
    change (subst s) with (subst (upn 0 s)) at 1.
    rewrite Pis_subst, hlt. f_equal.
    - apply inst_tele_subst. rewrite hl, Nat.add_0_r. apply arg_tele_closed; auto.
    - cbn [Nat.add]. rewrite Pis_subst.
      assert (hli : length (ih_tele ps P c) = m) by (unfold ih_tele; apply mapi_length).
      rewrite hli. f_equal.
      + unfold ih_tele. fold n m.
        pose proof (ih_tele_subst s ps P n m 0 (c_recs c) hl ltac:(lia) hrc) as e.
        rewrite Nat.add_0_r in e. exact e.
      + replace (n + m + m) with (n + (m + m)) by lia.
        rewrite apps_subst, map_app, map_map. f_equal.
        * apply subst_lift.
        * f_equal.
          -- apply map_ext_in. intros t ht.
             rewrite (subst_lift_at n (m + m) (m + m) n s) by lia.
             rewrite forallb_forall in hr. rewrite inst_closed; auto.
          -- cbn [map subst]. f_equal. f_equal.
             ++ apply map_subst_lift.
             ++ rewrite map_map. apply map_ext_in. intros t ht.
                rewrite (subst_lift_at n (m + m) m (n + m) s) by lia.
                f_equal. apply closed_upn.
                pose proof (vars_closed (n + m)) as hv. rewrite forallb_forall in hv. auto.
  Qed.

  Lemma decl_closed_ctor c :
    decl_closed D = true -> In c (d_ctors D) ->
    tele_closed np (c_args c) = true
    /\ forallb (rec_closed D (length (c_args c))) (c_recs c) = true
    /\ forallb (closedb (np + length (c_args c))) (c_ret c) = true.
  Proof.
    intros hc hin. unfold decl_closed in hc. fold np in hc.
    apply andb_true_iff in hc as [_ hc]. rewrite forallb_forall in hc.
    specialize (hc c hin). cbn in hc. repeat rewrite andb_true_iff in hc. tauto.
  Qed.

  Lemma branch_tys_subst s ps P :
    length ps = np -> decl_closed D = true ->
    tele_subst 0 s (branch_tys d D ps P) = branch_tys d D (map (subst s) ps) (subst s P).
  Proof.
    intros hl hc. pose proof (decl_closed_ctor) as hcc.
    unfold branch_tys. generalize 0 as k0.
    assert (hin : forall c, In c (d_ctors D) -> In c (d_ctors D)) by auto.
    revert hin. generalize (d_ctors D) at 1 3 4 as cs.
    intros cs hin. induction cs as [|c cs ih]; intros k0; cbn; [reflexivity|]. f_equal.
    - rewrite subst_lift. f_equal.
      destruct (hcc c hc (hin c (or_introl eq_refl))) as (h1 & h2 & h3).
      apply branch_ty_subst; auto.
    - apply ih. intros c' h'. apply hin. right. exact h'.
  Qed.

  Lemma con_ret_subst s c ps xs :
    length ps = np -> length (c_args c) <= length xs ->
    forallb (closedb (np + length (c_args c))) (c_ret c) = true ->
    map (subst s) (con_ret c ps xs) = con_ret c (map (subst s) ps) (map (subst s) xs).
  Proof.
    intros hl hx h. unfold con_ret. rewrite map_map. apply map_ext_in. intros t ht.
    rewrite inst_subst0, map_app, firstn_map.
    rewrite (closed_upn (length (ps ++ firstn (length (c_args c)) xs)) s t); [reflexivity|].
    rewrite length_app, length_firstn, hl. replace (Nat.min _ _) with (length (c_args c)) by lia.
    rewrite forallb_forall in h. auto.
  Qed.

  Lemma ih_val_subst s ps P bs n xs r ra :
    length ps = np -> n + r < length xs -> rec_closed D n ra = true ->
    subst s (ih_val d ps P bs n xs r ra)
    = ih_val d (map (subst s) ps) (subst s P) (map (subst s) bs) n (map (subst s) xs) r ra.
  Proof.
    intros hl hj hc. unfold ih_val.
    assert (hpre : length (ps ++ firstn n xs) = np + n)
      by (rewrite length_app, length_firstn; lia).
    assert (hx : subst s (nth (n + r) xs U) = nth (n + r) (map (subst s) xs) U)
      by (change U with (subst s U) at 2; rewrite map_nth; reflexivity).
    assert (hp : map (subst s) (ps ++ firstn n xs) = map (subst s) ps ++ firstn n (map (subst s) xs))
      by (rewrite map_app, firstn_map; reflexivity).
    destruct ra as [[A|] ix]; cbn [rec_closed] in hc; fold np in hc.
    - apply andb_true_iff in hc as [_ hix]. cbn [subst]. f_equal. f_equal.
      + rewrite !map_map. apply map_ext. intros. apply (subst_lift 1).
      + apply (subst_lift 1).
      + rewrite !map_map. apply map_ext. intros. apply (subst_lift 1).
      + rewrite map_map. apply map_ext_in. intros t ht.
        rewrite (inst_subst s _ 1), hp, (closed_upn (1 + length (ps ++ firstn n xs)) s t);
          [reflexivity|].
        rewrite hpre. rewrite forallb_forall in hix. replace (1 + (np + n)) with (S (np + n)) by lia.
        auto.
      + cbn [subst]. f_equal. rewrite <- hx. apply (subst_lift 1).
    - cbn [subst]. f_equal.
      + rewrite map_map. apply map_ext_in. intros t ht.
        rewrite inst_subst0, hp, (closed_upn (length (ps ++ firstn n xs)) s t); [reflexivity|].
        rewrite hpre. rewrite forallb_forall in hc. auto.
      + exact hx.
  Qed.

  Lemma ih_vals_subst s ps P bs c xs :
    length ps = np -> length xs = length (c_args c) + length (c_recs c) ->
    forallb (rec_closed D (length (c_args c))) (c_recs c) = true ->
    map (subst s) (ih_vals d ps P bs c xs)
    = ih_vals d (map (subst s) ps) (subst s P) (map (subst s) bs) c (map (subst s) xs).
  Proof.
    intros hl hx ha. unfold ih_vals.
    assert (hm : forall r0 rs, r0 + length rs <= length (c_recs c) ->
      forallb (rec_closed D (length (c_args c))) rs = true ->
      map (subst s) (mapi (ih_val d ps P bs (length (c_args c)) xs) r0 rs)
      = mapi (ih_val d (map (subst s) ps) (subst s P) (map (subst s) bs) (length (c_args c))
                (map (subst s) xs)) r0 rs).
    { intros r0 rs. induction rs as [|ra rs ih] in r0 |- *; cbn; [reflexivity|].
      intros h1 h2. apply andb_true_iff in h2 as [h2 h3]. f_equal.
      - apply ih_val_subst; auto. lia.
      - apply ih; auto. lia. }
    apply hm; [lia | exact ha].
  Qed.
End Schema.
```

### Subst.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): stability of the judgments under substitution, once for any
    class of substitutions closed under going under a binder, then for
    renamings (weakening) and typed substitutions. *)
From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
From IF Require Import Syntax Typing Laws Inst SchemaSubst.

Scheme wf_ctx_mut := Induction for wf_ctx Sort Prop
  with wf_ty_mut := Induction for wf_ty Sort Prop
  with ty_mut := Induction for ty Sort Prop
  with eq_ty_mut := Induction for eq_ty Sort Prop
  with eq_mut := Induction for eq Sort Prop
  with tys_mut := Induction for tys Sort Prop
  with eqs_mut := Induction for eqs Sort Prop.
Combined Scheme judg_mut from wf_ctx_mut, wf_ty_mut, ty_mut, eq_ty_mut, eq_mut, tys_mut, eqs_mut.

Section Lengths.
  Variable Σ : list decl.
  Lemma tys_length Γ pre ts D : tys Σ Γ pre ts D -> length ts = length D.
  Proof. induction 1; cbn; auto. Qed.
  Lemma eqs_length Γ pre ts ts' D : eqs Σ Γ pre ts ts' D -> length ts = length D.
  Proof. induction 1; cbn; auto. Qed.
End Lengths.

Lemma subst1_subst s u t : subst s (subst1 u t) = subst1 (subst s u) (subst (up s) t).
Proof. unfold subst1. apply (inst_subst0 s [u] t). Qed.

Lemma tele_subst_app s (pre : list tm) t D :
  tele_subst (length (pre ++ [t])) s D = tele_subst (S (length pre)) s D.
Proof. rewrite length_app, Nat.add_1_r. reflexivity. Qed.

Section Stability.
  Variable Σ : list decl.
  Hypothesis closed_sig : forall d D, nth_error Σ d = Some D -> decl_closed D = true.

  (** A class of substitutions: [OK Δ s Γ] when [s] sends [Γ] to [Δ]. *)
  Variable OK : list tm -> (nat -> tm) -> list tm -> Prop.
  Hypotheses
    (ok_wf : forall Δ s Γ, OK Δ s Γ -> wf_ctx Σ Δ)
    (ok_var : forall Δ s Γ n A, OK Δ s Γ -> nth_error Γ n = Some A ->
                ty Σ Δ (s n) (subst s (lift (S n) A)))
    (ok_up : forall Δ s Γ A, OK Δ s Γ -> wf_ty Σ Δ (subst s A) ->
               OK (subst s A :: Δ) (up s) (A :: Γ)).

  Lemma closed_parts d D :
    nth_error Σ d = Some D ->
    tele_closed 0 (d_pars D) = true /\ tele_closed (length (d_pars D)) (d_idx D) = true.
  Proof.
    intros h. pose proof (closed_sig d D h) as hc. unfold decl_closed in hc.
    repeat rewrite andb_true_iff in hc. tauto.
  Qed.

  Lemma closed_ctor d k D c :
    ctor_of Σ d k D c ->
    tele_closed (length (d_pars D)) (c_args c) = true
    /\ forallb (rec_closed D (length (c_args c))) (c_recs c) = true
    /\ forallb (closedb (length (d_pars D) + length (c_args c))) (c_ret c) = true.
  Proof.
    intros [h1 h2]. apply decl_closed_ctor; [apply (closed_sig d D h1) | eapply nth_error_In; eauto].
  Qed.

  Theorem subst_judgments :
    (forall Γ, wf_ctx Σ Γ -> True) /\
    (forall Γ A, wf_ty Σ Γ A -> forall Δ s, OK Δ s Γ -> wf_ty Σ Δ (subst s A)) /\
    (forall Γ t A, ty Σ Γ t A -> forall Δ s, OK Δ s Γ -> ty Σ Δ (subst s t) (subst s A)) /\
    (forall Γ A B, eq_ty Σ Γ A B -> forall Δ s, OK Δ s Γ ->
       eq_ty Σ Δ (subst s A) (subst s B)) /\
    (forall Γ t u A, eq Σ Γ t u A -> forall Δ s, OK Δ s Γ ->
       eq Σ Δ (subst s t) (subst s u) (subst s A)) /\
    (forall Γ pre ts D, tys Σ Γ pre ts D -> forall Δ s, OK Δ s Γ ->
       tys Σ Δ (map (subst s) pre) (map (subst s) ts) (tele_subst (length pre) s D)) /\
    (forall Γ pre ts ts' D, eqs Σ Γ pre ts ts' D -> forall Δ s, OK Δ s Γ ->
       eqs Σ Δ (map (subst s) pre) (map (subst s) ts) (map (subst s) ts')
         (tele_subst (length pre) s D)).
  Ltac under h := eapply h; apply ok_up; eauto.

  Ltac fix_tele :=
    repeat match goal with
    | h : tys _ _ [] ?ps (d_pars ?D) |- _ =>
        let e := fresh "e" in
        assert (e := tys_length _ _ _ _ _ h); clear h
    end.

  Proof.
    apply judg_mut; intros; cbn [subst map] in *.
    (* wf_ctx *)
    - exact I.
    - exact I.
    (* wf_ty *)
    - apply wf_U. eauto.
    - apply wf_Pi; [eauto | under H0].
    - apply wf_small. apply (H _ _ H0).
    (* ty *)
    - eapply ok_var; eauto.
    - apply ty_Pi; [eauto|]. under H0. apply wf_small. apply (H _ _ H1).
    - apply ty_lam; [eauto | under H0].
    - rewrite subst1_subst. eapply ty_app; [apply (H _ _ H1) | eauto].
    - destruct (closed_parts _ _ e) as [hp hi].
      pose proof (tys_length _ _ _ _ _ t) as hl.
      eapply ty_Ind; [exact e | |].
      + specialize (H _ _ H1). rewrite tele_closed_subst in H by exact hp. exact H.
      + specialize (H0 _ _ H1). rewrite tele_closed_subst in H0 by (rewrite hl; exact hi).
        exact H0.
    - destruct (closed_ctor _ _ _ _ c0) as (ha & hrc & hr).
      destruct c0 as [hd hk]. destruct (closed_parts _ _ hd) as [hp hi].
      pose proof (tys_length _ _ _ _ _ t) as hl. pose proof (tys_length _ _ _ _ _ t0) as hx.
      unfold arg_tele in hx. rewrite length_app, mapi_length in hx.
      rewrite (con_ret_subst D) by (rewrite ?hl; auto; lia).
      eapply ty_Con; [split; eassumption | |].
      + specialize (H _ _ H1). rewrite tele_closed_subst in H by exact hp. exact H.
      + specialize (H0 _ _ H1). rewrite tele_closed_subst in H0; [exact H0|].
        rewrite hl. apply arg_tele_closed; auto.
    - destruct (closed_parts _ _ e) as [hp hi].
      pose proof (tys_length _ _ _ _ _ t0) as hl.
      rewrite apps_subst, map_app. cbn [map].
      eapply ty_Elim; [exact e | | | | apply (H2 _ _ H3)].
      + specialize (H _ _ H3). rewrite tele_closed_subst in H by exact hp. exact H.
      + rewrite <- motive_ty_subst by (rewrite ?hl; auto). apply (H0 _ _ H3).
      + rewrite <- branch_tys_subst by eauto. apply (H1 _ _ H3).
    - eapply ty_conv; eauto.
    (* eq_ty *)
    - apply eq_ty_U. eauto.
    - apply eq_ty_Pi; [eauto | eauto | under H1].
    - apply eq_ty_small. apply (H _ _ H0).
    - apply eq_ty_sym. eauto.
    - eapply eq_ty_trans; eauto.
    (* eq *)
    - apply eq_refl. eauto.
    - apply eq_sym. eauto.
    - eapply eq_trans; eauto.
    - eapply eq_conv; eauto.
    - apply eq_Pi; [apply (H _ _ H2) | apply (H0 _ _ H2) |]. under H1. apply wf_small. apply (H _ _ H2).
    - apply eq_lam; [eauto | under H0].
    - rewrite subst1_subst. eapply eq_app; [apply (H _ _ H1) | eauto].
    - rewrite !subst1_subst. eapply eq_beta; [eauto | under H0 | eauto].
    - rewrite (subst_lift 1). change (up s 0) with (var 0). apply eq_eta. apply (H _ _ H0).
    - destruct (closed_parts _ _ e) as [hp hi].
      pose proof (eqs_length _ _ _ _ _ _ e0) as hl.
      eapply eq_Ind; [exact e | |].
      + specialize (H _ _ H1). rewrite tele_closed_subst in H by exact hp. exact H.
      + specialize (H0 _ _ H1). rewrite tele_closed_subst in H0 by (rewrite hl; exact hi).
        exact H0.
    - destruct (closed_ctor _ _ _ _ c0) as (ha & hrc & hr).
      destruct c0 as [hd hk]. destruct (closed_parts _ _ hd) as [hp hi].
      pose proof (eqs_length _ _ _ _ _ _ e) as hl. pose proof (eqs_length _ _ _ _ _ _ e0) as hx.
      unfold arg_tele in hx. rewrite length_app, mapi_length in hx.
      rewrite (con_ret_subst D) by (rewrite ?hl; auto; lia).
      eapply eq_Con; [split; eassumption | |].
      + specialize (H _ _ H1). rewrite tele_closed_subst in H by exact hp. exact H.
      + specialize (H0 _ _ H1). rewrite tele_closed_subst in H0; [exact H0|].
        rewrite hl. apply arg_tele_closed; auto.
    - destruct (closed_parts _ _ e) as [hp hi].
      pose proof (eqs_length _ _ _ _ _ _ e0) as hl.
      rewrite apps_subst, map_app. cbn [map].
      eapply eq_Elim; [exact e | | | | | apply (H3 _ _ H4)].
      + specialize (H _ _ H4). rewrite tele_closed_subst in H by exact hp. exact H.
      + rewrite <- motive_ty_subst by (rewrite ?hl; auto). apply (H0 _ _ H4).
      + rewrite <- branch_tys_subst by eauto. apply (H1 _ _ H4).
      + specialize (H2 _ _ H4). rewrite tele_closed_subst in H2 by (rewrite hl; exact hi).
        exact H2.
    - subst is.
      destruct (closed_ctor _ _ _ _ c0) as (ha & hrc & hr).
      destruct c0 as [hd hk]. destruct (closed_parts _ _ hd) as [hp hi].
      pose proof (tys_length _ _ _ _ _ t) as hl. pose proof (tys_length _ _ _ _ _ t2) as hx.
      unfold arg_tele in hx. rewrite length_app, mapi_length in hx.
      rewrite !apps_subst, !map_app, (ih_vals_subst d D) by eauto. cbn [map subst].
      rewrite !(con_ret_subst D) by (rewrite ?hl; auto; lia).
      refine (eq_iota _ _ d k D c (map (subst s) ps) (subst s P) (map (subst s) bs)
                (subst s b) (map (subst s) xs) _ _ _ _ _ _).
      + split; eassumption.
      + specialize (H _ _ H3). rewrite tele_closed_subst in H by exact hp. exact H.
      + rewrite <- motive_ty_subst by (rewrite ?hl; auto). apply (H0 _ _ H3).
      + rewrite <- branch_tys_subst by eauto. apply (H1 _ _ H3).
      + rewrite nth_error_map, e. reflexivity.
      + specialize (H2 _ _ H3). rewrite tele_closed_subst in H2; [exact H2|].
        rewrite hl. apply arg_tele_closed; auto.
    (* tys *)
    - apply tys_nil. eauto.
    - apply tys_cons.
      + specialize (H _ _ H1). rewrite inst_subst0 in H. exact H.
      + specialize (H0 _ _ H1). rewrite map_app, tele_subst_app in H0. exact H0.
    (* eqs *)
    - apply eqs_nil. eauto.
    - apply eqs_cons.
      + specialize (H _ _ H1). rewrite inst_subst0 in H. exact H.
      + specialize (H0 _ _ H1). rewrite map_app, tele_subst_app in H0. exact H0.
  Qed.
End Stability.

(** ** Weakening *)

Lemma lift_SS m X : lift (S (S m)) X = lift 1 (lift (S m) X).
Proof. unfold lift. rewrite ren_ren. reflexivity. Qed.

Section Weakening.
  Variable Σ : list decl.
  Hypothesis closed_sig : forall d D, nth_error Σ d = Some D -> decl_closed D = true.

  Definition ren_ok (Δ : list tm) (s : nat -> tm) (Γ : list tm) : Prop :=
    exists r, (forall n, s n = var (r n)) /\ wf_ctx Σ Δ /\
      forall n A, nth_error Γ n = Some A ->
        exists A', nth_error Δ (r n) = Some A' /\ lift (S (r n)) A' = ren r (lift (S n) A).

  Lemma subst_var_ren s r t : (forall n, s n = var (r n)) -> subst s t = ren r t.
  Proof. intros h. rewrite ren_as_subst. apply subst_ext. auto. Qed.

  Lemma ren_ok_wf Δ s Γ : ren_ok Δ s Γ -> wf_ctx Σ Δ.
  Proof. intros (r & _ & h & _). exact h. Qed.

  Lemma ren_ok_var Δ s Γ n A : ren_ok Δ s Γ -> nth_error Γ n = Some A ->
    ty Σ Δ (s n) (subst s (lift (S n) A)).
  Proof.
    intros (r & hs & hw & h) hn. destruct (h n A hn) as (A' & h1 & h2).
    rewrite hs. rewrite (subst_var_ren s r) by exact hs. rewrite <- h2. apply ty_var; auto.
  Qed.

  Lemma ren_ok_up Δ s Γ A : ren_ok Δ s Γ -> wf_ty Σ Δ (subst s A) ->
    ren_ok (subst s A :: Δ) (up s) (A :: Γ).
  Proof.
    intros (r & hs & hw & h) hA. exists (up_ren r). split; [|split].
    - intros [|n]; cbn; [reflexivity|]. rewrite hs. reflexivity.
    - constructor. exact hA.
    - intros [|n] B hn; cbn in hn.
      + inversion hn; subst. exists (subst s B). split; [reflexivity|].
        rewrite (subst_var_ren s r) by exact hs. unfold lift. rewrite !ren_ren. reflexivity.
      + destruct (h n B hn) as (A' & h1 & h2). exists A'. split; [exact h1|].
        cbn [up_ren]. rewrite (lift_SS (r n)), (lift_SS n), h2.
        unfold lift. rewrite !ren_ren. reflexivity.
  Qed.

  Definition ren_judgments :=
    subst_judgments Σ closed_sig ren_ok ren_ok_wf ren_ok_var ren_ok_up.

  Lemma ren_ok_shift Γ B : wf_ty Σ Γ B -> ren_ok (B :: Γ) (fun n => var (S n)) Γ.
  Proof.
    intros hB. exists S. split; [reflexivity|]. split; [constructor; exact hB|].
    intros n A hn. exists A. split; [exact hn|]. unfold lift. rewrite ren_ren. reflexivity.
  Qed.

  Lemma lift1_subst t : lift 1 t = subst (fun n => var (S n)) t.
  Proof. unfold lift. apply ren_as_subst. Qed.

  Lemma ty_weak Γ B t A : wf_ty Σ Γ B -> ty Σ Γ t A -> ty Σ (B :: Γ) (lift 1 t) (lift 1 A).
  Proof.
    intros hB h. rewrite !lift1_subst.
    eapply (proj1 (proj2 (proj2 ren_judgments))); eauto using ren_ok_shift.
  Qed.

  Lemma wf_ty_weak Γ B A : wf_ty Σ Γ B -> wf_ty Σ Γ A -> wf_ty Σ (B :: Γ) (lift 1 A).
  Proof.
    intros hB h. rewrite lift1_subst.
    eapply (proj1 (proj2 ren_judgments)); eauto using ren_ok_shift.
  Qed.
End Weakening.

(** ** Substitution *)

Section Substitution.
  Variable Σ : list decl.
  Hypothesis closed_sig : forall d D, nth_error Σ d = Some D -> decl_closed D = true.

  (** [s] sends [Γ] to [Δ] when it types each variable at its type. *)
  Definition subst_ok (Δ : list tm) (s : nat -> tm) (Γ : list tm) : Prop :=
    wf_ctx Σ Δ /\ forall n A, nth_error Γ n = Some A -> ty Σ Δ (s n) (subst s (lift (S n) A)).

  Lemma subst_ok_up Δ s Γ A : subst_ok Δ s Γ -> wf_ty Σ Δ (subst s A) ->
    subst_ok (subst s A :: Δ) (up s) (A :: Γ).
  Proof.
    intros [hw h] hA. split; [constructor; exact hA|].
    intros [|n] B hn; cbn in hn.
    - inversion hn; subst. cbn. rewrite (subst_lift 1). apply ty_var; [constructor; exact hA | reflexivity].
    - cbn. rewrite lift_SS, (subst_lift 1). apply ty_weak; auto.
  Qed.

  Definition subst_judgments' :=
    subst_judgments Σ closed_sig subst_ok (fun _ _ _ h => proj1 h)
      (fun _ _ _ _ _ h hn => proj2 h _ _ hn) subst_ok_up.

  (** Instantiating the outermost variable. *)
  Lemma subst_ok_one Γ u A : wf_ctx Σ Γ -> ty Σ Γ u A -> subst_ok Γ (inst [u]) (A :: Γ).
  Proof.
    intros hw hu. split; [exact hw|]. intros [|n] B hn; cbn in hn.
    - inversion hn; subst. rewrite (subst_inst_lift [u]). exact hu.
    - replace (inst [u] (S n)) with (var n) by (unfold inst; cbn; rewrite Nat.sub_0_r; reflexivity). rewrite lift_SS, (subst_inst_lift [u]). apply ty_var; auto.
  Qed.

  Lemma ty_subst1 Γ u A t B :
    wf_ctx Σ Γ -> ty Σ Γ u A -> ty Σ (A :: Γ) t B -> ty Σ Γ (subst1 u t) (subst1 u B).
  Proof.
    intros hw hu ht. eapply (proj1 (proj2 (proj2 subst_judgments'))); eauto using subst_ok_one.
  Qed.
End Substitution.

(** ** Weakening of the signature *)

Section SigWeakening.
  Variables Σ' Σ : list decl.
  Hypothesis prefix : forall e D, nth_error Σ' e = Some D -> nth_error Σ e = Some D.

  Lemma ctor_of_prefix d k D c : ctor_of Σ' d k D c -> ctor_of Σ d k D c.
  Proof. intros [h1 h2]. split; auto. Qed.

  Theorem sig_weaken :
    (forall Γ, wf_ctx Σ' Γ -> wf_ctx Σ Γ) /\
    (forall Γ A, wf_ty Σ' Γ A -> wf_ty Σ Γ A) /\
    (forall Γ t A, ty Σ' Γ t A -> ty Σ Γ t A) /\
    (forall Γ A B, eq_ty Σ' Γ A B -> eq_ty Σ Γ A B) /\
    (forall Γ t u A, eq Σ' Γ t u A -> eq Σ Γ t u A) /\
    (forall Γ pre ts D, tys Σ' Γ pre ts D -> tys Σ Γ pre ts D) /\
    (forall Γ pre ts ts' D, eqs Σ' Γ pre ts ts' D -> eqs Σ Γ pre ts ts' D).
  Proof.
    apply judg_mut; intros;
      [ eapply wf_nil | eapply wf_cons | eapply wf_U | eapply wf_Pi | eapply wf_small
      | eapply ty_var | eapply ty_Pi | eapply ty_lam | eapply ty_app | eapply ty_Ind
      | eapply ty_Con | eapply ty_Elim | eapply ty_conv
      | eapply eq_ty_U | eapply eq_ty_Pi | eapply eq_ty_small | eapply eq_ty_sym | eapply eq_ty_trans
      | eapply eq_refl | eapply eq_sym | eapply eq_trans | eapply eq_conv | eapply eq_Pi
      | eapply eq_lam | eapply eq_app | eapply eq_beta | eapply eq_eta | eapply eq_Ind
      | eapply eq_Con | eapply eq_Elim | eapply eq_iota
      | eapply tys_nil | eapply tys_cons | eapply eqs_nil | eapply eqs_cons ];
      eauto using ctor_of_prefix.
  Qed.

  Lemma small_weaken Γ D : small Σ' Γ D -> small Σ Γ D.
  Proof.
    induction 1; constructor; auto; apply sig_weaken; auto.
  Qed.
End SigWeakening.

Lemma firstn_prefix (Σ : list decl) d e D : nth_error (firstn d Σ) e = Some D -> nth_error Σ e = Some D.
Proof.
  revert Σ e. induction d as [|d ih]; intros [|D' Σ] [|e] h; cbn in *; try discriminate; auto.
Qed.
```

### Model.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): a model of closed terms, as of batch 4. A type's case is chosen
    by closed weak-head reduction, which is deterministic, so that the
    model's irrelevance needs no injectivity of judgmental equality. A
    reducible type comes with the relation it relates its terms by, a
    partial equivalence relation on untyped terms, as in PER models of
    type theory. A family's case relates two terms when both reduce to
    the same constructor with related arguments: the non-recursive ones
    by relations the case carries, one for each argument type at each
    related prefix, and the recursive ones by the family's relation
    again, an inductive predicate; the family's indices are related by
    relations it carries for the index telescope, and the constructor's
    return indices must be related to them. *)
From Stdlib Require Import List.
Import ListNotations.
From IF Require Import Syntax Typing.

Definition Rel := tm -> tm -> Prop.
Definition RelEquiv (R R' : Rel) : Prop := forall a b, R a b <-> R' a b.
Definition PER (R : Rel) : Prop :=
  (forall a b, R a b -> R b a) /\ (forall a b c, R a b -> R b c -> R a c).

(** [PreRel F j pre pre']: the prefixes [pre] and [pre'] of length [j]
    of a telescope are related, each entry by the relation [F j pre] of
    its type at the left prefix before it. *)
Inductive PreRel (F : nat -> list tm -> Rel) : nat -> list tm -> list tm -> Prop :=
| pre_nil : PreRel F 0 [] []
| pre_snoc j pre pre' x x' :
    PreRel F j pre pre' -> F j pre x x' -> PreRel F (S j) (pre ++ [x]) (pre' ++ [x']).

Section Model.
  Variable Σ : list decl.

  (** ** Closed weak-head reduction *)

  Inductive red : tm -> tm -> Prop :=
  | red_beta t u : red (app (lam t) u) (subst1 u t)
  | red_app t t' u : red t t' -> red (app t u) (app t' u)
  | red_iota d k D c ps qs P bs b is xs :
      nth_error Σ d = Some D -> nth_error (d_ctors D) k = Some c -> nth_error bs k = Some b ->
      red (Elim d ps P bs is (Con d k qs xs)) (apps b (xs ++ ih_vals d ps P bs c xs))
  | red_elim d ps P bs is t t' : red t t' -> red (Elim d ps P bs is t) (Elim d ps P bs is t').

  Inductive reds : tm -> tm -> Prop :=
  | reds_refl t : reds t t
  | reds_step t t' t'' : red t t' -> reds t' t'' -> reds t t''.

  (** ** A family's relation *)

  Section Family.
    Variables (d : nat) (D : decl) (ps : list tm).
    (** [RI j pre]: the relation of the [j]-th index type at the
        prefix [pre]; [RA k j pre]: that of the [j]-th non-recursive
        argument's type of constructor [k]; [RD k r xs]: that of the
        domain of its [r]-th recursive argument, at its non-recursive
        arguments [xs]. *)
    Variable RI : nat -> list tm -> Rel.
    Variables (RA RD : nat -> nat -> list tm -> Rel).

    Inductive IndRel : list tm -> tm -> tm -> Prop :=
    | ir_con is t t' k c qs qs' xs xs' ys ys' :
        nth_error (d_ctors D) k = Some c ->
        reds t (Con d k qs (xs ++ ys)) -> reds t' (Con d k qs' (xs' ++ ys')) ->
        PreRel (RA k) (length (c_args c)) xs xs' ->
        RecRel k xs xs' 0 (c_recs c) ys ys' ->
        PreRel RI (length (d_idx D)) is (map (subst (inst (ps ++ xs))) (c_ret c)) ->
        IndRel is t t'
    with RecRel : nat -> list tm -> list tm -> nat -> list recarg -> list tm -> list tm -> Prop :=
    | rr_nil k xs xs' r : RecRel k xs xs' r [] [] []
    | rr_fin k xs xs' r ix rs y y' ys ys' :
        IndRel (map (subst (inst (ps ++ xs))) ix) y y' ->
        RecRel k xs xs' (S r) rs ys ys' ->
        RecRel k xs xs' r ((None, ix) :: rs) (y :: ys) (y' :: ys')
    | rr_inf k xs xs' r A ix rs y y' ys ys' :
        (forall a a', RD k r xs a a' ->
           IndRel (map (subst (inst (ps ++ xs ++ [a]))) ix) (app y a) (app y' a')) ->
        RecRel k xs xs' (S r) rs ys ys' ->
        RecRel k xs xs' r ((Some A, ix) :: rs) (y :: ys) (y' :: ys').
  End Family.

  Scheme IndRel_mut := Induction for IndRel Sort Prop
  with RecRel_mut := Induction for RecRel Sort Prop.

  (** ** The relation *)

  (** [LR rec A R]: the closed type [A] is reducible, its terms related
      by [R]; [rec], when given, is the relation of the small types,
      which the universe's case decodes. *)
  Inductive LR (rec : option (tm -> Rel -> Prop)) : tm -> Rel -> Prop :=
  | LRU A R L0 :
      rec = Some L0 -> reds A U ->
      RelEquiv R (fun a b => exists R0, L0 a R0 /\ L0 b R0) ->
      LR rec A R
  | LRPi A R A0 B0 RA RB :
      reds A (Pi A0 B0) -> LR rec A0 RA ->
      (forall a b, RA a b -> LR rec (subst1 a B0) (RB a)) ->
      (forall a b, RA a b -> RelEquiv (RB a) (RB b)) ->
      RelEquiv R (fun f g => forall a b, RA a b -> RB a (app f a) (app g b)) ->
      LR rec A R
  | LRInd A R d D ps is RI RA RD :
      reds A (Ind d ps is) -> nth_error Σ d = Some D ->
      (** The index telescope, and the family's indices in it. *)
      (forall j pre pre', j < length (d_idx D) -> PreRel RI j pre pre' ->
         LR rec (subst (inst (ps ++ pre)) (nth j (d_idx D) U)) (RI j pre)) ->
      (forall j pre pre', j < length (d_idx D) -> PreRel RI j pre pre' ->
         RelEquiv (RI j pre) (RI j pre')) ->
      PreRel RI (length (d_idx D)) is is ->
      (** The non-recursive arguments' types at related prefixes. *)
      (forall k c j pre pre', nth_error (d_ctors D) k = Some c -> j < length (c_args c) ->
         PreRel (RA k) j pre pre' ->
         LR rec (subst (inst (ps ++ pre)) (nth j (c_args c) U)) (RA k j pre)) ->
      (forall k c j pre pre', nth_error (d_ctors D) k = Some c -> j < length (c_args c) ->
         PreRel (RA k) j pre pre' -> RelEquiv (RA k j pre) (RA k j pre')) ->
      (** The return indices, the recursive arguments' indices and
          their domains, at related non-recursive arguments. *)
      (forall k c xs xs', nth_error (d_ctors D) k = Some c ->
         PreRel (RA k) (length (c_args c)) xs xs' ->
         PreRel RI (length (d_idx D))
           (map (subst (inst (ps ++ xs))) (c_ret c)) (map (subst (inst (ps ++ xs'))) (c_ret c))) ->
      (forall k c xs xs' r ix, nth_error (d_ctors D) k = Some c ->
         PreRel (RA k) (length (c_args c)) xs xs' -> nth_error (c_recs c) r = Some (None, ix) ->
         PreRel RI (length (d_idx D))
           (map (subst (inst (ps ++ xs))) ix) (map (subst (inst (ps ++ xs'))) ix)) ->
      (forall k c xs xs' r A0 ix, nth_error (d_ctors D) k = Some c ->
         PreRel (RA k) (length (c_args c)) xs xs' -> nth_error (c_recs c) r = Some (Some A0, ix) ->
         LR rec (subst (inst (ps ++ xs)) A0) (RD k r xs)) ->
      (forall k c xs xs' r A0 ix, nth_error (d_ctors D) k = Some c ->
         PreRel (RA k) (length (c_args c)) xs xs' -> nth_error (c_recs c) r = Some (Some A0, ix) ->
         RelEquiv (RD k r xs) (RD k r xs')) ->
      (forall k c xs xs' r A0 ix a a', nth_error (d_ctors D) k = Some c ->
         PreRel (RA k) (length (c_args c)) xs xs' -> nth_error (c_recs c) r = Some (Some A0, ix) ->
         RD k r xs a a' ->
         PreRel RI (length (d_idx D))
           (map (subst (inst (ps ++ xs ++ [a]))) ix) (map (subst (inst (ps ++ xs' ++ [a']))) ix)) ->
      RelEquiv R (IndRel d D ps RI RA RD is) ->
      LR rec A R.

  (** The small types, and all types. *)
  Definition LR0 : tm -> Rel -> Prop := LR None.
  Definition LR1 : tm -> Rel -> Prop := LR (Some LR0).
End Model.
```

### ModelProps.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): properties of the model of closed terms. Reduction is
    deterministic; every relation of a reducible type is a partial
    equivalence relation, and a type's relation is unique up to
    equivalence (irrelevance); the relations are closed under weak-head
    expansion; and the small types are types. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.
From IF Require Import Syntax Typing Model.

(** ** Reduction *)

Section Red.
  Variable Σ : list decl.
  Notation red := (red Σ).
  Notation reds := (reds Σ).

  Definition whnf (t : tm) : Prop := forall t', ~ red t t'.

  Lemma red_det t t1 t2 : red t t1 -> red t t2 -> t1 = t2.
  Proof.
    intros h; revert t2; induction h; intros t2 h2; inversion h2; subst;
      try reflexivity;
      try match goal with H : Model.red _ (lam _) _ |- _ => inversion H end;
      try match goal with H : Model.red _ (Con _ _ _ _) _ |- _ => inversion H end;
      try congruence.
    - f_equal; auto.
    - f_equal; auto.
  Qed.

  Lemma whnf_U : whnf U.
  Proof. intros t h; inversion h. Qed.
  Lemma whnf_Pi A B : whnf (Pi A B).
  Proof. intros t h; inversion h. Qed.
  Lemma whnf_Ind d ps is : whnf (Ind d ps is).
  Proof. intros t h; inversion h. Qed.
  Lemma whnf_Con d k ps xs : whnf (Con d k ps xs).
  Proof. intros t h; inversion h. Qed.

  Lemma reds_trans t u v : reds t u -> reds u v -> reds t v.
  Proof. induction 1; eauto using Model.reds. Qed.

  Lemma reds_whnf_eq w t : whnf w -> reds w t -> t = w.
  Proof. intros hw h; destruct h; [reflexivity | exfalso; eapply hw; eassumption]. Qed.

  (** Reducing to a weak-head normal form passes through every reduct. *)
  Lemma reds_confl t w t' : reds t w -> whnf w -> reds t t' -> reds t' w.
  Proof.
    intros hw nw h; revert w hw nw; induction h as [t|t t1 t2 h1 h2 IH]; intros w hw nw; [exact hw|].
    apply IH; [|exact nw]. destruct hw as [|t t3 w h3 h4].
    - exfalso; eapply nw; eassumption.
    - rewrite (red_det _ _ _ h1 h3); exact h4.
  Qed.

  Lemma reds_det t w w' : reds t w -> reds t w' -> whnf w -> whnf w' -> w = w'.
  Proof. intros h h' nw nw'. symmetry; apply (reds_whnf_eq w w' nw), (reds_confl t); assumption. Qed.
End Red.

(** ** Prefixes *)

Lemma PreRel_length F j pre pre' : PreRel F j pre pre' -> length pre = j /\ length pre' = j.
Proof. induction 1; [auto|rewrite !length_app; cbn; lia]. Qed.

Lemma PreRel_snoc_inv F j pre pre' x x' :
  PreRel F (S j) (pre ++ [x]) (pre' ++ [x']) -> PreRel F j pre pre' /\ F j pre x x'.
Proof.
  intros h; inversion h as [|j0 p p' y y' h1 h2 e1 e2 e3]; subst.
  apply app_inj_tail in e2 as [-> ->]; apply app_inj_tail in e3 as [-> ->]; auto.
Qed.

Lemma PreRel_inv F j l l' : PreRel F (S j) l l' ->
  exists pre pre' x x', l = pre ++ [x] /\ l' = pre' ++ [x'] /\ PreRel F j pre pre' /\ F j pre x x'.
Proof. intros h; inversion h; subst; eauto 8. Qed.

(** Relations carried from one family of entries to another. *)
Lemma PreRel_transport (F G : nat -> list tm -> Rel) n :
  (forall j p p' q, j < n -> PreRel F j p p' -> PreRel G j p q -> forall a b, F j p a b -> G j p a b) ->
  forall m pre pre', PreRel F m pre pre' -> m <= n -> PreRel G m pre pre'.
Proof.
  intros H m pre pre' h; induction h as [|j pre pre' x x' h IH hx]; intros hm; constructor.
  - apply IH; lia.
  - eapply H; [lia|exact h|apply IH; lia|exact hx].
Qed.

Section PreRelPER.
  Variables (F : nat -> list tm -> Rel) (n : nat).
  Hypothesis Fp : forall j pre pre', j < n -> PreRel F j pre pre' -> PER (F j pre).
  Hypothesis Ff : forall j pre pre', j < n -> PreRel F j pre pre' -> RelEquiv (F j pre) (F j pre').

  Lemma PreRel_sym m pre pre' : PreRel F m pre pre' -> m <= n -> PreRel F m pre' pre.
  Proof.
    induction 1 as [|j pre pre' x x' h IH hx]; intros hm; constructor.
    - apply IH; lia.
    - apply (Ff j pre pre'); [lia|exact h|]. apply (proj1 (Fp j pre pre' ltac:(lia) h)), hx.
  Qed.

  Lemma PreRel_trans m pre pre' pre'' :
    PreRel F m pre pre' -> PreRel F m pre' pre'' -> m <= n -> PreRel F m pre pre''.
  Proof.
    intros h; revert pre''; induction h as [|j pre pre' x x' h IH hx]; intros pre'' h' hm; [exact h'|].
    apply PreRel_inv in h' as (p1 & p2 & y1 & y2 & e & -> & h1 & h2).
    apply app_inj_tail in e as [<- <-].
    constructor; [apply IH; [exact h1|lia]|].
    apply (proj2 (Fp j pre pre' ltac:(lia) h) _ x'); [exact hx|].
    apply (Ff j pre pre'); [lia|exact h|exact h2].
  Qed.
End PreRelPER.

Lemma skipn_cons_nth {A} r (l l' : list A) a :
  skipn r l = a :: l' -> nth_error l r = Some a /\ skipn (S r) l = l'.
Proof.
  revert l; induction r as [|r IH]; intros [|b l] h; cbn in *; try discriminate.
  - injection h as -> ->; auto.
  - apply IH, h.
Qed.

Lemma app_inj_len {A} (a a' b b' : list A) :
  length a = length a' -> a ++ b = a' ++ b' -> a = a' /\ b = b'.
Proof.
  revert a'; induction a as [|x a IH]; intros [|x' a'] hl he; cbn in *; try discriminate; auto.
  injection he as -> he. destruct (IH a' ltac:(lia) he) as [-> ->]; auto.
Qed.

Ltac whnf_tac := first [apply whnf_U | apply whnf_Pi | apply whnf_Ind | apply whnf_Con].
Ltac same_head h1 h2 :=
  let e := fresh "e" in
  pose proof (reds_det _ _ _ _ h1 h2 ltac:(whnf_tac) ltac:(whnf_tac)) as e;
  try discriminate e.

(** ** A family's relation *)

Section IndProps.
  Variables (Σ : list decl) (d : nat) (D : decl) (ps : list tm).
  Variable RI : nat -> list tm -> Rel.
  Variables RA RD : nat -> nat -> list tm -> Rel.
  Notation ni := (length (d_idx D)).
  Notation IR := (IndRel Σ d D ps RI RA RD).
  Notation RR := (RecRel Σ d D ps RI RA RD).

  (** What the family's case gives its relation, the relations it
      carries being partial equivalences. *)
  Record IndHyps : Prop := {
    HIp : forall j pre pre', j < ni -> PreRel RI j pre pre' -> PER (RI j pre);
    HIf : forall j pre pre', j < ni -> PreRel RI j pre pre' -> RelEquiv (RI j pre) (RI j pre');
    HAp : forall k c j pre pre', nth_error (d_ctors D) k = Some c -> j < length (c_args c) ->
            PreRel (RA k) j pre pre' -> PER (RA k j pre);
    HAf : forall k c j pre pre', nth_error (d_ctors D) k = Some c -> j < length (c_args c) ->
            PreRel (RA k) j pre pre' -> RelEquiv (RA k j pre) (RA k j pre');
    Hret : forall k c xs xs', nth_error (d_ctors D) k = Some c ->
             PreRel (RA k) (length (c_args c)) xs xs' ->
             PreRel RI ni (map (subst (inst (ps ++ xs))) (c_ret c))
               (map (subst (inst (ps ++ xs'))) (c_ret c));
    Hfin : forall k c xs xs' r ix, nth_error (d_ctors D) k = Some c ->
             PreRel (RA k) (length (c_args c)) xs xs' -> nth_error (c_recs c) r = Some (None, ix) ->
             PreRel RI ni (map (subst (inst (ps ++ xs))) ix) (map (subst (inst (ps ++ xs'))) ix);
    HDp : forall k c xs xs' r A0 ix, nth_error (d_ctors D) k = Some c ->
            PreRel (RA k) (length (c_args c)) xs xs' -> nth_error (c_recs c) r = Some (Some A0, ix) ->
            PER (RD k r xs);
    HDf : forall k c xs xs' r A0 ix, nth_error (d_ctors D) k = Some c ->
            PreRel (RA k) (length (c_args c)) xs xs' -> nth_error (c_recs c) r = Some (Some A0, ix) ->
            RelEquiv (RD k r xs) (RD k r xs');
    Hinf : forall k c xs xs' r A0 ix a a', nth_error (d_ctors D) k = Some c ->
             PreRel (RA k) (length (c_args c)) xs xs' -> nth_error (c_recs c) r = Some (Some A0, ix) ->
             RD k r xs a a' ->
             PreRel RI ni (map (subst (inst (ps ++ xs ++ [a]))) ix)
               (map (subst (inst (ps ++ xs' ++ [a']))) ix) }.

  Hypothesis HH : IndHyps.

  Lemma RI_sym l l' : PreRel RI ni l l' -> PreRel RI ni l' l.
  Proof. intros h; eapply PreRel_sym; [apply (HIp HH)|apply (HIf HH)|exact h|lia]. Qed.
  Lemma RI_trans l l' l'' : PreRel RI ni l l' -> PreRel RI ni l' l'' -> PreRel RI ni l l''.
  Proof. intros h h'; eapply PreRel_trans; [apply (HIp HH)|apply (HIf HH)|exact h|exact h'|lia]. Qed.
  Lemma RA_sym k c l l' : nth_error (d_ctors D) k = Some c ->
    PreRel (RA k) (length (c_args c)) l l' -> PreRel (RA k) (length (c_args c)) l' l.
  Proof. intros e h; eapply PreRel_sym; [intros; eapply (HAp HH); eauto|intros; eapply (HAf HH); eauto|exact h|lia]. Qed.
  Lemma RA_trans k c l l' l'' : nth_error (d_ctors D) k = Some c ->
    PreRel (RA k) (length (c_args c)) l l' -> PreRel (RA k) (length (c_args c)) l' l'' ->
    PreRel (RA k) (length (c_args c)) l l''.
  Proof. intros e h h'; eapply PreRel_trans; [intros; eapply (HAp HH); eauto|intros; eapply (HAf HH); eauto|exact h|exact h'|lia]. Qed.

  (** The index is the family's relation up to related indices. *)
  Lemma IndRel_idx is is' t t' : IR is t t' -> PreRel RI ni is is' -> IR is' t t'.
  Proof.
    intros h hi; destruct h as [is t t' k c qs qs' xs xs' ys ys' e h1 h2 p rr pi].
    eapply ir_con; try eassumption. eapply RI_trans; [apply RI_sym, hi|exact pi].
  Qed.

  Lemma IndRel_sym is t t' : IR is t t' -> IR is t' t.
  Proof.
    revert is t t'.
    apply (IndRel_mut Σ d D ps RI RA RD (fun is t t' _ => IR is t' t)
      (fun k xs xs' r rs ys ys' _ => forall c, nth_error (d_ctors D) k = Some c ->
         PreRel (RA k) (length (c_args c)) xs xs' -> skipn r (c_recs c) = rs ->
         RR k xs' xs r rs ys' ys)).
    - intros is t t' k c qs qs' xs xs' ys ys' e h1 h2 p rr IH pi.
      eapply ir_con; [exact e|exact h2|exact h1|eapply RA_sym; eassumption|apply (IH c); auto|].
      eapply RI_trans; [exact pi|eapply (Hret HH); eassumption].
    - intros; constructor.
    - intros k xs xs' r ix rs y y' ys ys' h IH hr IHr c e p hs.
      apply skipn_cons_nth in hs as [hn hs].
      constructor; [|apply IHr with c; auto].
      eapply IndRel_idx; [exact IH|eapply (Hfin HH); eassumption].
    - intros k xs xs' r A ix rs y y' ys ys' h IH hr IHr c e p hs.
      apply skipn_cons_nth in hs as [hn hs].
      constructor; [|apply IHr with c; auto].
      intros a a' ha.
      assert (ha' : RD k r xs a' a).
      { apply (proj1 (HDp HH k c xs xs' r A ix e p hn)).
        apply (HDf HH k c xs xs' r A ix e p hn), ha. }
      eapply IndRel_idx; [apply (IH a' a ha')|eapply (Hinf HH); eassumption].
  Qed.

  Lemma IndRel_trans is t t' : IR is t t' -> forall is2 t'', IR is2 t' t'' -> IR is t t''.
  Proof.
    revert is t t'.
    apply (IndRel_mut Σ d D ps RI RA RD
      (fun is t t' _ => forall is2 t'', IR is2 t' t'' -> IR is t t'')
      (fun k xs xs' r rs ys ys' _ => forall c, nth_error (d_ctors D) k = Some c ->
         PreRel (RA k) (length (c_args c)) xs xs' -> skipn r (c_recs c) = rs ->
         forall xs'' ys'', PreRel (RA k) (length (c_args c)) xs' xs'' ->
         RR k xs' xs'' r rs ys' ys'' -> RR k xs xs'' r rs ys ys'')).
    - intros is t t' k c qs qs' xs xs' ys ys' e h1 h2 p rr IH pi is2 t'' h'.
      destruct h' as [is2 t' t'' k2 c2 qs2 qs2' xs2 xs2' ys2 ys2' e2 h1' h2' p2 rr2 pi2].
      same_head h2 h1'. injection e0 as <- <- ex.
      rewrite e in e2; injection e2 as <-.
      destruct (app_inj_len xs' xs2 ys' ys2) as [<- <-];
        [now rewrite (proj2 (PreRel_length _ _ _ _ p)), (proj1 (PreRel_length _ _ _ _ p2))|exact ex|].
      eapply ir_con; [exact e|exact h1|exact h2'|eapply RA_trans; eassumption|eapply (IH c e p); [reflexivity|eassumption..]|exact pi].
    - intros k xs xs' r c e p hs xs'' ys'' p2 h2; inversion h2; constructor.
    - intros k xs xs' r ix rs y y' ys ys' h IH hr IHr c e p hs xs'' ys'' p2 h2.
      apply skipn_cons_nth in hs as [hn hs].
      inversion h2; subst. constructor; [eapply IH; eassumption|eapply IHr; eauto].
    - intros k xs xs' r A ix rs y y' ys ys' h IH hr IHr c e p hs xs'' ys'' p2 h2.
      apply skipn_cons_nth in hs as [hn hs].
      inversion h2; subst. constructor; [|eapply IHr; eauto].
      intros a a'' ha. apply (IH a a'' ha) with (is2 := map (subst (inst (ps ++ xs' ++ [a'']))) ix).
      match goal with H : forall a a', RD k r xs' a a' -> _ |- _ => apply H end.
      destruct (HDp HH k c xs xs' r A ix e p hn) as [hs1 ht1].
      apply (HDf HH k c xs xs' r A ix e p hn). eapply ht1; [apply hs1, ha|exact ha].
  Qed.

  Lemma IndRel_per is : PER (IR is).
  Proof.
    split; [apply IndRel_sym|]. intros a b c h h'. eapply IndRel_trans; eassumption.
  Qed.
End IndProps.

Section IndTransport.
  Variables (Σ : list decl) (d : nat) (D : decl) (ps : list tm).
  Variables (RI RI2 : nat -> list tm -> Rel) (RA RA2 RD RD2 : nat -> nat -> list tm -> Rel).
  Hypothesis TI : forall l l', PreRel RI (length (d_idx D)) l l' -> PreRel RI2 (length (d_idx D)) l l'.
  Hypothesis TA : forall k c l l', nth_error (d_ctors D) k = Some c ->
    PreRel (RA k) (length (c_args c)) l l' -> PreRel (RA2 k) (length (c_args c)) l l'.
  Hypothesis TD : forall k c xs xs' r A0 ix, nth_error (d_ctors D) k = Some c ->
    PreRel (RA k) (length (c_args c)) xs xs' -> nth_error (c_recs c) r = Some (Some A0, ix) ->
    forall a b, RD2 k r xs a b -> RD k r xs a b.

  Lemma IndRel_transport is t t' :
    IndRel Σ d D ps RI RA RD is t t' -> IndRel Σ d D ps RI2 RA2 RD2 is t t'.
  Proof.
    revert is t t'.
    apply (IndRel_mut Σ d D ps RI RA RD (fun is t t' _ => IndRel Σ d D ps RI2 RA2 RD2 is t t')
      (fun k xs xs' r rs ys ys' _ => forall c, nth_error (d_ctors D) k = Some c ->
         PreRel (RA k) (length (c_args c)) xs xs' -> skipn r (c_recs c) = rs ->
         RecRel Σ d D ps RI2 RA2 RD2 k xs xs' r rs ys ys')).
    - intros is t t' k c qs qs' xs xs' ys ys' e h1 h2 p rr IH pi.
      eapply ir_con; [exact e|exact h1|exact h2|eapply TA; eassumption|apply (IH c); auto|apply TI, pi].
    - intros; constructor.
    - intros k xs xs' r ix rs y y' ys ys' h IH hr IHr c e p hs.
      apply skipn_cons_nth in hs as [hn hs]. constructor; [exact IH|eapply IHr; eauto].
    - intros k xs xs' r A ix rs y y' ys ys' h IH hr IHr c e p hs.
      apply skipn_cons_nth in hs as [hn hs]. constructor; [|eapply IHr; eauto].
      intros a a' ha. apply IH. eapply TD; eassumption.
  Qed.
End IndTransport.

Ltac unR eR h := match type of h with ?R ?x ?y =>
  let h' := fresh in pose proof (proj1 (eR x y) h) as h'; clear h; rename h' into h end.
Ltac toR eR := match goal with |- ?R ?x ?y => apply (proj2 (eR x y)) end.

(** ** The relation *)

Lemma RelEquiv_sym R R' : RelEquiv R R' -> RelEquiv R' R.
Proof. intros h a b; symmetry; apply h. Qed.
Lemma RelEquiv_trans R R' R'' : RelEquiv R R' -> RelEquiv R' R'' -> RelEquiv R R''.
Proof. intros h h' a b; rewrite (h a b); apply h'. Qed.

Section Main.
  Variable Σ : list decl.
  Notation LR := (LR Σ).

  (** A type's relation can be replaced by an equivalent one. *)
  Lemma LR_equiv rec A R R' : LR rec A R -> RelEquiv R R' -> LR rec A R'.
  Proof.
    intros h e; destruct h.
    - eapply LRU; eauto using RelEquiv_trans, RelEquiv_sym.
    - eapply LRPi; eauto using RelEquiv_trans, RelEquiv_sym.
    - eapply LRInd; eauto using RelEquiv_trans, RelEquiv_sym.
  Qed.

  (** A type reducing to a reducible one is reducible. *)
  Lemma LR_reds rec A A' R : reds Σ A A' -> LR rec A' R -> LR rec A R.
  Proof.
    intros hr h; destruct h.
    - eapply LRU; eauto using reds_trans.
    - eapply LRPi; eauto using reds_trans.
    - eapply LRInd; eauto using reds_trans.
  Qed.

  Section Rec.
    Variable rec : option (tm -> Rel -> Prop).
    Hypothesis Hrec : forall L0, rec = Some L0 ->
      (forall A R R', L0 A R -> L0 A R' -> RelEquiv R R') /\
      (forall A R R', L0 A R -> RelEquiv R R' -> L0 A R').

    (** Every relation is a partial equivalence, and a type's relation
        is unique up to equivalence. *)
    Theorem LR_per_irr A R : LR rec A R ->
      PER R /\ forall R', LR rec A R' -> RelEquiv R R'.
    Proof.
      induction 1 as
        [A R L0 hrec h eR
        |A R A0 B0 RA RB h hA IHA hB IHB hf eR
        |A R d D ps is RI RA RD h hD hI IHI hIf his hA IHA hAf hret hfin hDd IHD hDf hinf eR].
      - (* the universe *)
        destruct (Hrec L0 hrec) as [Hirr Heq]. split; [split|].
        + intros a b hab; unR eR hab; destruct hab as (R0 & h1 & h2); toR eR; eauto.
        + intros a b c hab hbc; unR eR hab; destruct hab as (R0 & h1 & h2); unR eR hbc; destruct hbc as (R1 & h3 & h4).
          toR eR; exists R0; split; [exact h1|]. eapply Heq; [exact h4|]. apply RelEquiv_sym, (Hirr b); assumption.
        + intros R' h'; destruct h' as [? ? L1 hrec' h' eR'|? ? ? ? ? ? h'|? ? ? ? ? ? ? ? ? h'].
          * rewrite hrec in hrec'; injection hrec' as <-. eapply RelEquiv_trans; [exact eR|apply RelEquiv_sym, eR'].
          * same_head h h'.
          * same_head h h'.
      - (* Π *)
        assert (HB : forall a b, RA a b -> PER (RB a)) by (intros a b hab; apply (IHB a b hab)).
        destruct (proj1 IHA) as [sA tA]. split; [split|].
        + intros f g hfg; toR eR; intros a b hab; unR eR hfg.
          apply (proj1 (HB a b hab) (app f b) (app g a)). apply (hf b a (sA _ _ hab)), hfg, sA, hab.
        + intros f g k hfg hgk; toR eR; intros a b hab; unR eR hfg; unR eR hgk.
          apply (proj2 (HB a b hab) _ (app g b)); [apply hfg, hab|].
          apply (hf a b hab), hgk. eapply tA; [apply sA, hab|exact hab].
        + intros R' h'; destruct h' as [? ? ? ? h' ?|? ? A0' B0' RA' RB' h' hA' hB' hf' eR'|? ? ? ? ? ? ? ? ? h'].
          * same_head h h'.
          * same_head h h'. injection e as <- <-.
            pose proof (proj2 IHA RA' hA') as eA.
            intros f g; rewrite (eR f g), (eR' f g); split; intros H a b hab.
            -- apply (proj2 (IHB a b (proj2 (eA a b) hab)) (RB' a) (hB' a b hab)), H, eA, hab.
            -- apply (proj2 (IHB a b hab) (RB' a) (hB' a b (proj1 (eA a b) hab))), H, eA, hab.
          * same_head h h'.
      - (* a family *)
        assert (HH : IndHyps D ps RI RA RD).
        { constructor; try assumption.
          - intros j pre pre' hj p; apply (IHI j pre pre' hj p).
          - intros k c j pre pre' e hj p; apply (IHA k c j pre pre' e hj p).
          - intros k c xs xs' r A0 ix e p hr; apply (IHD k c xs xs' r A0 ix e p hr). }
        split; [split|].
        + intros a b hab; toR eR; apply IndRel_sym; [exact HH|]; unR eR hab; exact hab.
        + intros a b c hab hbc; toR eR; eapply IndRel_trans; [exact HH|unR eR hab; exact hab|unR eR hbc; exact hbc].
        + intros R' h'; destruct h' as [? ? ? ? h' ?|? ? ? ? ? ? h'
            |? ? d' D' ps' is' RI' RA' RD' h' hD' hI' hIf' his' hA' hAf' hret' hfin' hDd' hDf' hinf' eR'].
          * same_head h h'.
          * same_head h h'.
          * same_head h h'. injection e as <- <- <-.
            rewrite hD in hD'; injection hD' as <-.
            assert (TI : forall l l', PreRel RI (length (d_idx D)) l l' -> PreRel RI' (length (d_idx D)) l l').
            { intros l l' p; eapply (PreRel_transport _ _ (length (d_idx D))); [|exact p|lia].
              intros j q q' q'' hj hq hq' a b hab. apply (proj2 (IHI j q q' hj hq) _ (hI' j q q'' hj hq')), hab. }
            assert (TI' : forall l l', PreRel RI' (length (d_idx D)) l l' -> PreRel RI (length (d_idx D)) l l').
            { intros l l' p; eapply (PreRel_transport _ _ (length (d_idx D))); [|exact p|lia].
              intros j q q' q'' hj hq hq' a b hab. apply (proj2 (IHI j q q'' hj hq') _ (hI' j q q' hj hq)), hab. }
            assert (TA : forall k c l l', nth_error (d_ctors D) k = Some c ->
              PreRel (RA k) (length (c_args c)) l l' -> PreRel (RA' k) (length (c_args c)) l l').
            { intros k c l l' e p; eapply (PreRel_transport _ _ (length (c_args c))); [|exact p|lia].
              intros j q q' q'' hj hq hq' a b hab. apply (proj2 (IHA k c j q q' e hj hq) _ (hA' k c j q q'' e hj hq')), hab. }
            assert (TA' : forall k c l l', nth_error (d_ctors D) k = Some c ->
              PreRel (RA' k) (length (c_args c)) l l' -> PreRel (RA k) (length (c_args c)) l l').
            { intros k c l l' e p; eapply (PreRel_transport _ _ (length (c_args c))); [|exact p|lia].
              intros j q q' q'' hj hq hq' a b hab. apply (proj2 (IHA k c j q q'' e hj hq') _ (hA' k c j q q' e hj hq)), hab. }
            intros a b; rewrite (eR a b), (eR' a b); split.
            -- apply IndRel_transport; [exact TI|exact TA|].
               intros k c xs xs' r A0 ix e p hr a' b' hab.
               apply (proj2 (IHD k c xs xs' r A0 ix e p hr) _ (hDd' k c xs xs' r A0 ix e (TA k c _ _ e p) hr)), hab.
            -- apply IndRel_transport; [exact TI'|exact TA'|].
               intros k c xs xs' r A0 ix e p hr a' b' hab.
               apply (proj2 (IHD k c xs xs' r A0 ix e (TA' k c _ _ e p) hr) _ (hDd' k c xs xs' r A0 ix e p hr)), hab.
    Qed.

    (** The relations are closed under weak-head expansion. *)
    Hypothesis Hrec_exp : forall L0, rec = Some L0 -> forall A A' R, Model.red Σ A A' -> L0 A' R -> L0 A R.

    Lemma LR_expand A R : LR rec A R ->
      (forall t t' u, Model.red Σ t t' -> R t' u -> R t u) /\
      (forall t u u', Model.red Σ u u' -> R t u' -> R t u).
    Proof.
      induction 1 as
        [A R L0 hrec h eR
        |A R A0 B0 RA RB h hA IHA hB IHB hf eR
        |A R d D ps is RI RA RD h hD hI IHI hIf his hA IHA hAf hret hfin hDd IHD hDf hinf eR].
      - split; intros t t' u hr H; toR eR; unR eR H; destruct H as (R0 & h1 & h2); exists R0;
          split; eauto; eapply Hrec_exp; eassumption.
      - split; intros t t' u hr H; toR eR; unR eR H; intros a b hab.
        + apply (proj1 (IHB a b hab) _ (app t' a)); [constructor; exact hr|apply H, hab].
        + apply (proj2 (IHB a b hab) _ _ (app u b)); [constructor; exact hr|apply H, hab].
      - split; intros t t' u hr H; toR eR; unR eR H; destruct H; eapply ir_con; eauto using reds_step.
    Qed.
  End Rec.

  (** The small types are types. *)
  Lemma LR_cumul L A R : LR None A R -> LR (Some L) A R.
  Proof.
    induction 1 as
      [A R L0 hrec h eR
      |A R A0 B0 RA RB h hA IHA hB IHB hf eR
      |A R d D ps is RI RA RD h hD hI IHI hIf his hA IHA hAf hret hfin hDd IHD hDf hinf eR].
    - discriminate.
    - eapply LRPi; eauto.
    - eapply LRInd; eauto.
  Qed.

  (** The two levels. *)
  Lemma LR0_per_irr A R : LR0 Σ A R -> PER R /\ forall R', LR0 Σ A R' -> RelEquiv R R'.
  Proof. apply LR_per_irr; discriminate. Qed.

  Lemma LR0_expand A R : LR0 Σ A R ->
    (forall t t' u, Model.red Σ t t' -> R t' u -> R t u) /\
    (forall t u u', Model.red Σ u u' -> R t u' -> R t u).
  Proof. apply LR_expand; discriminate. Qed.

  Lemma LR1_per_irr A R : LR1 Σ A R -> PER R /\ forall R', LR1 Σ A R' -> RelEquiv R R'.
  Proof.
    apply LR_per_irr; intros L0 e; injection e as <-; split.
    - intros A' R1 R2 h1 h2; apply (proj2 (LR0_per_irr A' R1 h1)), h2.
    - intros A' R1 R2 h1 e; eapply LR_equiv; eassumption.
  Qed.

  Lemma LR1_expand A R : LR1 Σ A R ->
    (forall t t' u, Model.red Σ t t' -> R t' u -> R t u) /\
    (forall t u u', Model.red Σ u u' -> R t u' -> R t u).
  Proof.
    apply LR_expand; intros L0 e; injection e as <-.
    intros A0 A' R0 hr h; eapply LR_reds; [econstructor; [exact hr|constructor]|exact h].
  Qed.

  (** A small type's relation is its relation as a type. *)
  Lemma LR01_irr A R R' : LR0 Σ A R -> LR1 Σ A R' -> RelEquiv R R'.
  Proof. intros h h'; apply (proj2 (LR1_per_irr A R (LR_cumul _ _ _ h))), h'. Qed.
End Main.
```

### ModelExamples.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): the natural numbers in the model of closed terms. *)
From Stdlib Require Import List Lia.
Import ListNotations.
From IF Require Import Syntax Typing Examples Model ModelProps.

Definition noI : nat -> list tm -> Rel := fun _ _ _ _ => False.
Definition noRel : nat -> nat -> list tm -> Rel := fun _ _ _ _ _ => False.
Definition NatRel : Rel := IndRel Σ0 0 natD [] noI noRel noRel [].

(** The constructors of [ℕ], by position. *)
Lemma natD_ctor k c : nth_error (d_ctors natD) k = Some c ->
  (k = 0 /\ c = {| c_args := []; c_recs := []; c_ret := [] |}) \/
  (k = 1 /\ c = {| c_args := []; c_recs := [(None, [])]; c_ret := [] |}).
Proof. destruct k as [|[|k]]; cbn; intros h; [left|right|destruct k; discriminate]; injection h as <-; auto. Qed.

Lemma N_red : LR0 Σ0 N NatRel.
Proof.
  apply (LRInd Σ0 None N NatRel 0 natD [] [] noI noRel noRel); cbn.
  - constructor.
  - reflexivity.
  - intros; lia.
  - intros; lia.
  - constructor.
  - intros k c j pre pre' hk hj; apply natD_ctor in hk as [[-> ->]|[-> ->]]; cbn in hj; lia.
  - intros k c j pre pre' hk hj; apply natD_ctor in hk as [[-> ->]|[-> ->]]; cbn in hj; lia.
  - intros k c xs xs' hk _; apply natD_ctor in hk as [[-> ->]|[-> ->]]; constructor.
  - intros k c xs xs' r ix hk _ hr; apply natD_ctor in hk as [[-> ->]|[-> ->]];
      destruct r as [|[|r]]; cbn in hr; try discriminate; injection hr as <-; constructor.
  - intros k c xs xs' r A0 ix hk _ hr; apply natD_ctor in hk as [[-> ->]|[-> ->]];
      destruct r as [|[|r]]; cbn in hr; discriminate.
  - intros k c xs xs' r A0 ix hk _ hr; apply natD_ctor in hk as [[-> ->]|[-> ->]];
      destruct r as [|[|r]]; cbn in hr; discriminate.
  - intros k c xs xs' r A0 ix a a' hk _ hr; apply natD_ctor in hk as [[-> ->]|[-> ->]];
      destruct r as [|[|r]]; cbn in hr; discriminate.
  - intros a b; reflexivity.
Qed.

Lemma zero_red : NatRel zero zero.
Proof.
  apply (ir_con _ _ _ _ _ _ _ _ _ _ 0 {| c_args := []; c_recs := []; c_ret := [] |} [] [] [] [] [] []);
    try reflexivity; constructor.
Qed.

Lemma one_red : NatRel (succ zero) (succ zero).
Proof.
  apply (ir_con _ _ _ _ _ _ _ _ _ _ 1 {| c_args := []; c_recs := [(None, [])]; c_ret := [] |}
           [] [] [] [] [zero] [zero]); try reflexivity; try constructor.
  - exact zero_red.
  - constructor.
Qed.

(** By the model's partial equivalence: [1] is related to itself
    through any chain, and the relation separates [0] from [1]. *)
Lemma zero_one : ~ NatRel zero (succ zero).
Proof.
  intros h; inversion h as [is t t' k c qs qs' xs xs' ys ys' e h1 h2 p rr pi]; subst.
  apply natD_ctor in e as [[-> ->]|[-> ->]].
  - apply reds_whnf_eq in h2; [|apply whnf_Con]. discriminate.
  - apply reds_whnf_eq in h1; [|apply whnf_Con]. discriminate.
Qed.

(** A β-redex expands into the relation. *)
Lemma beta_zero : NatRel (app (lam (var 0)) zero) zero.
Proof.
  apply (proj1 (LR0_expand Σ0 N NatRel N_red) _ zero); [constructor|exact zero_red].
Qed.
```
