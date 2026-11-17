# Inductive families on a small system

In progress, batch 1 of at most six, 2026-11-16. Item 8 of the owner's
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

The open batches; batch 1, (A)'s specification, is recorded below.

2. (A)'s stability: renaming and substitution lemmas over the nested
   syntax and the telescope operations, then weakening and substitution
   of the judgments.
3. (A)'s model on closed terms: a predicate in `Prop` for each closed
   type, judgmental equality to a canonical form as in the canonicity
   proofs by gluing, with a family's case an inductive predicate over
   its constructors' telescopes; and its invariance under judgmental
   equality.
4. (A)'s fundamental lemma, with the schema's cases (former,
   constructors, and the eliminator by induction on the family's
   predicate), then canonicity and consistency of closed terms.
5. (B): indexed W-types in the same language, their model's case, the
   natural numbers, vectors and the identity family elaborated with
   their ι-rules checked, and the generativity point above.
6. Measures, verdict, and the decision entry for D5's variant.

## Method

Scratch files `Syntax.v`, `Typing.v` and `Examples.v` import only
`Stdlib`, under the logical prefix `IF`, compiled in that order with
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

## Scratch code

### Syntax.v

```coq
(** Scratch, experiment "Inductive families on a small system", variant
    (A): syntax of a small dependent language, Π, one Russell universe
    and a schema of global inductive declarations, with de Bruijn
    renaming and substitution written by hand. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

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

(** ** Iterated forms *)

Definition Pis (D : list tm) (B : tm) : tm := fold_right Pi B D.
Definition apps (t : tm) (us : list tm) : tm := fold_left app us t.

(** [vars n]: the variables of a telescope of length [n], the first
    one outermost. *)
Definition vars (n : nat) : list tm := map (fun i => var (n - 1 - i)) (seq 0 n).

(** [inst_tele ps D]: the telescope [D], whose [j]-th entry lives under
    the parameters and the [j] entries before it, with the parameters
    instantiated by [ps]. *)
Definition inst_tele (ps : list tm) (D : list tm) : list tm :=
  map (fun '(j, A) => subst (upn j (inst ps)) A) (combine (seq 0 (length D)) D).

(** ** The schema *)

(** An argument of a constructor: a non-recursive one of a small type,
    or a recursive one, at indices [ix] and, if [dom] is [Some D],
    under a binder of type [D] (an infinitary argument, as [W]'s). The
    types live under the parameters and the arguments before it;
    [ix] under [D] as well, when there is one. *)
Inductive arg : Type :=
| Nonrec (A : tm)
| Rec (dom : option tm) (ix : list tm).

Record ctor : Type := { c_args : list arg; c_ret : list tm }.

(** A declaration: parameter types, each under the ones before;
    index types, under the parameters and the indices before; and the
    constructors, whose return indices live under the parameters and
    all of the constructor's arguments. *)
Record decl : Type := { d_pars : list tm; d_idx : list tm; d_ctors : list ctor }.

Section Schema.
  Variable (d : nat) (D : decl).
  Let np := length (d_pars D).

  (** The type of an argument, under the parameters and the [j]
      arguments before it. *)
  Definition arg_ty (j : nat) (a : arg) : tm :=
    match a with
    | Nonrec A => A
    | Rec None ix => Ind d (map (lift j) (vars np)) ix
    | Rec (Some A) ix => Pi A (Ind d (map (lift (S j)) (vars np)) ix)
    end.

  Definition arg_tele (c : ctor) : list tm :=
    map (fun '(j, a) => arg_ty j a) (combine (seq 0 (length (c_args c))) (c_args c)).

  (** The positions of the recursive arguments, with them. *)
  Definition recs (c : ctor) : list (nat * option tm * list tm) :=
    flat_map (fun '(j, a) => match a with
                             | Nonrec _ => []
                             | Rec o ix => [(j, o, ix)]
                             end)
      (combine (seq 0 (length (c_args c))) (c_args c)).

  (** The motive's type at parameters [ps]: a function of the indices
      and of an element of the family at them, into the universe. *)
  Definition motive_ty (ps : list tm) : tm :=
    let ni := length (d_idx D) in
    Pis (inst_tele ps (d_idx D))
      (Pi (Ind d (map (lift ni) ps) (vars ni)) U).

  (** The type of the induction hypothesis for the [r]-th recursive
      argument, [(j, o, ix)], under [Γ], the [n] arguments and the [r]
      hypotheses before it, for the motive [P] and parameters [ps] in
      [Γ]. *)
  Definition ih_ty (ps : list tm) (P : tm) (n r : nat) (rc : nat * option tm * list tm) : tm :=
    let '(j, o, ix) := rc in
    let w := n - j + r in
    match o with
    | None =>
        apps (lift (n + r) P)
          (map (fun t => lift w (subst (upn j (inst ps)) t)) ix
             ++ [var (n - 1 - j + r)])
    | Some A =>
        Pi (lift w (subst (upn j (inst ps)) A))
          (apps (lift (S (n + r)) P)
             (map (fun t => ren (up_ren (fun i => w + i)) (subst (upn (S j) (inst ps)) t)) ix
                ++ [app (var (n - j + r)) (var 0)]))
    end.

  Definition ih_tele (ps : list tm) (P : tm) (c : ctor) : list tm :=
    let n := length (c_args c) in
    map (fun '(r, rc) => ih_ty ps P n r rc) (combine (seq 0 (length (recs c))) (recs c)).

  (** The type of the branch for the constructor [k], [c]. *)
  Definition branch_ty (ps : list tm) (P : tm) (k : nat) (c : ctor) : tm :=
    let n := length (c_args c) in
    let m := length (recs c) in
    Pis (inst_tele ps (arg_tele c))
      (Pis (ih_tele ps P c)
         (apps (lift (n + m) P)
            (map (fun t => lift m (subst (upn n (inst ps)) t)) (c_ret c)
               ++ [Con d k (map (lift (n + m)) ps) (map (lift m) (vars n))]))).

  (** As a telescope: the [k]-th entry is lifted over the [k] branches
      before it, which its instantiation drops again. *)
  Definition branch_tys (ps : list tm) (P : tm) : list tm :=
    map (fun '(k, c) => lift k (branch_ty ps P k c))
      (combine (seq 0 (length (d_ctors D))) (d_ctors D)).

  (** The induction hypotheses of the ι-rule, for arguments [xs]. *)
  Definition ih_val (ps : list tm) (P : tm) (bs : list tm) (xs : list tm)
      (rc : nat * option tm * list tm) : tm :=
    let '(j, o, ix) := rc in
    let pre := ps ++ firstn j xs in
    let x := nth j xs U in
    match o with
    | None => Elim d ps P bs (map (subst (inst pre)) ix) x
    | Some _ =>
        lam (Elim d (map (lift 1) ps) (lift 1 P) (map (lift 1) bs)
               (map (subst (up (inst pre))) ix) (app (lift 1 x) (var 0)))
    end.

  Definition ih_vals ps P bs (c : ctor) xs : list tm :=
    map (ih_val ps P bs xs) (recs c).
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
  | ty_lam Γ A B t : ty (A :: Γ) t B -> ty Γ (lam t) (Pi A B)
  | ty_app Γ A B t u : ty Γ t (Pi A B) -> ty Γ u A -> ty Γ (app t u) (subst1 u B)
  | ty_Ind Γ d D ps is :
      nth_error Σ d = Some D ->
      tys Γ [] ps (d_pars D) -> tys Γ ps is (d_idx D) ->
      ty Γ (Ind d ps is) U
  | ty_Con Γ d k D c ps xs :
      ctor_of d k D c ->
      tys Γ [] ps (d_pars D) -> tys Γ ps xs (arg_tele d D c) ->
      ty Γ (Con d k ps xs) (Ind d ps (map (subst (inst (ps ++ xs))) (c_ret c)))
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
      ty (A :: Γ) t B -> ty Γ u A -> eq Γ (app (lam t) u) (subst1 u t) (subst1 u B)
  | eq_eta Γ A B t : ty Γ t (Pi A B) -> eq Γ (lam (app (lift 1 t) (var 0))) t (Pi A B)
  | eq_Ind Γ d D ps ps' is is' :
      nth_error Σ d = Some D ->
      eqs Γ [] ps ps' (d_pars D) -> eqs Γ ps is is' (d_idx D) ->
      eq Γ (Ind d ps is) (Ind d ps' is') U
  | eq_Con Γ d k D c ps ps' xs xs' :
      ctor_of d k D c ->
      eqs Γ [] ps ps' (d_pars D) -> eqs Γ ps xs xs' (arg_tele d D c) ->
      eq Γ (Con d k ps xs) (Con d k ps' xs')
        (Ind d ps (map (subst (inst (ps ++ xs))) (c_ret c)))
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
      let is := map (subst (inst (ps ++ xs))) (c_ret c) in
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

  (** ** Well-formed signatures *)

  (** [small Γ Δ]: each entry of the telescope [Δ] is a small type in
      [Γ] and the entries before it. *)
  Inductive small : list tm -> list tm -> Prop :=
  | small_nil Γ : wf_ctx Γ -> small Γ []
  | small_cons Γ A Δ : ty Γ A U -> small (A :: Γ) Δ -> small Γ (A :: Δ).

  Definition arg_below (d : nat) (a : arg) : bool :=
    match a with
    | Nonrec A => below d A
    | Rec None ix => forallb (below d) ix
    | Rec (Some A) ix => below d A && forallb (below d) ix
    end.

  (** A declaration is well formed when its telescopes are, its
      constructors' arguments are small, their return indices fit
      its index telescope, and it names only the families before it:
      so it occurs in its constructors' arguments only as a recursive
      argument's type, which is strict positivity. *)
  Definition wf_decl (d : nat) (D : decl) : Prop :=
    let pars := rev (d_pars D) in
    forallb (below d) (d_pars D ++ d_idx D) = true /\
    wf_ctx (rev (d_idx D) ++ pars) /\
    Forall (fun c =>
      forallb (arg_below d) (c_args c) = true /\
      forallb (below d) (c_ret c) = true /\
      small pars (arg_tele d D c) /\
      tys (rev (arg_tele d D c) ++ pars)
        (map (lift (length (c_args c))) (vars (length (d_pars D)))) (c_ret c) (d_idx D))
      (d_ctors D).

  Definition wf_sig : Prop := forall d D, nth_error Σ d = Some D -> wf_decl d D.
End Judgments.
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
     d_ctors := [ {| c_args := []; c_ret := [] |};
                  {| c_args := [Rec None []]; c_ret := [] |} ] |}.
(** [Vec (A : U) : ℕ -> U], index 1: [nil : Vec A 0] and
    [cons (n : ℕ) (a : A) (v : Vec A n) : Vec A (succ n)]. *)
Definition vecD : decl :=
  {| d_pars := [U]; d_idx := [Ind 0 [] []];
     d_ctors := [ {| c_args := []; c_ret := [Con 0 0 [] []] |};
                  {| c_args := [Nonrec (Ind 0 [] []); Nonrec (var 1); Rec None [var 1]];
                     c_ret := [Con 0 1 [] [var 2]] |} ] |}.
(** [Id (A : U) (a : A) : A -> U], index 2: [refl : Id A a a]. *)
Definition idD : decl :=
  {| d_pars := [U; var 0]; d_idx := [var 1];
     d_ctors := [ {| c_args := []; c_ret := [var 0] |} ] |}.
(** [W (A : U) (B : A -> U)], index 3:
    [sup (a : A) (f : B a -> W A B)]. *)
Definition wD : decl :=
  {| d_pars := [U; Pi (var 0) U]; d_idx := [];
     d_ctors := [ {| c_args := [Nonrec (var 1); Rec (Some (app (var 1) (var 0))) []];
                     c_ret := [] |} ] |}.
(** [⊥], index 4, with no constructor. *)
Definition emptyD : decl := {| d_pars := []; d_idx := []; d_ctors := [] |}.

Definition Σ0 : list decl := [natD; vecD; idD; wD; emptyD].

Notation N := (Ind 0 [] []).
Notation zero := (Con 0 0 [] []).
Notation succ n := (Con 0 1 [] [n]).

(** [ty_Con] with its constructor named and its type computed. *)
Lemma ty_Con' Γ d k D c ps xs T :
  nth_error Σ0 d = Some D -> nth_error (d_ctors D) k = Some c ->
  T = Ind d ps (map (subst (inst (ps ++ xs))) (c_ret c)) ->
  tys Σ0 Γ [] ps (d_pars D) -> tys Σ0 Γ ps xs (arg_tele d D c) ->
  ty Σ0 Γ (Con d k ps xs) T.
Proof. intros h1 h2 -> h3 h4. eapply ty_Con; [split|..]; eauto. Qed.

Lemma wf_nil' : wf_ctx Σ0 [].
Proof. constructor. Qed.

Lemma ty_N Γ : wf_ctx Σ0 Γ -> ty Σ0 Γ N U.
Proof. intros h. eapply ty_Ind; [reflexivity | cbn; constructor; auto | cbn; constructor; auto]. Qed.

Lemma wf_N Γ : wf_ctx Σ0 Γ -> wf_ty Σ0 Γ N.
Proof. intros h. apply wf_small, ty_N, h. Qed.

Lemma ty_zero Γ : wf_ctx Σ0 Γ -> ty Σ0 Γ zero N.
Proof.
  intros h. eapply (ty_Con' _ 0 0 natD); [reflexivity | reflexivity | reflexivity | cbn; cbn; constructor; auto | cbn; constructor; auto].
Qed.

Lemma ty_succ Γ n : ty Σ0 Γ n N -> wf_ctx Σ0 Γ -> ty Σ0 Γ (succ n) N.
Proof.
  intros hn h. eapply (ty_Con' _ 0 1 natD); [reflexivity | reflexivity | reflexivity | cbn; cbn; constructor; auto |].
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
  eapply (ty_Con' _ 1 1 vecD); [reflexivity | reflexivity | reflexivity | cbn; exact hp |].
  cbn. constructor; [apply ty_zero, h|].
  constructor; [cbn; apply ty_zero, h|].
  constructor; [|cbn; constructor; auto]. cbn.
  eapply (ty_Con' _ 1 0 vecD); [reflexivity | reflexivity | reflexivity | cbn; exact hp | cbn; constructor; auto].
Qed.

(** [refl : Id ℕ 0 0]. *)
Example ty_refl_zero : ty Σ0 [] (Con 2 0 [N; zero] []) (Ind 2 [N; zero] [zero]).
Proof.
  pose proof wf_nil' as h.
  eapply (ty_Con' _ 2 0 idD); [reflexivity | reflexivity | reflexivity | | cbn; constructor; auto].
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
    cbn. apply ty_lam. apply ty_N. constructor. apply wf_N, h. }
  assert (hW : ty Σ0 [] (Ind 3 [N; lam N] []) U)
    by (eapply ty_Ind; [reflexivity | apply hp, h0 | cbn; constructor; auto]).
  assert (h1 : wf_ctx Σ0 [Pi N (Ind 3 [N; lam N] [])]).
  { constructor. apply wf_Pi; [apply wf_N, h0|]. apply wf_small.
    eapply ty_Ind; [reflexivity | apply hp | cbn; constructor; auto]; constructor; apply wf_N, h0. }
  eapply (ty_Con' _ 3 0 wD); [reflexivity | reflexivity | reflexivity | cbn; apply hp, h1 |].
  cbn. constructor; [apply ty_zero, h1|]. constructor; [|cbn; constructor; auto]. cbn.
  eapply ty_conv; [eapply ty_var; [exact h1 | reflexivity] |]. cbn.
  apply eq_ty_Pi; [apply wf_N, h1 | |].
  - apply eq_ty_small, eq_sym.
    change N with (subst1 zero N) at 1.
    apply (eq_beta _ _ N U); [apply ty_N | apply ty_zero, h1].
    constructor. apply wf_N, h1.
  - apply eq_ty_small, eq_refl. eapply ty_Ind; [reflexivity | apply hp | cbn; constructor; auto];
      constructor; apply wf_N, h1.
Qed.

(** [ty_var] and [ty_app] with their types computed. *)
Lemma ty_var' Γ n A T :
  wf_ctx Σ0 Γ -> nth_error Γ n = Some A -> T = lift (S n) A -> ty Σ0 Γ (var n) T.
Proof. intros h1 h2 ->. apply ty_var; auto. Qed.

Lemma ty_app' Γ A B t u T :
  ty Σ0 Γ t (Pi A B) -> ty Σ0 Γ u A -> T = subst1 u B -> ty Σ0 Γ (app t u) T.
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
    refine (eq_iota Σ0 Γ 0 1 natD {| c_args := [Rec None []]; c_ret := [] |}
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
  all: repeat constructor; cbn.
  all: repeat tstep.
  all: try (eapply (ty_Con' _ 0 1 natD); [reflexivity | reflexivity | reflexivity | |]; repeat tstep).
  all: try (eapply (ty_Con' _ 0 0 natD); [reflexivity | reflexivity | reflexivity | |]; repeat tstep).
  all: try (eapply ty_app'; [eapply ty_var'; [ | reflexivity | reflexivity] | | reflexivity]; repeat tstep).
Qed.
```
