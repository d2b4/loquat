# Route (g) on C2 and C3

In progress: part (p1b) of
[`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), the pilot of
route (g), with a budget of five batches. Batch 1, the probe, is done
and recorded here; the plan holds the open batches. Like
[`cubical-reuse.md`](cubical-reuse.md), it works on scratch files
outside the repository and changes no file under `theories/`.

## Question

Can Product Lines of Theorems' recipe (Delaware, Cook and Batory,
OOPSLA 2011, as read in
[`../product-line-review.md`](../product-line-review.md)) build C2's
and C3's syntax, substitutions and typing judgments, and a proof by
induction over each, so that adding the circle to C2 adds the circle's
files and edits none of C2's, at a cost no higher than today's copies?
It informs the owner's decision of 2026-11-13 (decisions.md) on how the
rungs share code, for the files that prove by induction over the syntax
or the derivations, which (p1) left out.

## Method

Each feature is a module whose definitions and lemmas are stated over
parameters standing for the final `ty` and `tm`; each product is a
module that defines the final types and dispatches to the features.
The base feature has C2's formers, the circle feature C3's additions;
the products are C2 (base) and C3 (base and circle). Files are compiled
with `rocq compile` against the repository's `_build` at `7caf3031`.
Lines are counted without blank lines and comments; today's slice
counted the same way is the inductive types and renaming of
`Syntax.v`, with `Scheme`, `ren_ext_all` and `ren_comp_all` of
`SyntaxLaws.v`: 71 lines in C2 and 80 in C3, 151 together.

## Batch 1: the probe

Renaming (`ty_ren`, `tm_ren`) and two laws by induction over the
syntax, renaming's extensionality and its composition (the second
assumes the first, as a feature's stated assumption), built both ways
the plan names.

### (g1) wrapping constructors

A feature's syntax is an inductive type over the final types, its
operations and law cases are functions and lemmas on it, and the
product's types wrap each feature's type in a constructor, a nested
inductive in a mutual block:

```coq
(* Base.v *)
Inductive base_ty {ty tm : Type} : Type :=
| TBool_ | TPi_ (A B : ty) | TSigma_ (A B : ty) | TPath_ (A : ty) (a0 a1 : tm)
| TGlue_ (a : cof) (T : ty) (f : tm) (B : ty).
(* base_tm likewise, with var_ to unglue_ *)
Definition base_ty_ren rty rtm xi (A : base_ty ty tm) : base_ty ty tm :=
  match A with
  | TPi_ A B => TPi_ (rty xi A) (rty (up_ren xi) B)  (* and so on *)
  end.
(* What an induction hypothesis says of a node's children, and its proof
   from functions on all children, used by every product's principle. *)
Definition base_ty_all P Q (A : base_ty ty tm) : Prop :=
  match A with TBool_ => True | TPi_ A B | TSigma_ A B => P A /\ P B | ... end.
Definition base_ty_all_gen P Q (f : forall A, P A) (g : forall t, Q t) A
  : base_ty_all P Q A := ...
Lemma base_ty_ren_ext : forall b, base_ty_all ext_P ext_Q b -> forall xi zeta,
  (forall n, xi n = zeta n) -> base_ty_ren xi b = base_ty_ren zeta b.

(* C3.v *)
Inductive ty : Type := TB : base_ty ty tm -> ty | TC : s1_ty ty tm -> ty
with tm : Type := MB : base_tm ty tm -> tm | MC : s1_tm ty tm -> tm.
Fixpoint ty_ren xi A {struct A} : ty :=
  match A with
  | TB b => TB (base_ty_ren ty_ren tm_ren xi b)
  | TC c => TC (s1_ty_ren xi c)
  end
with tm_ren xi t {struct t} : tm := (* MB and MC likewise *).
Fixpoint ty_ind' A : P A :=          (* by hand, in a section *)
  match A with
  | TB b => HTB b (base_ty_all_gen P Q ty_ind' tm_ind' b)
  | TC c => HTC c (s1_ty_all_gen P Q ty_ind' tm_ind' c)
  end
with tm_ind' t : Q t := (* likewise *).
Lemma ren_ext_all : ... .
Proof.
  apply ty_tm_ind; intros b IH xi zeta H; cbn; apply f_equal;
    [ exact (Base.base_ty_ren_ext ty_ren tm_ren b IH xi zeta H)
    | exact (Circle.s1_ty_ren_ext ty_ren tm_ren b IH xi zeta H)
    | (* base_tm, s1_tm likewise *) ].
Qed.
Notation TPi A B := (TB (TPi_ A B)).  (* today's names, usable in patterns *)
```

- Rocq accepts the nested mutual block, and the guard checker accepts
  the fixpoints, which pass `ty_ren` unapplied to a feature's
  non-recursive function and are checked through its unfolding.
- Rocq generates no useful induction principle for a nested type: each
  product needs its own, written by hand (19 lines for C3), from each
  feature's `_all` predicate and its proof `_all_gen` (written once per
  feature, 37 lines for the base). `Scheme` and `Combined Scheme` do not
  apply.
- `inversion` works through the extra constructor: `TPi A B = TPi A' B'`
  and `wf (TPi A B)` for an inductive `wf` over the product's syntax
  invert as today, and `discriminate` separates `TPi A B` from `TS1`.
  With an abbreviation per constructor, patterns and statements keep
  today's names, but `destruct` and `induction` on a `ty` give the two
  wrapping constructors, so every downstream case analysis changes
  shape, and a constructor is no longer a function to pass unapplied.
- Six failed compiles: `cbn` leaves a feature's function with no
  `match` (`s1_ty_ren` returning `TS1_`) folded, so `f_equal` descended
  to `xi = zeta` (twice, until the function matched on its argument);
  `f_equal` on `TC (s1_ty_ren xi c) = TC (s1_ty_ren zeta c)` descended
  past the feature's function to its arguments (fixed with `apply
  f_equal`); a feature lemma that does not use a section hypothesis
  loses it as an argument, so the circle's composition case for `ty`
  takes two arguments fewer than the base's; and one error in the
  scratch script that wrote C2's product from C3's.

### (g2) a flat product

A product's types are flat, today's inductive types with the
features' constructors together. A feature states its clauses of
renaming as equations over the constructors and the final functions,
a class that the product proves by reflexivity, and proves one lemma
per constructor for each law, which the product's skeleton finds by
`eauto` in a hint database:

```coq
(* Laws.v: the statements, shared by the features and the products *)
Definition ext_P rty A := forall xi zeta, (forall n, xi n = zeta n) -> rty xi A = rty zeta A.
(* ext_Q, comp_P and comp_Q likewise *)

(* Circle.v *)
Section Circle.
Context {ty tm : Type} (TS1 : ty) (tbase : tm) (tloop : dim -> tm)
  (s1ind : ty -> tm -> tm -> tm -> tm)
  (rty : (nat -> nat) -> ty -> ty) (rtm : (nat -> nat) -> tm -> tm).
Class CircleRen := {
  r_TS1 xi : rty xi TS1 = TS1;
  r_tbase xi : rtm xi tbase = tbase;
  r_tloop xi r : rtm xi (tloop r) = tloop r;
  r_s1ind xi C b l x : rtm xi (s1ind C b l x)
    = s1ind (rty (up_ren xi) C) (rtm xi b) (rtm xi l) (rtm xi x) }.
Context `{CircleRen}.
Ltac e := unfold ext_P, ext_Q; intros; rewrite ?r_TS1, ?r_tbase, ?r_tloop, ?r_s1ind;
  f_equal; eauto using up_ren_ext.
Lemma s1ind_ext C b l x : ext_P rty C -> ext_Q rtm b -> ext_Q rtm l -> ext_Q rtm x ->
  ext_Q rtm (s1ind C b l x).
Proof. e. Qed.
(* TS1_ext, tbase_ext, tloop_ext, and the four _comp lemmas likewise *)
End Circle.
#[export] Hint Resolve TS1_ext tbase_ext tloop_ext s1ind_ext : ren_ext.

(* C3.v: the inductive types and fixpoints are today's, verbatim *)
#[local] Instance circle_ren : CircleRen TS1 tbase tloop s1ind ty_ren tm_ren.
Proof. constructor; reflexivity. Qed.
(* base_ren likewise *)
Scheme ty_mut := Induction for ty Sort Prop
  with tm_mut := Induction for tm Sort Prop.
Combined Scheme ty_tm_mut from ty_mut, tm_mut.
Lemma ren_ext_all : (forall A, ext_P ty_ren A) /\ (forall t, ext_Q tm_ren t).
Proof. apply ty_tm_mut; intros; eauto with ren_ext typeclass_instances. Qed.
```

- The product is today's `Syntax.v` with two instances, so `Scheme`,
  `Combined Scheme`, `inversion`, `destruct` and every downstream file
  see what they see today. The instances check the product's clauses
  against the features' equations: a clause that differs fails
  `reflexivity`.
- The skeleton is one line per law whatever the number of constructors
  or their order, since `eauto` picks each constructor's case from the
  features' hints. It needs `typeclass_instances`: a feature lemma takes
  every constructor of its feature and the class instance as arguments,
  and only the instance determines the constructors the conclusion does
  not mention.
- The cost is a line per constructor per law in the features, and the
  product's inductive types and fixpoints restated per rung, as today's
  `Syntax.v` is copied; a script could generate them from the features'
  constructors and equations, which the plan's (g2) foresaw.
- One failed compile: the skeleton's `eauto` without
  `typeclass_instances`.

### Measures

| Files | (g1) | (g2) |
| --- | --- | --- |
| Base feature | 102 | 98, and 7 in `Laws.v` |
| Circle feature | 59 | 34 |
| C2 product | 49 | 68, of which 51 today's |
| C3 product | 63, and 10 of tests | 79, of which 60 today's |
| Total | 273 | 286, of which 175 not today's |
| Failed compiles | 6 | 1 |

Today's slice is 151 lines. Each file compiles in under a second. The
(g1) products name four constructors by abbreviation; naming all 21
of C2 and 25 of C3, as downstream files would need, adds about 42
lines. Adding the circle to C2 edited no file of C2's in either: it
added the circle's feature and the C3 product.

Per added function or law the two cost about the same: a function is a
match of one line per constructor in (g1)'s feature, an equation of one
line per constructor in (g2)'s and the product's clause; a law is a
lemma per feature and sort with a shared tactic in (g1), and a lemma of
one line per constructor in (g2). Once per feature, (g1) needs the
`_all` predicates and their proofs, and once per product a hand-written
induction principle.

### The choice: (g2)

The batches that follow use (g2). In lines the two are within 10% on
the probe, but (g1) changes the shape of each product's types: every
downstream `destruct`, `induction` and case analysis on a type or term
would change, each product needs a hand-written induction principle,
and for the judgments of batch 3 each would be a nested indexed family
whose `inversion` goes through two layers and whose mutual induction
principle over five judgments is written by hand. (g2) keeps the
products as they are today, so batch 4's equivalence with today's C3 is
the identity for the syntax, and Rocq's own schemes serve. It also
failed less. Its open cost is the restated product, which batch 2 or 3
can have a script generate from the features if that costs less than
the products it writes.
