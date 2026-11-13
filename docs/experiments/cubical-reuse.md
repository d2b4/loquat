# Reuse across the cubical rungs

Done: part (p1) of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md),
in its budget of four batches. Each variant is recorded as it was
tried, and the verdict is at the end: all three qualify, and the
pilot's outcomes select (b).

## Question

For files copied unchanged between the cubical rungs C2, C3, C4 and
C5, which of the plan's routes removes the copies at the least cost:
(b) an interface of module types in `LibCubical` with each shared file
a functor that a rung takes with `Include`, (c) the same interface as
a record passed explicitly, or (e) one source from which dune
generates each rung's copy? It informs the owner's decision of
2026-11-13 (decisions.md) on how the rungs share code. The files are
`Equivalences.v` (44 lines, definitions only) and `ComGlueLaws.v` (228
lines, 24 uses of `cbn` or `simpl`), each identical in the four rungs
but for its header and imports.

A variant qualifies if it builds all four rungs and the audit, keeps
every name downstream files and the audit use, adds nothing to `Print
Assumptions`, and builds the four rungs within 20% of today's time.
Measured besides, as the plan's "Extensibility, a first-rank measure"
asks: built first for C2 to C4, how many files outside C5's own a
variant edits to take C5.

## Method

Each variant is a scratch copy of the repository at `23d0410b`, with
`_build` copied in so that dune rebuilds only what the variant
changes; no file under `theories/` in the repository changes. The time
is one `dune build -j8` of `theories/CartesianGlue`,
`theories/CartesianCircle`, `theories/CartesianUniverses`,
`theories/CartesianTarget` and `audit`, from a cache in which
everything else is built. The baseline adds one definition to the end
of each rung's `Equivalences.v` and `ComGlueLaws.v`, which rebuilds the
same dependents a variant does: 6:46 wall clock and 1771 s of user
time, on 2026-11-12, one run each, so differences under about 5% are
within noise.

## Variant (b): functors over module types

### `Equivalences.v`: qualifies

`LibCubical/Equivalences.v` holds a module type `EquivSyntax`, the
eleven names the definitions use, and a functor `Make` holding
`contractible`, `hfiber`, `equiv` and `equiv_fun` as they are today.
Each rung adds a `Row.v` whose module `R <: EquivSyntax` names its own
syntax, and its `Equivalences.v` keeps its header and imports and
becomes one line:

```coq
Include Loquat.LibCubical.Equivalences.Make (Loquat.CartesianGlue.Row.R).
```

- Builds: all four rungs and the audit, at the first attempt with
  `Parameter Inline` (below), with no change to any downstream file;
  `check_assumptions.sh` in the scratch tree reports all 2806 headline
  theorems closed.
- Time: 7:08 wall clock and 1931 s of user time, 5% and 9% over the
  baseline, within the 20% bound. The variant's build also compiles
  the probe files below.
- Files outside C5's own edited to take C5: none. C5 joins by its own
  `Row.v` and its one-line `Equivalences.v`; neither `LibCubical` file
  names a rung, and both are the same whichever rungs take them. The scratch build compiled
  the four rungs together, not C2 to C4 first, but no file outside
  C5's own would differ.
- Lines: today 176 (four copies of 44). Under (b) 120 (the functor, 36,
  and four stubs of 20 to 22 lines, mostly header), plus four rows of
  24, which every later shared file reuses.
- Attempts: three probes before the build. Two failures, each found at
  once from its error:
  1. A rung's `Syntax` cannot itself implement the module type:
     "Signature components for field ty do not match: a definition is
     expected". An inductive type or a constructor does not realize a
     `Parameter`, so each rung needs a row of aliases
     (`Definition TSigma := TSigma.`).
  2. With plain `Parameter` fields, the included definitions mention
     the aliases (`R.TSigma`), not the rung's constructors. They are
     convertible to today's (`eq_refl` checks), but C2's own proof of
     `ty_dsubst_contractible` failed: after `unfold contractible`,
     `cbn [ty_dsubst tm_dsubst]` does not unfold `R.TSigma`, and the
     following `rewrite` found "no subterm matching". `Arguments
     R.TSigma _ _ /.` did not help. Declaring the fields `Parameter
     Inline` did: applying the functor substitutes each alias's body,
     so the included `contractible` is printed with the rung's own
     `TSigma`, `TPi` and `TPath`, and the proof compiled unchanged.
     This settles the plan's first open point under (b).

### `ComGlueLaws.v`: first lemma

The plan asks each variant to start with one small lemma stated against
the interface. `ty_ren_contractible`, in a functor
`LibCubical.ComGlueLaws.Make (R : LawsSyntax) (E : EquivDefs R)`:

- `LawsSyntax` includes `EquivSyntax` and adds, as `Parameter Inline`
  fields, the equations the proof used `cbn [ty_ren tm_ren]` for
  (renaming at `TSigma`, `TPi`, `TPath` and `var`), and the two laws
  it rewrites with. Each rung implements them in a `RowLaws.v`, the
  equations by `eq_refl` and the laws by its own lemmas, since the
  laws live above `Syntax.v` and the row below it.
- `EquivDefs R` is a module type that includes `Equivalences.Make R`,
  so the definitions are manifest fields and a rung passes its own
  `Equivalences` module for them: the included lemma speaks of the
  rung's `contractible`, not of a second copy. A functor that included
  `Equivalences.Make` itself would declare a new `contractible` in the
  rung's `ComGlueLaws`, distinct from the one downstream files rewrite
  with.
- The proof replaces `cbn` by rewriting with the equation fields.
- Included at each rung beside today's `ComGlueLaws.v`, the lemma has
  the same type as the rung's own `ty_ren_contractible` (an equation
  between the two typechecks) and is "Closed under the global
  context", at all four rungs, in the build above.

What the whole file needs: its proofs compute with `cbn` on about 16
formers under three substitutions, so about 48 equation fields, about
25 laws, and the five definitions of `ComGlue.v` (also identical across
the rungs) as manifest fields, about 100 lines of interface, and a
row of laws per rung implementing them.

### The scratch code

```coq
(* LibCubical/Equivalences.v *)
Module Type EquivSyntax.
  Parameter Inline ty tm : Type.
  Parameter Inline TSigma TPi : ty -> ty -> ty.
  Parameter Inline TPath : ty -> tm -> tm -> ty.
  Parameter Inline var : nat -> tm.
  Parameter Inline app : tm -> tm -> tm.
  Parameter Inline fst : tm -> tm.
  Parameter Inline ty_ren : (nat -> nat) -> ty -> ty.
  Parameter Inline tm_ren : (nat -> nat) -> tm -> tm.
  Parameter Inline ty_dshift : ty -> ty.
End EquivSyntax.

Module Make (Import R : EquivSyntax).
(* contractible, hfiber, equiv and equiv_fun, as in the rungs today *)
End Make.

(* CartesianGlue/Row.v *)
From Loquat.CartesianGlue Require Import Syntax.
From Loquat.LibCubical Require Equivalences.
Module R <: Loquat.LibCubical.Equivalences.EquivSyntax.
  Definition ty := ty.
  Definition tm := tm.
  Definition TSigma := TSigma.
  (* and so on for the other eight names *)
End R.

(* LibCubical/ComGlueLaws.v *)
Module Type LawsSyntax.
  Include Loquat.LibCubical.Equivalences.EquivSyntax.
  Parameter Inline ty_ren_TSigma : forall xi A B,
    ty_ren xi (TSigma A B) = TSigma (ty_ren xi A) (ty_ren (up_ren xi) B).
  (* likewise ty_ren_TPi, ty_ren_TPath, tm_ren_var *)
  Parameter Inline ty_ren_dshift : forall xi A, ty_ren xi (ty_dshift A) = ty_dshift (ty_ren xi A).
  Parameter Inline ty_ren_up_shift : forall xi A, ty_ren (up_ren xi) (ty_ren S A) = ty_ren S (ty_ren xi A).
End LawsSyntax.

Module Type EquivDefs (R : Loquat.LibCubical.Equivalences.EquivSyntax).
  Include Loquat.LibCubical.Equivalences.Make R.
End EquivDefs.

Module Make (Import R : LawsSyntax) (Import E : EquivDefs R).
Lemma ty_ren_contractible xi A :
  ty_ren xi (contractible A) = contractible (ty_ren xi A).
Proof.
  unfold contractible; rewrite ty_ren_TSigma, ty_ren_TPi, ty_ren_TPath, !tm_ren_var.
  now rewrite ty_ren_dshift, !ty_ren_up_shift.
Qed.
End Make.

(* at a rung, after its RowLaws.v *)
Include Loquat.LibCubical.ComGlueLaws.Make (Loquat.CartesianGlue.RowLaws.R)
  (Loquat.CartesianGlue.Equivalences).
```

### `ComGlueLaws.v` whole, with `ComGlue.v`: qualifies

The third batch moved the whole of `ComGlueLaws.v` behind the
interface, and `ComGlue.v` with it, since its five definitions are
identical in the four rungs too. Scratch tree at `72276b4d`.

- `LibCubical/ComGlue.v`: a module type `GlueSyntax`, which includes
  `EquivSyntax` and adds the 25 names the five definitions use
  (dimensions and cofibrations among them, since C5's cofibrations are
  `CartesianInterval_Conj`'s and `LibCubical` may import only
  `LibRen`), a functor `Make (R : GlueSyntax) (E : EquivDefs R)`
  holding the definitions as they are today, and a module type
  `GlueDefs R E` that includes it. `EquivDefs` moved to
  `LibCubical/Equivalences.v`.
- `LibCubical/ComGlueLaws.v`: a module type `LawsSyntax` (161 lines)
  over `GlueSyntax`, with 84 `Parameter Inline` fields: the 10
  substitution operations, the 52 computation rules the proofs got from
  `cbn` (each former used under each substitution, `dsubst` and `dup`
  at variables and endpoints, the two clauses of `up`, and the
  unfolding of `hcom`), and the 23 laws they rewrite with. A functor
  `Make (R : LawsSyntax) (E : EquivDefs R) (G : GlueDefs R E)` holds
  the 25 lemmas, each proof as today but for one change: every
  `cbn [..]` became a local tactic that rewrites with the computation
  rules of that substitution until none applies, and a proof that
  ended in `now rewrite` ends in that tactic, since `now` closed some
  goals by computation (`up (up tau) 1` to `var 1`). The tactics are
  `Local`, and do not reach the rungs.
- Each rung: `Row.v` of 34 aliases, as before, and a `RowLaws.v` whose
  module includes `Row.R` and gives the computation rules by `eq_refl`
  and the laws by the rung's own lemmas (`Definition ty_ren_dshift :=
  ty_ren_dshift.`); it imports what the rung's `ComGlueLaws.v` imports.
  `ComGlue.v` and `ComGlueLaws.v` keep their heads and become one
  `Include` each. Generated by one script for all four rungs.

Results:

- Builds: the functor took 8 compiles (below); then C2, and then all
  four rungs and the audit, at the first attempt, with no change to
  any downstream file. `check_assumptions.sh` reports all 2806
  headline theorems closed; `Print Assumptions` on C5's
  `tm_dsubst_com_glue` says "Closed under the global context".
- Time: 6:34 wall clock and 1745 s of user time, 3% and 1% under the
  baseline, within noise. `.vo` size: the converted files and rows
  take 367 KB against 138 KB for today's copies; the four rungs' `.vo`
  files grow by 0.1%.
- Files outside C5's own edited to take C5: none. C5 adds its `Row.v`
  and `RowLaws.v` and its three one-line files, and its cofibrations,
  which differ from the other rungs', needed nothing more than its own
  aliases.
- Lines: today 1434 (four copies of each of the three files). Under
  (b) 1431: 553 in `LibCubical` (43, 103 and 407) and 878 in the
  rungs, of which each rung's `Row.v` and `RowLaws.v` take 146 and its
  three one-line files 71, mostly header. Each rung's `RowLaws.v`
  holds 52 computation rules that `cbn` gave for free, and states
  none of them, but it is the price of each further shared file that
  computes: a file using a former or a law not yet in the interface
  adds a field and a line to every rung's row.
- Attempts and failures, on the functor; each was found from the
  goal, printed by a failing `fail 0 g` in place of the last step:
  1. The rewriting tactic ran each rule once, in order, so a rule
     enabled by a later one (`up_0` after `up_S`) did not fire, and
     `tm_ren S (var 0)` needed the renaming rule of `var` as well. One
     compile to see the goal; fixed by looping the tactic.
  2. After the laws were rewritten, `tm_dsubst sigma (var 1)` was left
     where the rung's `now` had computed it. One compile; fixed by
     ending each proof in the rewriting tactic.
  3. `rewrite hcom_def` rewrote one side only, where `unfold hcom` had
     unfolded both. One compile (and one more lost to a misplaced
     edit); fixed by `rewrite !hcom_def`.
  None was hard to diagnose, but each came from computation the
  rungs' proofs leave implicit, which the functor states.
- Tools: `check_standards.py` in the scratch tree reports the nine
  exception lines for these files as no longer duplicates, which a
  conversion deletes; `Parameter` in the three `LibCubical` files, as
  the plan expected; and, new, the four rungs' `Row.v` as identical
  apart from header and imports, since a row of aliases is the same
  text in every rung. Rows that name each alias's target in full
  (`Definition ty := Loquat.CartesianGlue.Syntax.ty.`) would differ;
  otherwise they need exception lines of their own.

## Variant (e): copies generated by dune

### Both files: qualify

Each file's body, everything after its last `Require` line, is the
same in the four rungs, so it is kept once, as
`LibCubical/shared/Equivalences.body` and
`LibCubical/shared/ComGlueLaws.body` (not `.v`, so the theory does not
compile them). Each rung keeps its own head, the header and the
imports, which differ by rung (C4's `ComGlueLaws.v` imports `ComLaws`,
C5's `ComLaws ComGlue`, C2's and C3's `Induction`), as
`Equivalences.head` and `ComGlueLaws.head`, and a `dune` file in its
directory with one rule per file:

```lisp
(rule
 (targets Equivalences.v)
 (deps Equivalences.head ../LibCubical/shared/Equivalences.body)
 (action
  (with-stdout-to %{targets} (run cat %{deps}))))
```

The theory's `(include_subdirs qualified)` compiles a generated `.v`
in a rung's directory as it compiles a source one.

- Builds: all four rungs and the audit, at the first attempt, with no
  failure; `check_assumptions.sh` reports all 2806 headline theorems
  closed.
- Time: the generated files are byte for byte today's, so the rungs
  compile exactly what they compile today, plus eight `cat` actions.
  The scratch build took 0.7 s because dune's shared cache
  (`~/.cache/dune`) held every output already; the same holds for a
  rung's later builds, and a cold build costs today's.
- Names and assumptions: unchanged, the compiled files being today's.
- Files outside C5's own edited to take C5: none. C5 adds its two heads
  and its `dune` file.
- Lines: today 1087 (four copies of each file). Under (e) 428: the
  bodies 237, the heads 139 and the rungs' `dune` files 52.
- Tools: the rung's `Equivalences.v` and `ComGlueLaws.v` exist only
  under `_build/`. In the scratch tree `check_standards.py` failed
  only on the six lines of `scripts/duplicate-exceptions.txt` for the
  pairs that are no longer files, which a conversion deletes; it no
  longer checks those files' headers or ledger rows, which would move
  to the heads and the bodies. Search over built modules (the
  `rocq-search` skill) sees them; `grep` over `theories/<rung>/` and
  coq-lsp on the source tree do not, so a proof in a generated file is
  read and stepped through in its body, under no rung's imports.
- A rung whose copy must change for its own formers stops taking the
  body and keeps a source file again, as today: (e) holds identical
  files only, and shares no structure between near-copies.

## Variant (c): records passed explicitly

### Both files, with `ComGlue.v`: qualify

The fourth batch built (c) on what (b) had moved, `Equivalences.v`,
`ComGlue.v` and the whole of `ComGlueLaws.v`, in a scratch tree at
`89d6e197`.

- `LibCubical`: three records with primitive projections,
  `EquivSyntax` (the 11 names), `GlueSyntax` (a coercion field to
  `EquivSyntax` and the 25 further names) and `LawsSyntax` (a coercion
  field to `GlueSyntax` and the 84 fields of (b)'s `LawsSyntax`), each
  projection's record argument implicit. The definitions and the 25
  lemmas are (b)'s text in sections over one record, with local
  notations for `ty`, `tm`, `dim`, `cof` and the nine definitions at
  that record. The fields that name only `ty_ren`, `tm_ren` or `hcom`
  needed the record given (`@ty_ren lw_gl`), and `tm_ren_up_shift` a
  binder's type, since nothing else fixes the record there.
- Each rung: a `Row.v` building the two syntax records from its own
  names, and a `RowLaws.v` building `LawsSyntax`, its 52 computation
  rules by `intros; reflexivity` and its laws by its own lemmas, ended
  by `Defined` so that the rows compute.
- Names: the definitions downstream files unfold (80 files of the four
  rungs unfold one of the nine) must keep today's bodies, so each rung
  states each definition by a tactic that unfolds the generic one at
  the row, folds back the rung's names for the generic definitions it
  uses (`hfiber`, `equiv_fun`, `contr_extend`, `glue_to_fiber` and
  `wglue` in `icom_glue`), and reduces the row's projections. Each
  lemma is stated by a tactic that computes its statement from the
  generic lemma's in the same way, and proved by the generic lemma at
  the row: two lines a lemma, in every rung. `Print` under `Printing
  All` gives the same text for the nine definitions and 25 statements
  in C2 and C5 as today's, `let`s included.

Results:

- Builds: the library at the first attempt (two compiles, the proofs
  being (b)'s), C2 at the second, and then all four rungs and the
  audit at the first, with no change to any downstream file;
  `check_assumptions.sh` reports all 2806 headline theorems closed.
- Time: 7:27 wall clock and 1681 s of user time, 10% over and 5%
  under the baseline, within the 20% bound. `.vo` size: the converted
  files and rows take 245 KB against 138 KB today and 367 KB under
  (b).
- Files outside C5's own edited to take C5: none, as under (b).
- Lines: 1656, against 1434 today and 1431 under (b): 622 in
  `LibCubical` and 256 per rung (`Row.v` 16, `RowLaws.v` 26, and the
  three files 40, 62 and 112, the definitions by tactic and the
  lemmas two lines each).
- Attempts and failures: one, in C2's `ComGlue.v`: "The term
  `Row.cub_glue` has type `ComGlue.GlueSyntax` while it is expected to
  have type `Equivalences.EquivSyntax`". A rung only `Require`s
  `LibCubical`'s modules, so as not to bring the projections' names
  over its own, and a coercion is active only where its module is
  imported, so the rung names the coercion path in full. Found from
  the message at once. The library's proofs were (b)'s, already
  debugged, so (c)'s count is not comparable with (b)'s on them.
- Tools: `check_standards.py` reports no `Parameter`, since a record
  declares none; `Defined` without a comment in each `RowLaws.v`; and
  the rungs' `Row.v` as identical, as under (b).
- What differs from (b) in use: a lemma added to a shared file under
  (b) reaches every rung through its `Include`, while under (c) every
  rung adds the lemma's two lines; under both, a field added to the
  interface adds a line to every rung's row. (c) declares no
  `Parameter`, so it needs no change to the standards' rule on axioms
  and parameters, which (b) does.

## Verdict

(p1) is complete within its budget of four batches. All three
variants qualify on both files: each builds the four rungs and the
audit, keeps every name downstream files use, leaves all 2806 headline
theorems closed, builds within 20% of today's time, and takes C5
without editing a file outside C5's own.

By the outcomes of (p1): (b) and (c) both qualify on both files, so
one of them becomes the route for files outside normalization. Taking
C5 edits no file outside C5's own under either, and (b) has fewer
lines (1431 against 1656), so (b) is ahead on lines and level on files
edited, and the outcomes select (b). (e) is not the route under these
outcomes, since (b) qualifies on files that compute.

For the owner's decision (p2), what the outcomes do not weigh:

- (e) costs fewest lines and no interface, and keeps each rung's proofs
  computing on its own syntax, but its files leave the source tree and
  it shares no structure.
- (b) needs `Parameter` inside `LibCubical`'s module types, a change
  to the standards' rule on the closed-theorems commitment, which is
  the owner's; (c) needs none.
- Under (b) and (c), a shared file that computes moves the
  computation into each rung's row (52 rules here), and a proof ending
  in `now` loses what conversion gave it; under (e) nothing changes in
  the proofs.
- Under (b), a lemma added to a shared file needs no rung edit; under
  (c) it needs two lines in every rung.

What the pilot does not show: files that use inversion or induction,
normalization and near-copies, nor Equations' `simp` and `funelim`
on a rung's functions, which neither file uses.
