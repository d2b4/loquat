# Rows by layer

Concluded 2026-11-13, in its budget of two batches: the map's
experiment "Rows by layer", run within part (p3) of
[`../plans/cubical-reuse.md`](../plans/cubical-reuse.md) before (p3)
converts another file (owner decision of 2026-11-13,
`../process/decisions.md`). The layered rows build, but a further file
converted on them needed a new row and fields moved down, as on
today's per-file rows, so by that decision the layout is not adopted
and (p3) goes on with the per-file rows. Both batches worked on scratch
trees outside the repository and changed no file under `theories/`.

## Question

Can the rows of route (b), today one module type per shared file
chained by `Include` (ten row files in C4 and in C5), be re-cut into a
few rows by what their fields are (syntax and its substitutions,
judgments, one row per type former), so that a newly converted file
needs no new row, no later batch moves fields between rows, and a new
rung adds a row for each new former instead of copying a chain? If the
layered rows build with no downstream file edited and a further file
converted on them needs no row edit, the layout is adopted for the rest
of (p3); if the order in which rows must compile makes the layers
impractical, this note says where, and (p3) goes on with the per-file
rows.

## Method

The scratch tree is `git archive` of `62714e3c` with the repository's
`_build` copied beside it, built with the repository's switch. A script
merges each rung's rows into layer rows: each merged row is one module
`R` that declares every module type its parts declared (`R <: A <: B`),
includes the row of the layer below, and holds its parts' fields in
their order; each converted file's `Include` and `Require` name the
merged row. `LibCubical` is unchanged: its module types and functors
stay one per shared file, and a merged row meets several of them at
once, since a module with more fields than a module type asks still
meets it.

The build order is read from the rungs' imports: for each field, the
file that proves it; for that file, the converted files (stubs) it
needs, through its imports.

## Batch 1: the build order, and the re-cut

### Where the order cuts

A row compiles after every file its fields alias, and before every
stub that applies a functor to it. Two kinds of field force a row to
come after a stub, and so cut the layers:

1. A functor's result used as a field of a later functor. C5's (and
   C4's) `RowLaws` aliases `ContextLaws.ty_ren_up_shift`, which
   `ContextLaws.v` takes from its functor over `RowContexts`;
   `RowKanTyping` aliases `KanSystems.wf_ty_incl`, `split3_typed` and
   `split3_ends`, from the functor over `RowTyping`;
   `RowIdentityEquivTyping` aliases `EquivTyping.hfiber_wf`, and
   `RowIsEquivTyping` `EquivTyping.contractible_eq`, `hfiber_eq` and
   `IdentityEquivTyping.equiv_wf` and `id_is_equiv_typed`.
2. A lemma of a plain file that imports a stub. `ComLaws.v`, whose fill
   laws `RowLaws` aliases, imports `ContextLaws.v`; `Inversion.v`
   imports `EquivTyping.v`, and `IdentitySquare.v` and
   `IdentityTyping.v` import it in turn, so the lemmas of the three
   that the Glue, Kan and identity-equivalence rows alias come after
   `EquivTyping.v`.

The typing judgments themselves come after the syntax's stubs:
`Typing.v` imports `ComU.v`, and through it every stub of the syntax
(`Equivalences.v`, `ComGlue.v`, `ContextLaws.v`, `ComGlueLaws.v`,
`IdentityEquiv.v`), since C4's and C5's rules mention their
definitions. So no judgment field can share a row with a syntax field
that those stubs use.

Five rows would meet the order: the syntax (`Row`, `RowContexts`), its
laws (`RowLaws`), the judgments (`RowTyping`, `RowCtxConv`,
`RowEquivTyping`), the judgments' laws (`RowGlueTyping`,
`RowKanTyping`, `RowIdentityEquivTyping`) and `RowIsEquivTyping`. Built
so, C5 fails downstream, in `ScontrData.v`: `Entailment.E_refl` there
now names C1a's `Entailment`. The fields from `RowCtxConv` need
`DimConv.v`, which exports C1a-Conj's `Unifiers`, and in the merged
judgments row every file importing `KanSystems.v` loads it, where today
only the importers of `CtxConv.v` and `KanTyping.v` do; this is the
pitfall of 2026-11-13 under "Grep and tooling" in
`../process/pitfalls.md`. Reordering the merged row's `Require` lines
does not help, since the module is loaded either way. A third cause
of cuts, then:

3. A field whose target loads a module that some stubs over the row
   must not load. Here the fields of `RowCtxConv` (`DimConv.v`), which
   only the stubs that import `DimConv.v` anyway (`CtxConv.v`,
   `KanTyping.v`) may share.

The fewest rows that build with no downstream file edited, with
`LibCubical` unchanged, are six, the same in C4 and C5, and they form
a tree, not a chain:

| Layer row | Includes | Today's rows merged | Stubs over it |
| --- | --- | --- | --- |
| `RowSyntax` | | `Row`, `RowContexts` | `Equivalences`, `ComGlue`, `ContextLaws` |
| `RowLaws` | `RowSyntax` | `RowLaws` | `ComGlueLaws`, `IdentityEquiv`, `ComU` |
| `RowTyping` | `RowSyntax` | `RowTyping`, `RowEquivTyping` | `KanSystems`, `EquivTyping` |
| `RowKanTyping` | `RowTyping` | `RowCtxConv`, `RowKanTyping` | `CtxConv`, `KanTyping` |
| `RowTypingLaws` | `RowTyping` | `RowGlueTyping`, `RowIdentityEquivTyping` | `GlueTyping`, `IdentityEquivTyping` |
| `RowIsEquivTyping` | `RowTypingLaws` | `RowIsEquivTyping` | `IsEquivTyping` |

`RowLaws` waits on `ContextLaws.v` (kinds 1 and 2), `RowKanTyping` on
`KanSystems.v` (kind 1) and keeps `DimConv.v` to itself (kind 3),
`RowTypingLaws` on `EquivTyping.v` (kinds 1 and 2), `RowIsEquivTyping`
on `IdentityEquivTyping.v` (kind 1). Only the first merge, of `Row`
and `RowContexts`, and the merge of `RowEquivTyping` into `RowTyping`
are free of all three.

Sizes, by `wc -l` on the rows, with the same 321 fields in each rung:
C5's ten rows have 550 lines, the six layer rows 466; C4's 547 and 463.
The 84 lines saved per rung are the headers and the `Require`,
`Include` and `Module` lines of the four rows merged away; a merged
row's header, which the script took from its first part, would need
rewriting to name all its parts. C4 and C5 built from the layer rows
with no file changed but the rows and the stubs' `Require` and
`Include` lines, and on the scratch tree the audit built and
`scripts/check_assumptions.sh` reported all 2806 headline theorems
closed.

### By type former

Of the 321 fields of C5's rows (the same in C4's), a rough count by
name puts about 178 in no one former (contexts, substitutions and their
laws, the structural rules, stability), and the rest over Σ (22), Π
(19), paths (19), composition and its kin (27), Glue (18), universes
(10) and the equivalences' definitions (28). C5's own formers (natural
numbers, the empty and unit types, sums, identity types) have no field:
no file converted so far reads them. Two findings bear on rows by
former:

- A former's fields span the layers. Glue's syntax and its laws under
  substitution are fields of `RowSyntax` and `RowLaws`, its rules
  (`W_glue`, `TE_glue`) of `RowTyping` at the earliest, and its
  inversion (`wf_glue_inv`, in `Inversion.v`) of `RowTypingLaws`. A row
  per former is therefore a row per former and layer.
- Every row aliases its rung's own constants (C5's `TGlue` is not
  C4's), so every row is restated in each rung, as today. A former's
  row does not carry from one rung to the next; what a new rung saves
  under any cut is the number of row files it restates, not their
  fields.

### What batch 2 tests

`IdentityTyping.v`, the next file the rows would serve, passes laws it
proves first and lemmas of `EquivTyping.v` and `Inversion.v`, and its
results (`centre_typed`, `contraction_typed`, `fibX_wf` and the laws
moved there on 2026-11-13) are fields of `RowTypingLaws`. Converted, it
would be a stub over a row that comes after `EquivTyping.v` and before
`RowTypingLaws`, which no layer row is: the order predicts a new row,
or `RowTypingLaws` split and its identity-equivalence fields moved.
Batch 2 converts it on the scratch tree and counts the rows and fields
it touches, against the same conversion on today's per-file rows.

## Batch 2: one further file converted

`IdentityTyping.v` of C4 and C5 was converted to route (b) twice, on
two scratch trees from `1de220f1`: once on today's per-file rows, and
once on the six layer rows of batch 1 (the same script, re-run).

### Common to both

`LibCubical/IdentityTyping.v`, a section, was folded into a functor
file `LibCubical/IdentityTypingRow.v`: a module type with the
section's 92 parameters as fields, plus `fib_ctx`, `fibX` and
`fiberTy` as fields with `_def` laws (the row's are `eq_refl`), so that
the stub's lemmas name the rung's own definitions, as the files reading
them (`GluingIdEquiv.v`, `NbeSemIdEquiv.v` and others) need; the
section's proofs gained a rewrite by a `_def` law in twelve steps.
Each rung's `fibX`, `fiberTy` and the laws the gen block passed
(`hfiber_centre`, `fiberTy_subst1`, `fibX_dshift`, `fibX_ren`,
`pair_sq_dsubst1`, with `tm_subst1_shift`), and the four laws of the
identity equivalence's types at the file's end, moved to the end of the
rung's `IdentitySquare.v`, which the row can alias; `IdentityTyping.v`
became a one-line `Include`. Of the 95 fields, 36 were new to the rung's
rows.

### What each layout needed

| | Per-file rows | Layer rows |
| --- | --- | --- |
| New row | `RowIdentityTyping`, over `RowGlueTyping` | `RowIdentityTyping`, over `RowTyping` |
| Fields in it | 44: 36 new, 8 moved down | 48: 36 new, 12 moved down |
| Moved from | `RowIdentityEquivTyping` (`id_fun`, `centre`, `contraction`, `T_lam`, `T_pair`, `id_fun_typed`, `wf_sigma_inv`, `hfiber_wf`) | `RowTypingLaws` (the same 8, and `ty_subst1_shift`, `T_fst`, `TE_refl`, `E_app` of its Glue part) |
| Row above re-pointed | `RowIdentityEquivTyping` includes the new row | `RowTypingLaws` includes the new row |
| Other moves | `dshift_dim`, `RowLaws` to `Row` | `dshift_dim`, `RowLaws` to `RowSyntax` |
| Row files in C5 | 10 to 11, 550 to 608 lines | 6 to 7, 466 to 524 lines |

C4 needed the same, line for line. Both trees built whole with no file
edited outside the rows, the converted file, its `IdentitySquare.v` and
`LibCubical`; on each, `scripts/check_assumptions.sh` reported all 2806
headline theorems closed, and on the per-file tree
`scripts/check_standards.py` reported only the ledger rows and the
exception lines a landing batch writes. Each whole build took about
twelve minutes, a time seen, not a timing build.

### Why

Batch 1's order predicted it. `IdentityTyping.v` comes after
`EquivTyping.v` and `Inversion.v` (its fields `hfiber_wf` and
`wf_sigma_inv`) and before `IdentityEquivTyping.v`, whose row aliases
its results. A row comes after every file it aliases and before every
stub over it, and in neither layout does a row sit in that interval, so
each needs a new one. The fields the new row needs that a row above it
already declares move down into it, since a field included from below
cannot be declared again; the layer row above is wider, holding Glue's
fields too, so more moved. `dshift_dim` moved in both because the new
row needs a field of `RowLaws`, on another branch of the tree from
`RowTyping`.

## Verdict

The aim, a converted file needing no row edit, was not met by either
layout, and the layers did not reduce the edits: one new row each, and
more fields moved under the layers (12 against 8). What the layers save
is the headers and `Module` lines of the rows they merge, 84 lines a
rung, which a new row then adds back in part. A conversion needs no row
edit only when its fields fit a row already placed between the files it
aliases and the stubs that use it, and how often that happens depends
on the build order, not on how the rows are cut. By the owner decision
of 2026-11-13 (`../process/decisions.md`), (p3) goes on with the
per-file rows.

Leaves out C1b, normalization, the remaining conversions (most of them
in C2 and C3, and above today's rows in the order), and the
duplicate-name check's handling of included fields. The per-file
conversion built here is (p3)'s next conversion.
