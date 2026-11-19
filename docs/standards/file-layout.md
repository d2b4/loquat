# File layout

**One subject per file, about 250 lines at most,** so that a reader can
take in a file at once. The 250 is a guideline:
`scripts/check_standards.py` warns about a longer file but does not
fail. Split by concept: syntax, typing, stability lemmas, the logical
relation, its fundamental lemma. A file over 250 lines that is still one
subject stays whole, as does an adapted file whose split would lose its
correspondence to the source. Never compress code, join lines or drop
comments to get under the guideline. Dan Blick made the limit a
guideline on 2026-10-18; until then the script failed on a longer file.

**Line 1 opens a docstring.** Every `.v` file starts with a
`(** ... *)` comment that states, in this order:

1. What the file defines or proves, in one sentence.
2. `Source:` the work the file builds on, with authors and a
   citation. Code translated from another development says "Adapted
   from"; code written here says "Written here, following" and names
   the paper, book or development whose definitions and proofs it
   restates. "Written here" alone is only for files with no source,
   such as the audit.
3. `System:` the directory under `theories/` (or `audit`), and
   optionally `Layer:`, the stage where the file sits: `syntax`,
   `specification`, `syntactic metatheory`, `semantic metatheory` or
   `algorithms`.
4. `License:` per [licensing.md](licensing.md).

Example:

```coq
(** Type safety of the simply typed λ-calculus with booleans.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, theorems 9.3.5 and 9.3.9.

    System: STLC. Layer: syntactic metatheory.

    License: MIT. *)
```

**A file states facts about itself** (owner decision of 2026-11-19,
[`../process/decisions.md`](../process/decisions.md)). Its header says
what it proves, where its content comes from (source and license) and
its layer; not which files import or re-export it, which file it was
folded from beyond provenance, where else the same content lives, or
which check reads it. A fact the tree determines (who imports a file,
counts of entries, lines or theorems, lists of paths) is computed by a
script when a check or a reader needs it, never kept by hand, and no
hand-kept list or heading carries a count. A batch that edits a file
removes that file's derivable cross-references and hand-kept counts;
no batch is spent on a sweep.

**Then imports, then content.** Section headers use `(** * Title *)`.

**One directory per system or variant.** `theories/<System>/` holds
one system. A new system gets a directory, a row in the import table in
[systems-and-layers.md](systems-and-layers.md), a row in
`docs/system-map.md`, and its headline theorems in its audit file
(`audit/Assumptions.v`, or `audit/Dependent.v` and
`audit/DependentDec.v` for the dependent ladder, or `audit/Cubical.v`
for the cubical branch).

**Each file has a ledger row.** A `.v` file under `theories/` is
named, as `` `<System>/<File>.v` ``, in a row of its system's file under
`docs/sources/ledger/`, which records where it came from;
`scripts/check_standards.py` fails on a file that no ledger file names
(added 2026-10-22, after a review found two files without rows).

**No trailing whitespace, no tabs.** The script checks both.

The script checks that the header fields are present and that the
license is allowed; the order and the content of each field are for
the author and the review checklist.
