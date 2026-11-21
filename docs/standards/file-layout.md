# File layout

**One subject per file, about 250 lines at most,** so that a reader can
take in a file at once. The 250 is a guideline:
`scripts/check_standards.py` warns about a longer file but does not
fail. Split by concept: syntax, typing, stability lemmas, the logical
relation, its fundamental lemma. A file over 250 lines that is still one
subject stays whole, as does an adapted file whose split would lose its
correspondence to the source. A subject that has no counterpart in a
file's source or in the file it restates, such as a system's instances
of a library's classes, goes into a file of its own when it would take
that file over 250 lines, so that the file keeps its correspondence
(reviews of 2026-11-20 and 2026-11-21 found the kind twice). Never compress code, join lines or drop
comments to get under the guideline: a hard limit bought short files
at the price of readable ones.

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

**A file states facts about itself** (owner, 2026-11-19). Its header says
what it proves, where its content comes from (source and license) and
its layer; not which files import or re-export it, which file it was
folded from beyond provenance, where else the same content lives, or
which check reads it. A fact the tree determines (who imports a file,
counts of entries, lines or theorems, lists of paths) is computed by a
script when a check or a reader needs it, never kept by hand, and no
hand-kept list or heading carries a count. A batch that edits a file
removes that file's derivable cross-references and hand-kept counts;
no batch is spent on a sweep. A fact about another file goes stale
when that file changes. When this rule was made, two in five file
edits changed four lines or fewer, most of them ledger rows,
exception-list lines and headers naming other files.

**Then imports, then content.** Section headers use `(** * Title *)`.

**One directory per system or variant.** `theories/<System>/` holds
one system. A new system gets a directory, a row in the import table in
[systems-and-layers.md](systems-and-layers.md), a row in
`docs/system-map.md`, and its headline theorems in the audit file of
its map section ([proofs.md](proofs.md), "Closed headline theorems").

**Each file has a ledger row, generated from its header.** A `.v`
file under `theories/` is named, as `` `<System>/<File>.v` ``, in a
row of its system's file under `docs/sources/ledger/`, which
`scripts/gen_ledger.py` writes from the header's `Source:` paragraph
(`../sources/ledger.md`): so the header says "Adapted from" or "Ported
from" exactly when the file is adapted or ported, and names the
upstream commit. Run the script after adding, moving or deleting a
file or editing a `Source:` paragraph; `make verify` fails when the
ledger differs from the headers, and `scripts/check_standards.py` on
a file that no ledger file names.

**No trailing whitespace, no tabs.** The script checks both.

The script checks that the header fields are present and that the
license is allowed; the order and the content of each field are for
the author and the review checklist.
