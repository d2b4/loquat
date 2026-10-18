# File layout

**One subject per file, at most 250 lines.** A file over 250 lines
fails `scripts/check_standards.sh`, so that a reader can take in a file
at once. Split by concept: syntax, typing, stability lemmas, the logical
relation, its fundamental lemma. An adapted file that cannot be split
without losing its correspondence to the source may be exempted by name
in the script, with the reason in its ledger row.

**Line 1 is a docstring.** Every `.v` file starts with `(** ... *)`
stating, in this order:

1. What the file defines or proves, in one sentence.
2. `Source:` the work the file builds on, with authors and a
   citation. Code translated from another development says "Adapted
   from"; code written here says "Written here, following" and names
   the paper, book or development whose definitions and proofs it
   restates. "Written here" alone is only for files with no source,
   such as the audit.
3. `System:` the directory under `theories/`, and optionally `Layer:`,
   a short description of where the file sits, such as `syntax` or
   `semantic metatheory`.
4. `Dependencies:` the project files and libraries it imports.
5. `License:` per [licensing.md](licensing.md).

Example:

```coq
(** Type safety of the simply typed λ-calculus with booleans.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, theorems 9.3.5 and 9.3.9.

    System: STLC. Layer: syntactic metatheory.
    Dependencies: STLC.Syntax, STLC.Typing, STLC.Substitution, Stdlib.

    License: MIT. *)
```

**Then imports, then content.** Section headers use `(** * Title *)`.

**One directory per system or variant.** `theories/<System>/` holds one system. A
new system gets a directory, a row in the table in
[systems-and-layers.md](systems-and-layers.md), a row in
`docs/system-map.md`, and its headline theorems in
`audit/Assumptions.v`.

**No trailing whitespace, no tabs.** Checked by the script.
