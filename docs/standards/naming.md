# Naming

These are conventions, not checked rules. Follow them unless a source
being adapted names things differently; then keep the source's names, so
the correspondence stays visible.

**Directories** are system names in PascalCase or a standard acronym:
`STLC`, `SystemF`, `Linear`, `Graded`, `Fuzz`, `NumFuzz`, `Cost`,
`Session`, `MLTT`, `MLTTSigmaId` for D2, MLTT with Σ and identity
types, `MLTTUniverses` for D3, D2 with a hierarchy of universes,
`MLTTUnivalence` for D4 and `MLTTTarget` for D5, the target. A variant
adds an underscore and a suffix for its technique, such as `STLC_LN` ([systems-and-layers.md](systems-and-layers.md))
or `MLTTSigmaId_WeakJ` for D2-W, D2 with weak J.

**Files** are `PascalCase.v`, named after their subject:
`Syntax`, `Typing`, `Substitution`, `Sigma`, `Safety`, `LogicalRelation`,
`Fundamental`, `Normalization`, `Checker`.

**Judgments** are `snake_case` relations: `has_type`, `step`, `steps`,
`conv`. A rule's name is a prefix for its judgment, `T_` (typing),
`S_` (reduction) or `E_` (equality), followed by the term former or the
rule's name: `T_lam`, `S_beta`.

**Theorems** are `snake_case` property names: `preservation`,
`progress`, `type_safety`, `normalization`, `typing_subst`,
`fundamental`. A system's main theorems use the plain property name,
since the namespace already names the system.

**Why:** the same property should have the same name in every system,
so `grep -r normalization theories/` finds every proof of it.
