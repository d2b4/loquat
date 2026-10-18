# Naming

These are conventions, not checked rules. Follow them unless a source
being adapted names things differently; then keep the source's names, so
the correspondence stays visible.

**Directories** are system names in PascalCase or a standard acronym:
`STLC`, `SystemF`, `Linear`, `Graded`, `Fuzz`, `NumFuzz`, `Cost`,
`Session`, `MLTT`.

**Files** are `PascalCase.v` named after the layer or subject:
`Syntax`, `Typing`, `Substitution`, `Sigma`, `Safety`, `LogicalRelation`,
`Fundamental`, `Normalization`, `Checker`.

**Judgments** are `snake_case` relations: `has_type`, `step`, `steps`,
`conv`. Rules are `T_` (typing), `S_` (reduction) and `E_` (equality)
plus the term former: `T_lam`, `S_beta`.

**Theorems** are `snake_case` property names: `preservation`,
`progress`, `type_safety`, `normalization`, `typing_subst`,
`fundamental`. A system's main theorems use the plain property name,
since the namespace already names the system.

**Why:** the same property should have the same name in every system,
so `grep -r normalization theories/` finds every proof of it.
