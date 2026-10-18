# Systems and layers

**Systems are independent.** Each directory under `theories/` is one
system with its own syntax, judgments and lemmas. A system imports the
Rocq standard library, Equations, and its own files. It imports another
system only when the table below declares it an extension of that
system, which is how the dependent ladder (D1 to D5 in the system map)
reuses earlier rungs.

**Layers within a system** follow the method in
[`../vision.md`](../vision.md): `syntax`, `specification`,
`syntactic metatheory`, `semantic metatheory`, `algorithms`. A file
imports only files of its own layer or lower. The header names the
layer; the order is not yet checked by the script.

## Import table

The script reads this table from `scripts/check_standards.sh`
(`SYSTEM_IMPORTS`); keep the two in step.

| System | May also import |
| --- | --- |
| `STLC` | nothing |
| `SystemT` | nothing |

**Why:** a shared syntax library would make every system pay for the
binders of the richest one, and a change to it could break systems that
do not need the change. Each system restating a few dozen lines of
renaming and substitution is the cheaper cost, and it lets binders be
compared across systems.
