# Binders and substitution

**Each system chooses its own representation.** The header of its
`Syntax.v` names the representation, and says why when it differs from
the systems before it. Comparing representations is one of Loquat's
aims ([`../vision.md`](../vision.md)).

## Options

| Representation | What it buys | What it costs | Used by |
| --- | --- | --- | --- |
| De Bruijn indices with parallel substitution (σ-calculus) | α-equivalence is equality; the substitution laws are standard and can be generated (Autosubst 2, Stark et al., CPP 2019) | Shifts make rules hard to read; renaming and composition lemmas for each system and each sort of variable | `STLC`, `SystemT`, `STLC_NbE`, `SystemF`, `Linear`, `Graded`, `MLTT`; LogRel-Coq, MetaRocq |
| Scope-indexed de Bruijn (`tm : nat -> Type`) | Ill-scoped terms cannot be written | Dependent types on the index; more bookkeeping in Rocq than in Agda | `STLC_Scoped`; `graded-type-theory` |
| Explicit substitutions in the syntax | Substitution is a rule, not a lemma | The equality judgment grows a substitution calculus | McTT |
| Locally nameless with cofinite quantification | Rules read like the paper's; suited to named contexts, linear splitting and channel names | Opening and closing lemmas; cofinite quantification in every binder rule | Aydemir et al., POPL 2008 |
| Intrinsically typed terms | Only well-typed terms exist; type safety holds by construction; good for normalization by evaluation | Hard for dependent types; the typing judgment is no longer a separate, readable relation | `STLC_Intrinsic`; Benton et al., JAR 2012 |

## Guidance, not rules

- **An adapted development keeps its representation.** Matching the
  source is cheaper than translating it, and the ledger then records a
  smaller change.
- **Avoid the functional extensionality axiom.** Whatever the
  representation, state the substitution laws for pointwise-equal
  arguments, as `theories/STLC/Syntax.v` does. The audit would reject a
  headline theorem that used the axiom.
- **A second representation is a variant.** It gets its own directory
  ([systems-and-layers.md](systems-and-layers.md)) and an experiment
  note in `docs/experiments/`.
