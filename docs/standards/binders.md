# Binders and substitution

**De Bruijn indices with parallel substitution.** Terms use `var : nat
-> tm`. Each system defines `ren` (renaming by `nat -> nat`), `subst`
(parallel substitution by `nat -> tm`), `scons` (extension) and `up`
(lifting under a binder), as `theories/STLC/Syntax.v` does.

**Prove the σ-calculus laws pointwise.** Extensionality lemmas
(`ren_ext`, `subst_ext`) take pointwise equality of the function
arguments, so no functional extensionality axiom is needed. The
composition laws (`ren_ren`, `subst_ren`, `ren_subst`, `subst_subst`,
`subst_id`) go in the system's `Sigma.v`, proved before the semantic
layer needs them.

**Stability in the PCUIC order.** Typing under renaming first, then
under well-typed substitution, then single substitution and weakening
as corollaries (`theories/STLC/Substitution.v`).

**Generated syntax is allowed later.** A system with many binders may
generate this layer with Autosubst 2, as LogRel-Coq does, once the tool
passes the dependency rule in [foundation-and-build.md](foundation-and-build.md).
Until then, write it by hand.
