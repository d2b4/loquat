# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.

- (n2b) The domain with the new types' values and codes, and evaluation,
  reflection and readback by fuel, reading a system of a composition
  over the clauses of `Normal.nf` (C1a-Conj) of the canonical
  cofibration, as `NormalForms.v` does.
- (n3) The laws of evaluation.
- (n4) The completeness model, with clauses at the new types, and its
  fundamental lemma.
- (n5) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree;
  with `audit/cells.txt`'s C5 Norm line.
