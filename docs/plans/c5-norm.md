# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.

- (n3) The laws of evaluation, as C4's:
  (n3e2) evaluation under a substitution above an environment of its values, in
  the order of C4's `SubstOrderSup.v` and `EvalSubstSup.v`, so that a substituted term and the term
  under the environment of its values compute cofinally alike.
- (n4) The completeness model, with clauses at the new types, and its
  fundamental lemma.
- (n5) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree;
  with `audit/cells.txt`'s C5 Norm line.
