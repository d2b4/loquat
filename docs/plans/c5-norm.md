# Plan: C5's Norm

The parts of C5's Norm (`CartesianTarget/`): normalization by C4's
route, normalization by evaluation with soundness by gluing, C4's files
over C1a-Conj's cofibrations with the rules of C5's new types. Delete
this file in the batch that lands its last part. Each part leaves
`make verify` green and may split further.
Landed parts are in `git log -- theories/CartesianTarget`.

- (n4) The completeness model, with clauses at the new types, and its
  fundamental lemma.
  - Readback at the circle, C4's `NbeRbS1.v`: C5 reads a composition's
    tube at each clause `C` of `nf (cshift (ccanon a))` by
    `vshift (face_mgu C)`, where C4 read it at `dup (face_mgu e)`, which
    `s1per`'s clause at `dscons x sigma` matches by conversion. In C5
    the two stages are only pointwise equal, so `s1per_rb` needs
    readback to agree at such stages (`vrel_shift`, `eval_vrel`'s
    readback clause), and C4's `rsys_rbs1` restated over C5's `rsys`,
    which skips clauses that are not `clause_ok`.
- (n5) Gluing for soundness, which gives normalization: a term judged
  under no cofibration hypotheses equals the readback of its value, a
  normal form of `NormalForms.v`, and under hypotheses a normal tree;
  with `audit/cells.txt`'s C5 Norm line.
