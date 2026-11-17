# Plan: D5-Sig, a global signature over D5

The parts of D5-Sig, item 7 of the owner's decision of 2026-11-16
(`docs/process/decisions.md`): a global signature over D5 of typed
axioms, opaque constants and definitions that unfold (δ), with the
row's Stab, Safe, Norm and Dec. The judgments over a signature are
D5's judgments of its elaboration (decided 2026-11-16 under the
reversible-decision rule, `decisions.md`), so D5 is unchanged and each
property is D5's, carried through the elaboration. The files are in
`theories/MLTTTarget/Signature/`. Delete this file in the batch that
lands its last part. Each part leaves `make verify` green and may split
further. Landed parts: `git log -- theories/MLTTTarget/Signature`;
the first, (s1), gave the Spec: signatures, their elaboration, the four
judgments, well-formed signatures, the last constant's type and δ;
the second, (s2), the Stab; the third, (s3a), the Safe: weak-head
reduction over a signature, D5's with δ-steps for definitions, each
step elaborated to at most one step of D5, and subject reduction from
D5's.

- (s3b) Norm: a well-typed term over a well-formed signature reduces,
  δ-steps included, to a weak-head normal form over the signature (a
  neutral whose head is an axiom or an opaque constant, or D5's other
  normal forms), from D5's normalization of its elaboration: δ-steps
  at the head terminate, since each unfolds to a body declared
  earlier, and a term with no δ-redex at its head takes, over the
  signature, the step its elaboration takes in D5 (D5's reduction is
  deterministic). With the cell's line.
- (s4) Dec: deciders for well-formed signatures and for the four
  judgments over one, by D5's deciders on the elaboration; a
  certificate in `theories/Certificates` of a `LibCert` record over the
  judgments of `MLTTTarget`, as the map's "Dec certificates" note asks,
  and the cell's line.

Cons stays `absent`: a signature's axioms may be inconsistent. A
signature without axioms could take D5's empty-context consistency by
substituting the opaque constants' bodies; the owner's item does not
ask for it.
