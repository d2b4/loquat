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
judgments, well-formed signatures, the last constant's type and δ.

- (s2) Stab: a judgment stays derivable when the signature is extended
  by a well-formed declaration, the constant at every index has its
  declared type (by weakening and (s1)), and an axiom can be
  instantiated by a term of its type (substitution, D5's
  `typing_subst1` through the elaboration) or replaced by a definition.
  With `audit/cells.txt`'s D5-Sig Stab line.
- (s3) Safe and Norm: reduction over a signature, D5's weak-head
  reduction with δ-steps for definitions, mapped by the elaboration to
  D5's reduction sequences (weak-head reduction closed under
  substitution, proved here unless D5 has it); subject reduction and
  normalization of well-typed terms over a well-formed signature, from
  D5's. With the cells' lines.
- (s4) Dec: deciders for well-formed signatures and for the four
  judgments over one, by D5's deciders on the elaboration; a
  certificate in `theories/Certificates` of a `LibCert` record over the
  judgments of `MLTTTarget`, as the map's "Dec certificates" note asks,
  and the cell's line.

Cons stays `absent`: a signature's axioms may be inconsistent. A
signature without axioms could take D5's empty-context consistency by
substituting the opaque constants' bodies; the owner's item does not
ask for it.
