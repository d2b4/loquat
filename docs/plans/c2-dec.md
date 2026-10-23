# Plan: C2's Dec

The parts left of C2's Dec (`CartesianGlue/`), moved from the backlog
on 2026-10-23 with the owner's decision of that date
([decisions.md](../process/decisions.md)). Delete this file in the
batch that lands its last part. Each part leaves `make verify` green
and may split further; the parts landed are in
`git log -- theories/CartesianGlue`, and the decisions they rest on are
in `decisions.md`.

## Route

C1c's route, normalization by evaluation into a domain, with readback
directed by the type, by option (a) of the decision of 2026-10-22 on
C2's Dec: Glue types compared by their cofibration and base and, at
each face of the cofibration, by the instances of their parts. Parts
(d1) to (d5), (d6a), (d6b1) and (d6b2) have landed: the domain,
evaluation and readback by fuel, the completeness model and its fundamental lemma,
completeness of readback up to the placeholders, readback writing the
part of a `glue` as the system of its readbacks at the faces (decision
of 2026-10-23 on readback), the decision of type equality from a
decider of term equality (`TypeDecision.v`), equality under
cofibration hypotheses from the instances at the faces
(`FaceDecision.v`), plain terms and their laws (`Plain.v`), the
inversion of typing at each head (`Inversion.v`, (d6b1)), and the
erasure of placeholders with the representatives of readings and the
laws of their systems at one face (`Representatives.v`, (d6b2)).

## Parts left

- (d6b3) The uniqueness of representatives up to judgmental
  equality: two of `Representatives.v`'s `rep_ne` (or `rep_nf` at one
  type, `rep_ty`) under no hypotheses whose erasures are equal are
  equal, by mutual induction, `Inversion.v` at each head, `glue_eq_inv`
  for a neutral `unglue`'s equivalence and a `glue`'s parts, and
  `split_entry_ty` and `split_eq` for systems, with `sys_ok_glue` and
  `sys_ok_tube`. No plainness hypothesis: representatives' `if`
  motives are Glue-free by `rep_ty`.
- (d6c) on: gluing for soundness, after C1c's `Gluing*.v`, relating a
  term to a representative of its reading, neutrals carrying their
  types. Soundness relates `glue a` to `glue (ccanon a)` by
  `faces_sound` and `faces_cover` (decision of 2026-10-22 on how
  readback writes a Glue type's cofibration).
- (d7) The decision of equality of plain terms, after C1c's
  `Decision.v` and `FaceDecision.v`; `TypeDecision.v`'s `ty_eq_dec_of`
  then takes a decider restricted to plain terms. The Dec cell is then
  partial (decision of 2026-10-23 on plain terms).
- (d8) The checker and its certificate.

## Why plain terms

Finding of 2026-10-23, planning (d6), which answered the open question
of the decision of 2026-10-23 on readback: a Glue type's parts in a
frozen `if` motive matter for soundness. With `x : Bool → Bool` and
`p : isEquiv (λz. z)` in the context and `i` free, let
`C(y) = Glue [i = 0 ↦ Bool, (λz. z, if y p p)] Bool`,
`C'(y) = Glue [i = 0 ↦ Bool, (λz. z, if (x true) p p)] Bool`,
`b = glue [i = 0 ↦ true] true`, `t = if_C (x true) b b` and
`u = if_C' (x true) b b`. Both have type `C(x true)`, and `unglue t`
and `unglue u` read back alike (the motives are read as
`TGlue (ccanon (i = 0)) TBool abort Bool`), but `E_if` asks for
`C ≡ C'`, which `glue_eq_inv` refutes, and no other rule relates them.
Reading a motive's partial type and equivalence at the faces, as (d5a)
reads a `glue`'s part, would need `cteq` to relate the equivalences as
elements of their types, which its Glue clause does not (it relates
their functions only), so that every law of `cteq` in (d3) and (d4)
would change.

So (d6) and (d7) are stated for plain terms, types and contexts, whose
`if` motives have no Glue type in their type structure. Kan
composition writes no `if`, so plain terms evaluate to plain neutrals.
Strengthening `cteq`'s Glue clause later can lift the hypothesis. The
hypotheses of plainness stay cheap to reverse until (d7) states the
cell.

## Open

- From the plan of 2026-10-22: whether (d6) can relate the parts under
  the cofibration by their instances at its faces alone, which
  Sterling and Angiuli's partial normal forms suggest (arXiv
  2101.11479v2, Fig. 7, p. 9) and C1c's `FaceDecision.v` does for
  equality. C2's `FaceDecision.v` (d5b1) gives equality under
  cofibration hypotheses from the instances at the faces.

## Waiting on this plan

C3's Cons and Dec follow C2's routes (decisions of 2026-10-22 on C2's
Cons and Dec), and C4's Norm restates C2's parts
([c4-norm.md](c4-norm.md)), so each starts once C2's corresponding
part has landed.
