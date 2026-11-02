# Soundness of (a′) on C2-Plain

The experiment of the map's "Experiments" section of that name, started
2026-11-01 under the reversible-decision rule (decisions.md,
2026-11-01), after the verdict of
[lifting-plainness.md](lifting-plainness.md). This file holds its plan
while it runs; the batch that lands its last part replaces the plan
with the note that [README.md](README.md) asks for.

## Question

Is (a′)'s readback sound on C2-Plain: is every typed term, and every
well-formed type, without cofibration hypotheses related to the normal
form it reads back to, where a normal Glue type carries its `T` and
both open terms of its equivalence as systems over the faces of its
cofibration? Each outcome selects a decision:

- sound: a plan lifting plainness in C2 by (a′) goes on to its other
  untested half, the clause of `com` at Glue types, as the verdict of
  "Lifting plainness from C2's Dec" asks;
- not sound, or not provable within the budget: the question goes back
  to option (d) of the decision of 2026-10-23 (compare `if` motives by
  the decision of type equality), or plainness is recorded as a
  boundary of the cubical branch.

## What it leaves out

C2-Plain's fragment: no Π, Σ, paths or Kan composition, so the result
does not show soundness of (a′) where `com` reads a Glue type's whole
equivalence, nor where an equivalence is not a pair of open terms of
the type, as C2's `equiv T B` is not; no universes (C4), circle (C3) or
checker. The decision of equality from soundness, completeness and
uniqueness of normal forms is not in the budget; a part left over after
(q6) may take it.

## Plan

Budget: six batches, (q1) to (q6). Each part leaves `make verify`
green. Written here, following C2's files of the same subjects for the
fragment, as C2-Plain's earlier files follow C2's.

- (q1) Substitution of terms and its functionality (`Substitution.v`,
  `Functionality.v`), C2-Plain's Stab. `T_unglue` takes the Glue type's
  formation, as C2's takes its equivalence's typing (decisions.md,
  2026-11-01). Landed 2026-11-01.
- (q2) Presupposition: a typed term's type is well formed, and both
  sides of an equation are typed; with the conversion of a binder's
  type and of an equivalent cofibration, which `TE_glue`'s right side
  needs. Landed 2026-11-01.
- (q3) Normal forms as a relation, after C2's `NfOf.v`: `ne_of`,
  `nf_of`, `nfty_of` and systems, where a normal Glue type relates its
  `T` as a system of normal types at the faces (`rbsys_ty`'s chain) and
  its open terms as systems of normal forms under the binder of their
  argument; their typing and closure under renaming. Landed 2026-11-01:
  a system of open terms lives in a context extended by `T`, a type
  only where the cofibration holds, so it is renamed into a context
  asked to be well formed only at its faces' unifiers.
- (q4) The gluing relation, after C2's `Gluing.v`, Kripke in renamings
  and stages and closed under judgmental equality, with reflection and
  reification of terms and of types with Glue parts. Landed 2026-11-01:
  without Π the relation recurses on the syntactic type, and a glued
  Glue type asks, where its cofibration holds, that each open term of
  its equivalence send glued arguments to terms glued to its value
  (`open_glued`), which (q5)'s fundamental lemma must supply.
- (q5) The glued semantic judgments and the glued fundamental lemma.
  Landed 2026-11-01: without Π, a glued substitution renamed and
  extended by a glued argument supplies `open_glued`, so the motives
  are the glued judgments themselves; the rule of `if` holds at every
  motive, Glue types included, so the lemma asks no plainness.
- (q6) Soundness: a typed term, and a well-formed type, without
  cofibration hypotheses is related to its readback by `nf_of`, and
  `nfty_of`; and this note.
