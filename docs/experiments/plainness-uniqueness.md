# Uniqueness of (a′)'s normal forms on C2-Plain

The experiment of the map's "Experiments" section of that name, started
2026-11-01 under the reversible-decision rule (decisions.md,
2026-11-01), after the verdict of
[plainness-soundness.md](plainness-soundness.md). This file holds its
plan while it runs; the batch that lands its last part replaces the
plan with the note that [README.md](README.md) asks for.

## Question

Are two terms, or two types, related to one normal form of (a′) on
C2-Plain judgmentally equal (NfOf.v's `nf_of` and `nfty_of`)? A normal
Glue type relates its partial type as a system of types over its faces,
and the open terms of its equivalence as systems in a context extended
by that partial type, so two Glue types with one normal type have open
terms related in two contexts whose last types are equal only at the
faces. With soundness and completeness, uniqueness decides C2-Plain's
judgmental equality. Each outcome selects a decision:

- unique: lifting plainness in C2 by (a′) goes on to the clause of
  `com` at Glue types, its last untested half;
- not unique, or not provable within the budget: the question goes
  back to option (d) of the decision of 2026-10-23 (compare `if`
  motives by the decision of type equality), or `nf_of` is changed so
  that its systems determine their terms.

## What it leaves out

C2-Plain's fragment: no Π, Σ, paths or Kan composition, so the result
does not show uniqueness where C2's normal forms of those formers meet
(a′)'s Glue types; no universes (C4), circle (C3) or checker.

## Plan

Budget: four batches, (r1) to (r4). Each part leaves `make verify`
green. Written here, following C2's files of the same subjects for the
fragment.

- (r1) Equality from the faces: a term equals its instance by a
  unifier the cofibrations entail (`DimConv.v`, with the open terms of
  a Glue type's equivalence in the motive, as `Functionality.v`'s
  `open_eq`), judgments at an instance by such a unifier carried back
  (`CtxConv.v`), and two terms, or types, equal at the instance of each
  face of a system equal under its cofibration (`SysFaces.v`).
  Landed 2026-11-01, with the faces' unifier lemmas stated once for
  the interval (`CartesianInterval/FaceSystems.v`).
- (r2) Inversion of the normal-form relation by the head of the normal
  form (`NfOfInv.v`), and its closure under conversion of the context
  (`NfOfCtx.v`), which the open terms of two Glue types need.
  Landed 2026-11-01, a system's context converted only at its faces
  (`faces_sub`, `nfsys_of_binder`).
- (r3) Uniqueness of terms and types related to one normal form
  (`NfOfUnique.v`).
  Landed 2026-11-01: unique, Glue types included, their parts equal
  at the faces and so under the cofibration (`nf_of_unique_all`).
- (r4) The decision of judgmental equality of terms and of types under
  no cofibration hypotheses, from soundness, completeness and
  uniqueness (`Decision.v`); and this note.
