# Decisions, 2026-10-19 to 2026-11-20 (archive)

This file is frozen. It holds every entry of `decisions.md` up to
2026-11-20, unchanged, newest first: the decisions sessions made under
the reversible-decision rule, and the owner's decisions and requests as
other sessions relayed them. Do not read it whole and do not add to it.
New entries go in [decisions.md](decisions.md), which says what is
still open.

Use it to look up one entry. A file header, plan, script or map note
that cites "decisions.md" with a date up to 2026-11-20 means the entry
of that date here:

```bash
grep -n '^- 2026-11-16' docs/process/decisions-archive.md
```

Entries revise one another, so an entry is not the current rule: the
rule in force is in the standard, process file or plan that the entry
changed. An entry is the record of why. Where an entry up to
2026-10-23 cites a design question, finding or plan "above" or
"below", it means the backlog of its date, which
`git log -- docs/process/backlog.md` keeps.

- 2026-11-20: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the route of part (u5b) of
  `../plans/d4-d5-cons.md`, the image of D5's `UA l` in C5, whose
  `Equiv` has fibres and contractibility by Swan identity types.
  Options: (a) the plan's, a retraction between C5's equivalences and
  their translation, contractibility moved along it; (b) maps both ways
  between C5's `is_equiv` and its translation, with no round trip
  between them, and the extension of a partial proof of contractibility
  by identity types, so that `UaEquivSigLeft.v`'s line of pairs, its
  proof of `is_equiv` mapped to identity types, is corrected at its
  ends as part (u4) corrected its own. Chosen: (b). Why: (a)'s round
  trip on the proof of `is_equiv` needs a path between two proofs of
  it, that is, that it is a proposition, which (u4) avoided by
  extension; (b) needs that only of single elements of identity and
  path types (`UaIdRound.v`'s `id_round` and its converse), and reuses
  `contr_extend` and (u4)'s technique. Reversing it costs the parts
  after (u5b2); it stops being cheap once (u5b5) lands. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-11-20: owner decision, relayed by another session: what D4's
  and D5's Cons under their axioms must prove, and a new map state,
  `relative`, for them. It adds to the route of 2026-11-16 and
  2026-11-18 and changes no order of work. Write `Cons Γ` for
  `Consistent (fun t A => inhabited ([Γ |-[de] t : A])) tEmpty`, over
  D5's declarative judgments.
  1. A new context `ua_axioms n`: a context of D5 assuming `UA l` for
     each `l ≤ n`, with `LibLogRel/UnivalenceAxioms.v`'s `UA`, and no
     other variable.
  2. T1, a certificate, in a new D5 module of
     `Certificates/ConsDependent.v`, of type `Cons (ua_axioms n)`,
     binding `n : nat` and nothing else; by the translation into C5,
     using C5's `consistency_empty`.
  3. T2, a closed theorem: for every `n`,
     `Cons (lem_axioms (S n)) -> Cons (axioms n)`, with no other
     hypothesis; by substituting, for each `Resize l`, the lemma
     `LEM (S l) → Resize l` applied to the `LEM (S l)` variable, then
     D5's substitution theorem. `Cons (lem_axioms n)` rests on
     Voevodsky's simplicial-set model, on paper, in ZFC with
     inaccessible cardinals; Loquat states it only as T2's hypothesis,
     never as an `Axiom`, an `Admitted` or a theorem.
  4. A new map state, `relative`, defined in the map's preamble as:
     proved without axioms and audited, but only relative to a
     hypothesis that the cell names and that rests on a model outside
     Loquat. `scripts/check_map.py` treats `relative` like `present`
     in three places: the audit list `audit/cells.txt`, the certificate
     checks, and the rank used by the D4/D5-against-D3 comparison.
     Selection treats a `relative` cell as done; `present` keeps its
     meaning, which is unconditional.
  5. D5's Cons cell becomes `relative` when the audit prints T1, T2,
     and certificates of D5's consistency and canonicity in the empty
     context, as D3's are; its text then reads "consistency,
     canonicity, in the empty context; consistency under univalence;
     under resizing, relative to univalence with excluded middle".
     Until then it stays `partial`.
  6. None of these moves a cell to `relative` or `present`: a record
     in the empty context alone; a context with fewer axioms than item
     1's; a hypothesis added to T1 or T2; a `NonDegenerate` or
     `Canonical` record in a context of axioms.
  7. D4's Cons cell becomes `relative` on the same two statements,
     over D4's judgments and contexts; the hypothesis of D4's T2 stays
     D5's `Cons (lem_axioms (S n))`, since D4 cannot state excluded
     middle.
  8. Function extensionality (decision of 2026-11-16, item 5) is the
     closed theorem `Cons (funext_axioms n)`; the features table cites
     it; D5's cell does not wait on it.
  9. The plan decides how to build the translation and each proof.
  10. Unchanged: the route of 2026-11-16 and 2026-11-18, and the order
      of work.
  The map's D4 and D5 notes, at their 15-line limit, cite this entry.
  Checked against the repository when recorded: `UA`, `axioms`,
  `lem_axioms`, `funext_axioms` and C5's `consistency_empty` exist;
  `ua_axioms` is new.
- 2026-11-20: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the lists of uses at which D5-Lvl's judgments
  with a local context hold (part (l3b) of `../plans/d5-levels.md`).
  The judgments with no local context (part (l3a)) hold at every list
  of uses that fits the signature and covers the judgment. Taken over
  unchanged, a rule whose premise mentions constants its conclusion
  does not (application's domain, conversion's middle type) cannot use
  its premise at a list covering only the conclusion: that would need
  the instance strengthened past declarations no term uses, which D5
  has not. Options: (a) every covering fitting list, with that
  strengthening proved first; (b) some covering fitting list, with the
  instance weakened along an inclusion of lists, for which D5's
  weakening would be applied to declarations inserted between others;
  (c) some covering fitting list such that the instance holds at every
  fitting list containing it. Chosen: (c). Why: two premises meet at
  the union of their lists, which fits when both do, so the rules need
  no weakening or strengthening of the instance; (a) and (b) each need
  a lemma about D5-Sig's elaboration that no part plans; and (c)
  follows from (l3a)'s judgments for closed terms, so l3a's rule of a
  constant carries over to every context. What it gives up: the
  instance is claimed only at lists containing one chosen list, not at
  every covering one, so a cell transported from D5-Sig holds at those
  instances. Reversing it costs `Levels/LevelCtxJudgments.v`'s
  definitions and the proofs of its rules, and the parts after (l3b)
  that build on them; it stops being cheap once (l3c) or (l4) uses the
  judgments. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-20: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the route of part (u4) of
  `../plans/d4-d5-cons.md`, the contractibility of
  `Σ (X : U l), Equiv (El b) (El X)` in C5. Options: (a) the plan's
  first, that `Equiv A X` is a retract of `Equiv X A` by inverse
  equivalences, from Corollary 10 (`glue_sig_contr_typed`); (b) its
  second, Corollary 10's construction redone with the Glue type's base
  on the other side; (c) the contraction to `(X, e)` as `ua`'s line
  (`UaTyping.v`) paired with the line of equivalences whose function is
  `b ↦ glue [(i = 0) ↦ b, (i = 1) ↦ e b] (e b)`, its proof of
  `isEquiv` the coercion from `i = 0` of the identity's, corrected at
  `(i = 0) ∨ (i = 1)` to the identity's and `e`'s by extending a
  partial proof of contractibility from a total one (that
  contractibility is a proposition, in the form of Lemma 5's
  extension). Chosen: (c). Why: (a) needs inverse equivalences, the
  inverse of the inverse path equal to the given equivalence, and a
  path over that path between proofs of `isEquiv`, which needs (c)'s
  extension anyway; (b) needs the inverse of a partial equivalence
  restricted judgmentally to the given one on its face; (c) needs only
  the extension, one coercion and `ua`'s present line, and does not use
  Corollary 10. Reversing it costs the three files of (u4)'s parts;
  it stops being cheap once part (u5) builds on (u4)'s statement's
  proof term. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-19: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the technique of part (m3) of
  `../plans/d5-lem.md`, the code of unit equivalent to a proposition
  with an element. Options for where: (a) over D5's generic typing
  interface, as part (m2)'s `ExcludedMiddleEmpty.v` is; (b) at the
  declarative instance `de`, as `ExamplesFunext.v` is. Options for the
  fibre's contraction: (c) the plan's route, that an identity type of a
  proposition is a proposition (HoTT book, Lemma 3.11.10 through Lemma
  3.3.4); (d) the centre `(tt, g(x)⁻¹·g(y))` from Lemma 3.3.4's proof,
  so that J's case at `refl` needs only `g(x)⁻¹·g(x) = refl`. Chosen:
  (b) and (d). Why: the generic interface has no reflexivity of term
  conversion, which converting identity types needs, so (a) needs a new
  class field or section hypothesis; (d) needs three J terms against
  (c)'s path algebra (concatenation, inverses, transport) for a lemma
  nothing else uses. Reversing (b) costs restating the three files'
  typing over the interface once it has term reflexivity, and (m4),
  which instantiates (m2) at `de`, stays at `de` meanwhile; reversing
  (d) costs one file of path algebra. Both stop being cheap once
  `LEM l -> Resize l` ((m4)) builds on them. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-19: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`), revising the two entries below on the route of
  C5's `Consistent` (`../plans/c5-cons.md`). Finding: route (a), names
  removed and then normal forms with no free name, has a gap. A stuck
  composition at a line of decodings of a neutral code
  (`Evaluation.v`'s `vcom_el`) is read with no test of its base, and
  its code lies under the composition's direction, so it may name that
  direction even when the closed term names nothing; with a canonical
  base, such a composition is a closed neutral that no part of (c1) to
  (c5) excludes, and `tif` eliminates it into any type. Options: (a')
  keep normal forms, but drop the removal of names: every stuck
  composition that readback writes failed readback's own test (its
  base not canonical at its type, or an entry at a consistent clause
  of another head), and in the empty context the typing of the
  composition refutes the failure, the base and entries being
  canonical by induction and one head by non-degeneracy at the
  booleans, the natural numbers and sums; a neutral code is again a
  closed neutral; left are an invariant over the evaluator, about
  three batches by the size of (c3b), and the theorem, one; (b) the
  computability model of closed terms, tens of batches, as priced
  below. Chosen: (a'), whose typing side, the uncertain half, landed
  with this entry (`ConsistencyClosed.v`'s `closed_ne_none`). It
  makes the files of (c1) to (c3) unused; they stay until the route's
  last part, which deletes them. Reversing it costs the files of
  parts (w1) to (w3); it stops being cheap once (w2), the invariant
  over the evaluator, lands. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-19: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the form and route of D5's lemma that excluded
  middle implies resizing (owner request of 2026-11-16 on the lemma),
  planned in `../plans/d5-lem.md`. (1) Where `LEM l` lives. Options:
  (a) D5's own file, `MLTTTarget/ExcludedMiddle.v`, at D5's terms;
  (b) `LibLogRel`, generic over the terms, as `FunextAxiom.v` is.
  Chosen: (a): `LEM l` needs binary sums and the empty type, and D5 is
  the one system of the ladder with sums, so no second user exists
  ("Extract at the second user"). (2) The context. Options: (a)
  `lem_axioms n`, univalence and excluded middle at each level, as
  `axioms n` holds univalence and resizing; (b) excluded middle alone,
  as `funext_axioms n` holds function extensionality alone. Chosen:
  (a), the request's item 2 ("a context can assume univalence and
  excluded middle without resizing"). (3) The lemma's form. `Resize l`
  resizes the propositions of `U (S l)` to `U l`, and `LEM l` speaks
  only of codes of `U l`, so the lemma is stated as a closed term of
  `LEM (S l) → Resize l`; options for its proof: (a) by cases on
  excluded middle, a proposition with an element equivalent to unit and
  one with a refutation to the empty type; (b) through the type of
  propositions equivalent to the booleans, as de Jong and Escardó's
  Proposition 2.7 (i) (the owner's citation, not checked here). Chosen:
  (a), which needs no type of propositions and no univalence. Reversing
  any of the three costs `ExcludedMiddle.v` and the plan's later files,
  nothing outside them; it stops being cheap once a theorem of Quince
  checks against `lem_axioms n`. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-19: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`), at the checkpoint of `../plans/c5-cons.md`:
  whether C5's `Consistent` keeps route (a) of the entry below (names
  removed, then normal forms with no free name) or turns to (b), a
  computability model of closed terms with no free name. (c3a) and
  (c3b), the evaluator's invariant below a bound, took six batches,
  the checkpoint's budget for (c3) and (c4) together. Options: (a)
  keep the route: left are (c3c), a corollary of `ConsistencyEval.v`'s
  `nb_all` at `k = 0` and `norm`'s definition, about one batch; (c4),
  what readback writes for a neutral, one more induction over
  readback's cases with the stuck compositions' readings, about two
  batches by the size of (c3b4); and (c5), about one; (b) a fundamental
  lemma over every rule of C5, Glue, the universes and the
  compositions included, which C5's gluing for Norm took dozens of
  batches to do for its own model. Chosen: (a); four batches
  left against tens, and (c3) is not reused by (b). Reversing it
  costs the files of (c3) and (c4), all `Consistency*.v`, and nothing
  outside them; the plan's checkpoint prices (b) again if (c3c) and
  (c4) take more than three batches. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-19: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the route of C5's `Consistent`, part (b) of its
  Cons. The backlog's sketch (a closed term of the empty type related
  by `nf_of` to a normal form there, a neutral needing a variable at
  its head) fails: C5's names are not scoped by a context, so a
  composition over a cofibration naming them is a closed neutral at the
  booleans, and `tif` eliminates it into any type. Options: (a) remove
  the names first, by substituting `0` for each (a closed term of the
  empty type stays one), then show that normalization at a term with
  no free name writes a normal form with none, and that readback writes
  a closed neutral only where a name or a variable is, so none is left;
  (b) a computability model of closed terms with no free name, with
  the empty type empty, by a fundamental lemma over all of C5's rules.
  Chosen: (a). Why: it reuses C5's normalization, present, and its
  new invariants are over one evaluator, where (b) would restate a
  fundamental lemma over every former, Glue and the universes
  included. Reversing it costs the parts of `../plans/c5-cons.md`
  landed by then, all in their own files; it stops being cheap once
  (c3), the invariant over the evaluator, lands, and the plan's
  checkpoint reopens the choice if (c3) and (c4) exceed six batches.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-19: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`), found in part (n5d5e5) of
  `../plans/c5-norm.md`. The gluing's rules of identity types
  (`gsem_T_idpair`, `gsem_T_idJ`) take the endpoints' gluing, and the
  fundamental lemma must supply it from an induction hypothesis.
  `T_idpair` has the identity type's well-formedness as a premise;
  `T_idJ` had no premise giving its left endpoint. Options: (a) give
  `T_idJ` the premise `wf_ty phi Gamma (TId A a0 a1)`, implied by its
  scrutinee's typing (`Presupposition.v`), so that one clause of the
  fundamental lemma's motive at identity types serves both rules;
  (b) read the endpoints' gluing from the scrutinee's gluing at the
  identity type, which gives them only at terms whose conversion to
  the endpoints would need injectivity of the identity type former in
  the declarative judgments, not yet available; (c) a motive for type
  equality carrying the right side's gluing, so that a term's motive
  can carry its type's, a fundamental lemma over every equation rule.
  Chosen: (a), the smallest; the rule derives the same judgments, and
  no headline statement changes. Reversing it costs the premise's
  arguments at `T_idJ`'s uses in eight files and the fundamental
  lemma's case; it stops being cheap once C5's Cons or a translation
  into C5 builds `T_idJ` derivations. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-11-19: owner decision, relayed by another session, on C5's
  remaining Norm and Cons, and a third version for (p4). It adds a
  consideration to (p4) under item 5 of the mechanism decision of
  2026-11-19 below (`6bd254ed`).
  1. C5's Norm, then Cons, as decided. Norm finishes by copy and edit,
     as decided on 2026-11-16 (`../plans/c5-norm.md`). The exemption
     gap: C5's `FaceNormalization.v`, which C4's audit line for Norm
     needs, does not match the exemption that Norm's copies have from
     the no-copy check (`Nbe`, `Eval`, `Gluing`, `Soundness.v`); the
     batch that copies it adds it to that exemption, for C5 only. Cons
     follows Norm and needs no copy: `NonDegenerate` comes through
     `LibCubical/ConsistencyRow.v`, and `Consistent` is new. (p4) stays
     after C5's Norm.
  2. (p4)'s first deliverable builds a third version beside (i) classes
     and (ii) per-former module types: (iii) one syntax indexed by a
     feature record. Each optional former's constructors and rules are
     guarded by its feature, and every lemma is proved once for all
     feature sets; each product is a feature set whose audited names
     are defined at it. Budget: two more batches, ten in all.
  3. (iii) goes as far as (i) and (ii), then through sums. The stop
     criterion does not apply to (iii): adding sums edits its shared
     files by construction, so the criterion on edited files has
     nothing to measure there. Its note counts those edits, the guard
     form chosen (boolean equations or `SProp`), the lines spent on
     guards, the cost of the product that is not a prefix, and the
     measures of item 3 of the mechanism decision.
  4. (p4) continues in (i) or (ii) by its tie rule; (iii) is evidence
     for (p5).
  5. Unchanged: the flags fallback, the no-copy rule, the mechanism
     decision of 2026-11-19, and the order of work.
- 2026-11-19: owner decision, relayed by another session, answering
  the question of 2026-11-18 below ("asked of the owner") on renaming
  both files of a frozen identical pair.
  1. The open defect: option (c). D2's and D2-W's folded files keep
     their present names: `LogicalRelation/Introductions/Sigma.v`,
     `Validity/Introductions/Sigma.v`, `LogicalRelation/Transitivity.v`,
     `LogicalRelation/Inversion.v`, and also `Validity/Escape.v`, which
     holds irrelevance, the validity tactic and the validity of
     variables beside escape. Their headers already say what they hold,
     and no rename batch runs. The defect "files that (p6) folds have
     grown past their names" in `../system-map.md` is closed and its
     backlog line removed. Not a rename: with the folds stopped on
     2026-11-19 no new case arises, D2 and D2-W are finished rows, and
     a rename would touch about 86 lines of `audit/Dependent.v`, both
     ledgers and both exception lists for no change in content.
  2. The standing rule for any later rename: option (a), narrowed. A
     batch may rename both files of a pair in
     `scripts/duplicate-exceptions-other.txt`, and edit that pair's
     line in place in both lists, with no further owner decision, when
     three conditions hold: git shows each file as a rename
     (`git show -M --name-status`, status `R`); every line added to the
     frozen list replaces a removed line for those two files; and the
     commit message names the old and new paths. Any other added line
     still needs an owner decision. The rule is stated once, where the
     freeze is described (`../standards/systems-and-layers.md`). A
     rename is done only when a batch has its own reason to touch the
     files, not as a batch of its own.
  3. Unchanged: the freeze; the stop of the folds of 2026-11-19, so no
     file is folded into one named for both; the no-upkeep rule; the
     order of work.
- 2026-11-19: owner decision, relayed by another session, on which
  mechanism new library code uses, and on the D-ladder's copies. The
  mechanism is decided once, at part (p5) of
  `../plans/cubical-reuse.md`; until then no file changes mechanism.
  It revises: the entry of 2026-11-16 correcting item B (`bba2f510`),
  which stands and gains the measures of item 3, its "(p4) decides it
  on evidence" read with its own "the owner may overturn the choice at
  (p5)": (p4) reports and continues, and the owner adopts the
  convention at (p5); the owner's note of 2026-11-16 on the (p6)
  deduplication pattern, which stands except its sentence "if module
  types are adopted, each class becomes a module type and each
  instance a row", which item 4 replaces; the two rules recorded for
  (p5) in the plan, which still wait for (p5), item 4 extending the
  second rule's clause on existing `LibCubical` module types to
  `LibLogRel`; and the sentence of `../plans/d5-families.md` that
  counts what (p6) has made generic, which item 6 replaces.
  1. No file changes mechanism before (p5). Until (p5), no file under
     `theories/` changes mechanism: no section or class file becomes a
     functor over module types, or the reverse, and neither library
     gains a mechanism it does not hold today. The files of (p4) are
     the exception. Work inside one mechanism goes on, including the
     property classes of the (p6) note. A file that would need the
     other mechanism takes a `waits on` or `boundary:` line. (p6) item
     1 stays stopped.
  2. At (p5), one convention. The owner adopts one convention for new
     library code, in `LibLogRel`, `LibCubical` and any later library.
     Whether it is one mechanism, or differs by what is shared, is
     decided then on the evidence of (p4) and of item 7.
  3. (p4)'s note adds four measures for each version: (a) for the
     statements an audit file names under a product's path, how the
     version supplies them and the lines that takes; (b) where each row
     or instance had to be placed in the build order, and each edit the
     order forced; (c) where a field that belongs to no single former
     was declared; (d) the `.vo` size of the pilot's files, and any
     build that failed or fell back to fewer jobs. No dedicated timing
     builds.
  4. No conversion for uniformity. No existing file is converted for
     uniformity. After (p5), a file is converted when a batch touches
     it for another reason, in both libraries, unless the owner decides
     a conversion at (p5) on a stated cost.
  5. When the choice reopens. After (p5), a plan or note proposes a
     different convention only on one of two grounds: a build that
     fails or cannot complete under the adopted convention; or the same
     statements built both ways, differing by more than a quarter in
     hand-written non-blank lines. Before (p5), a new consideration is
     added to (p4)'s measures instead.
  6. The D-ladder at (i7). In `../plans/d5-families.md`, (i7)'s
     planning pass lists the D5 files that D5-Ind's assembly needs. It
     converts those whose statements a system owns and whose proofs
     only apply lemmas, by the convention (p5) adopts, converting D3's
     copies in the same batches. Files that case on D5's syntax or
     derivations get per-former cases and a dispatcher in each system.
  7. The experiment "Generic files on the D-ladder" gives (p5)
     evidence from `LibLogRel`'s side, since (p4) measures only the
     cubical libraries. Scope: two batches, on scratch copies outside
     the repository, as (p1) was run, before (p5), in the refactoring
     slot. The files: D3's and D5's `Validity/Introductions/Nat.v`,
     `Validity/Introductions/Empty.v`,
     `LogicalRelation/Introductions/Pi.v` and
     `Algorithmic/DeepNormalisation.v`. The method: make the first
     three functors over module types that state each field once, per
     former; try the fourth by class dispatch over one eliminator per
     system. The measures: fields and how often each is repeated;
     hand-written lines; compile attempts; `Print Assumptions` on the
     audited names; whether `scripts/check_standards.py` flags the new
     rows as near-copies; the four measures of item 3. The note goes
     under `../experiments/`. No file under `theories/` changes.
  Unchanged: route (b) for the files it covers; the no-copy rule;
  (p4)'s comparison, budget, stop criteria and tie rule; no folds; no
  flags; D5 unchanged; the order of work.
- 2026-11-19: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`), refining the entry below on the η-expanded
  ι-reduct, found in part (i6d3b1) of `../plans/d5-families.md`.
  Options for the reduct's induction hypotheses: (a) computed from the
  η-expanded arguments, as that entry's `iota_rhs` at them gives, so
  an infinitary hypothesis at a point is the eliminator at a β-redex,
  the expansion applied there, which needs the eliminator's reduction
  rules to meet the eliminator's relation at the argument applied;
  (b) computed from the arguments as given (`Families/IotaEta.v`'s
  `iota_eta`), so it is the eliminator at the argument applied there.
  Chosen: (b); the redex stays only in the hypothesis's type, met by β
  on one side (`LibLogRel`'s `lam_beta_wk_prop`). Both are convertible
  to `iota_rhs` by Π's η-rule. Reversing it costs `iota_eta` and
  `Families/LogRelElimIH.v`'s infinitary case; it stops being cheap
  once (i7)'s reduction builds on it. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-19: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): how D5-Ind's eliminator meets a constructor's
  infinitary recursive arguments, found planning part (i6d3) of
  `../plans/d5-families.md`. The ι-reduct applies the branch to the
  constructor's arguments, and the branch is related at its Π-type,
  so each infinitary recursive argument must be related at its own
  Π-type, the domain into the family; D5's Π relation (`LibLogRel`'s
  `PiRedTmEq`) asks a weak-head normal form that is an abstraction or
  a neutral, while the family's case (`Families/LogRelIndTm.v`) gives
  only the argument's applications related, and no law of the relation
  recovers the rest before normalization. Options: (a) add to the
  case's constructor clause the argument's normal form and its
  function predicate, a third mutual relation whose abstraction case
  relates bodies, which every law of the case (`LogRelInd*.v`,
  `LogRelDeclCon*.v`) then handles; (b) η-expand the infinitary
  arguments in the eliminator's ι-reduct: `Elim` at `Con d k ps' xs`
  reduces to `iota_rhs` at the arguments with each infinitary one `y`
  replaced by `λ A. y⟨↑⟩ 0`, whose Π relation follows from its
  applications by the λ rule D5 already proves (`LibLogRel`'s
  `ValidityIntroLambdaProp.v`, hypothesis `tm_lam`). Chosen: (b). The
  declarative ι-rule of `Families/Rules.v` stays the textbook one; the
  η-expanded reduct is convertible to it by Π's η-rule, which D5 has,
  so only the assembly's reduction (part (i7)) takes the new form, and
  no landed file changes. Reversing it costs (a) and the files of
  (i6d3); it stops being cheap once (i7)'s reduction and its Dec build
  on it. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-19: owner decision, relayed by another session, to Loquat
  and to another repository alike: write things so that a change
  elsewhere does not require editing them. The owner's words: "I'm
  noticing a lot of effort spent on trivial bookkeeping updates and I'd
  like to encourage favoring ways of writing things that do not require
  maintenance as other parts of the codebase change." The evidence: in
  Loquat, 197 of 487 file edits since 2026-11-18 12:00 (40%) changed
  four lines or fewer, among them 59 source-ledger rows, 42
  exception-list lines (with hand-kept group counts) and 21 `LibLogRel`
  headers naming the files that re-export them; the Coherence batch
  `fe037451` existed only to fix such headers.
  1. The rule, standing from the next batch. A file states facts about
     itself, not about other files: a header says what the file proves,
     where its content comes from (source and license) and its layer,
     and not which files import or re-export it, which file it was
     folded from beyond provenance, where else the same content lives,
     or which check reads it. A derivable fact (who imports a file,
     counts of entries, lines or theorems, lists of paths the tree
     determines) is computed by a script, not written by hand; a check
     that needs such a list derives it, and a human who needs one has a
     script print it. No counts in hand-kept lists or headings (an
     exception-list group's "(4)"); if a count matters, a script
     reports it. Reviews do not raise a defect for a stale derivable
     reference: they delete it in the batch at hand, and a review whose
     only such finding that was counts as empty.
  2. Existing references are removed when touched, with no sweep: a
     batch that edits a file removes that file's derivable
     cross-references and hand-kept counts; no batch is spent on a
     sweep.
  3. The source ledger is to be generated, or checked, from the files'
     headers, each header the single source of its file's provenance
     (source, pinned commit, license and kind), by a script in
     `make verify`, so that a rename, fold or move costs no ledger
     edit. Planned and trialled first in a scratch copy (can every row
     be read from, or moved into, its header; which rows carry what no
     header can hold); landed if mechanical, otherwise what does not
     fit goes to the backlog and to the owner. The ledger loses no
     row's licensing content. The trial takes one or two batches when a
     session judges.
  4. Not changed: the licensing rule, the audit, the checks'
     strictness and the order of work.
  Recorded in `../standards/file-layout.md` (headers),
  [reviewing.md](reviewing.md) and [review-checklist.md](review-checklist.md).
  Where it meets an earlier rule: `reviewing.md`'s "A review changes no
  `.v` file" now has the exception this decision makes, the deletion of
  a stale derivable reference.
- 2026-11-19: owner decision, relayed by another session: stop the
  file folds of (p6) item 1, the D-ladder's deduplication
  (`../plans/cubical-reuse.md`). Why: the recent folds lower the count
  of identical pairs without removing any copy; `cf64f1aa` merged
  `Checker/ConvDecisionClosed.v` into `Checker/Decidability.v` in D3
  and in D5, and the two `Decidability.v` files are still the same 140
  lines, differing only in headers and in importing each system's
  syntax, so the count went from 128 to 127 because two pairs became
  one, the 43 lines saved being headers and import blocks, while the
  folds took a third of the batches. What stops: any further fold that
  merges one file of a pair into another file of a pair within each
  system; nothing is reverted, and the remaining pairs stay in the
  exception lists with their reasons. The refactoring slot: (p6) has
  no item that can be started (item 2 waits on (p5)), so by
  `selecting-work.md` the slot passes to "Restated features", which
  continues. Next: the owner has asked for a study of a different
  approach to the D-ladder's duplication (shared files generic over
  each system's syntax, or copies produced mechanically from one source
  with a check that they match); nothing is asked of a session until a
  request follows. The session that received it dropped its batch in
  progress, a fold of `TypingProperties/WeakeningCasesUniv.v` into
  `WeakeningCases.v` in D3 and D5, uncommitted.
- 2026-11-18: asked of the owner: may a batch rename both files of a
  frozen identical pair? The review of D2 of 2026-11-18 records a
  defect (`../system-map.md`, "Coherence defects"): D2's and D2-W's
  files that (p6) folds have grown past their names
  (`LogicalRelation/Introductions/Sigma.v` holds the natural numbers,
  the empty type and application before Σ, and three others alike).
  Its fix renames both files of each identical pair, so the pair's line
  in `scripts/duplicate-exceptions.txt` names new paths, which
  `scripts/duplicate-exceptions-other.txt`, frozen on 2026-11-13, does
  not hold; that list's entry asks for an owner decision for "a new
  line for such a pair". The same question stops (p6) from folding two
  identical files into one named for both (D2's `TypingProperties/`
  `Substitution.v` and `TypeConstructors.v`, both from LogRel-Coq's
  one `LogRelConsequences.v`), so (p6)'s folds in D2 and D2-W keep a
  host's name or stop. Options: (a) a rename that keeps both files of a
  pair identical and adds no pair edits the frozen line in place, the
  commit naming the old and new paths; (b) every such rename waits on
  its own owner decision; (c) folded files keep their names, their
  headers naming what they hold, and the defect is closed as such.
  Recommendation: (a), since the freeze is meant to stop new copies,
  and a renamed pair is the same copy under a name that finds it.
- 2026-11-18: owner decisions, relayed by another session, after a
  review of Loquat's status checked against the repository at
  `1c483755`. They change the order of some work and add three
  batches; everything not named stands.
  1. D4's and D5's consistency through C5 no longer waits on C5's Dec.
     A consistency transfer needs C5's consistency at the empty type, a
     translation that preserves typing, and univalence inhabited in
     C5; it needs no decider. So C5's Cons includes `Consistent`, not
     only non-degeneracy. This revises the route of the owner's
     decision of 2026-11-16 on D4's and D5's Cons and of the entry of
     2026-11-17 on the family's infinitary arguments, item 1 ("these
     cells wait on C5's Norm, Dec and Cons"): they wait on C5's Norm
     and Cons, then on the translation. The owner asked for those
     entries' wording to change; this file being append-only, this
     entry revises them instead, and the backlog line on D4's and D5's
     Cons is reworded.
  2. The features slot after part (i6) of `../plans/d5-families.md`
     takes, in order: (a) the lemma `LEM l -> Resize l` in D5 (the
     owner's request of 2026-11-16 on that lemma), which now has a
     slot; (b) D5's levels, parts (l1) to (l4) of
     `../plans/d5-levels.md`; (c) part (i7), the families' assembly,
     planned again when (i6) lands, as the plan says. This overturns
     the decision of 2026-11-17 under the reversible-decision rule on
     when D5-Lvl is built (option (c), once item 9 is done).
  3. An experiment after C5's Norm lands: univalence in C5, two
     batches under the rules for experiments, trying to type `ua` in
     C5 to price the least-known step of the consistency route; its
     outcome and estimated cost recorded under `../experiments/`. It
     takes the experiments slot; (p4) of `../plans/cubical-reuse.md`
     still follows C5's Norm.
  4. One coherence batch, at the next coherence opportunity: the open
     D2 and D2-W defect (an unused import in
     `LogicalRelation/Definition/Helper.v`), which `8cbf126f` had
     already fixed when this arrived; the map's "Features and their
     libraries" table, whose row "Consistency certificates" still says
     "the present Cons cells of sections 1 and 2" and which has no row
     for `LibCert/Normalizing.v`; C2's row, which says "so that
     univalence holds as a theorem" though no univalence theorem
     exists in C2, C4 or C5, to say what C2 has (Glue types and
     example equivalences); and D5-Sig's Cons, `absent` with the
     reason "an axiom may be inconsistent" though the legend defines
     `absent` as not started, made `n/a` with that reason or restated
     as relative consistency for axiom-free signatures, as the batch
     judges. Recorded in the map's "Coherence defects".
  5. One scratch test: whether the deciders compute. `TypeDeciders`
     (`LibCert/TypeDeciders.v`) and C4's `fuel_search`
     (`CartesianUniverses/Fuel.v`) are marked as computing, yet
     `DeepNormInduction` is closed with `Qed` in D1 to D3 and
     `fuel_search` is fed `nbe_norm`, closed with `Qed`. Test in a
     scratch file whether C4's `tm_eq_dec` and D3's deciders reduce on
     a tiny input; record the result in the backlog or under
     `../experiments/`; correct the "computes" comments and the map's
     Dec notes if they do not. Making them compute is not asked yet.
  6. Unchanged: the (p6) reuse slot; the review rules; (p4) after C5's
     Norm; the scope of 2026-11-16 (checking Quince's terms, and any
     exporter or translator, stay outside Loquat; no MetaRocq probe).
  7. The library-index request of 2026-11-16 (a statement index, a
     restatement warning, (p4)'s measures) is treated as replaced by
     the build-order note that landed as `90bcb28c`; nothing more is
     asked of it.
- 2026-11-18: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): D5-Sig's Cons, which item 4 of the owner's
  decisions of 2026-11-18 left to the batch's judgment. Options: (a)
  `n/a`, with the reason the notes gave for `absent` (an axiom may be
  inconsistent, so consistency belongs to a signature, not to D5-Sig);
  (b) a theorem of relative consistency for axiom-free signatures,
  from D5's through the elaboration. Chosen: (a). Why: it makes the
  map say what the files have at no cost in proofs, (b) needing new
  theorems and a certificate that no decision waits on; and `n/a` is
  cheaper to undo. Reversing it costs one batch proving (b) and
  turning the cell `present`, at any time. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-18: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the route of `idJ` at a pair in C5's gluing,
  part (n5d5e4c) of C5's Norm (`../plans/c5-norm.md`). At a glued
  substitution whose head reads a pair `(α, p)`, `idJ` evaluates
  `idJ_pair` with the pair's path as a variable (NbeIdJPair.v's
  `rcof_idJ_pair`), and `idJ_pair` is typed only where that path is
  constant under `α`, which no judgment over every glued substitution
  states, as the entry of 2026-11-14 found for the completeness model.
  Options: (a) guarded gluing judgments: GluingSemantic.v's judgments at
  a context `P :: Γ` over glued substitutions whose head equals a given
  term where a given cofibration holds, in the terms under its instance
  (`T_idpair`'s premise) and in the model by NbeSemGuard.v's `cguard`,
  with the rules `idJ_pair` uses restated over them and `idJ_under`'s
  typing read off them, as the completeness model's guarded judgments
  are; (b) the same gluing shown only at the one substitution consing
  the read path and its extensions by dimensions, from the Kan
  predicates of the gluing families of `A` and of the motive, with no
  new judgment but each rule's argument restated without its
  generality; (c) GluingSemantic.v's judgments and rules made generic
  over a class of glued substitutions closed under later stages,
  dimension binders and cofibrations, the present rules its instances,
  which rewrites every rule file of the gluing. Chosen (a): each guarded
  gluing rule reads its computations off the completeness model's
  guarded rule of the same former, which (b) would also need, and it
  touches no existing file, which (c) does. Reversing it costs the
  guarded gluing files only; it stops being cheap once `gsem_T_idJ` and
  the fundamental lemma build on them. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-17: when and where D5's variant with universe-polymorphic
  declarations (D5-Lvl), planned by the verdict of the experiment on
  level variables (`../experiments/level-variables.md`), is built.
  Options for when: (a) at once, in the experiments slot the
  experiment held; (b) in the features slot, beside items 5, 7, 8 and
  9 of the owner's decision of 2026-11-16; (c) once item 9 is done, as
  the list's other work is. Chosen: (c). The owner's decision of
  2026-11-17 asked for the experiment and said no feature is asked
  yet, and the features slot is the owner's list; (c) adds nothing to
  it and leaves the order to the owner, who may move the variant
  earlier. Where: `theories/MLTTTarget/Levels/`, beside D5-Sig's
  `Signature/` and the families' `Families/`, over which it is built.
  The parts are in `../plans/d5-levels.md`. Reversing it costs editing
  that plan; it stops being cheap once its first part is built.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-17: how the family's case of D5-Ind meets its infinitary
  arguments' domain relations, found writing the irrelevance of part
  (i5b) of `../plans/d5-families.md`. The constructor case asked the
  domain relation at the constructor's arguments renamed into a weaker
  context, where nothing said they were related, so the assembly's
  irrelevance could not show two such relations agree there. Options:
  (a) take the relations' weakening as a hypothesis of every law,
  which D5's order of proofs gives only after irrelevance; (b) relate
  the arguments in every weaker context as well, as `LibLogRel`'s
  `SigRedTmEq` relates first projections. Chosen: (b), one field of
  `IndPropEq` in `Families/LogRelIndTm.v`; the laws then take their
  relations' agreement only at related prefixes shorter than the
  telescopes. Reversing it costs that field and its uses in
  `Families/LogRelIndIrr.v`, dearer once symmetry, transitivity and
  weakening build on it. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-11-17: the form of the family's case of the logical relation
  in D5-Ind (parts (i4a) to (i4c) of `../plans/d5-families.md`), found
  writing (i4c). The decision on its reuse (entry of 2026-11-17 below)
  chose D5's technique, but (i4a) and (i4b) had written the case over
  `LibLogRel`'s Type-valued packs (`LogRelPrelude`, `PolyRedPack`, the
  form D2's relations use), while D5's relation is in `Prop`, each case
  a record of data and the term relations of its components taken as
  arguments up to equivalence (`LogRelPreludeProp`, `LogRelPiProp`,
  `LogRelIdProp`, D5's `Definition/Def.v`), and the laws the plan's
  (i5) follows (`LibLogRel`'s `*CasesProp` files) are about that form.
  Options: (a) keep the packs, and give D5-Ind a Type-valued relation
  of its own at (i7), which reuses none of D5's laws; (b) rewrite the
  case in D5's form: the data `IndRedTy`, one Kripke relation per entry
  of the index telescope, of each constructor's arguments and of each
  infinitary domain, given as arguments (`TeleRel`, as `DomRel`), the
  premises the case asks of them as a record `IndRedAdequate` over a
  reducibility relation, and the term relation in `Prop`. Chosen: (b),
  in the batch that lands (i4c): it is what the decision below asked,
  and the experiment's model already had this form. Reversing it costs
  the three files `Families/LogRelTele.v`, `LogRelInd.v` and
  `LogRelIndTm.v`, 330 lines. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-17: how the experiment on level variables (the owner's
  decision below) is set up. Options for its small system: (a) a
  fragment of D5's terms, Π, ℕ, the universes, decoding and the codes
  of the universe, ℕ and Π, with level expressions in place of D5's
  numbers and a lift across a gap, whose instances are D5's own terms,
  on scratch files over the built D5; (b) a small dependent language of
  its own with numbered universes, and its own judgments; (c) all of
  D5's terms with level expressions from the start. Chosen: (a), with
  D5-Sig's signatures in its second part: its instances are D5's
  terms, so "Stab, Safe and Norm at an instance" is tested on D5's own
  theorems, as the question asks, which (b) would only imitate, and
  (c) adds forty constructors' cases that raise no question the
  fragment does not. Reversing it costs the experiment's scratch
  files, nothing in `theories/`; it stops being cheap once a feature
  is planned on the experiment's verdict. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-17: owner decision, relayed by another session: Quince's
  universe-polymorphic theorems are to be checked once each, by a
  variant of D5 whose declarations bind level variables ("C: level
  variables in Loquat", the owner's words). The first step is one
  experiment, under the rule for experiments; no feature is asked yet.
  It moves the backlog's line on universe polymorphism and level
  inference from reading to an experiment.
  1. Why: Coq-HoTT makes every definition universe polymorphic, and
     Quince builds on it. D5-Sig's declarations carry no level
     variables, so a checker over D5-Sig can check a theorem only as
     copies at chosen numbers. The owner chose the variant over
     checking one copy or several.
  2. What Rocq asks for (checked by the relaying side on Rocq 9.1.0 on
     2026-11-16): a constraint leaves the gap between two levels open
     (`Definition up@{u v | u <= v} (A : Type@{u}) : Type@{v} := A` is
     accepted); a product of types at `u` and `v` has sort
     `Type@{max(u,v)}`; a use of a constant names plain levels
     (`idT@{a}` is accepted, `idT@{max(a,b)}` is a syntax error). D5's
     `cLift` moves a code one level and `cProd` takes both parts at one
     level, so the variant needs level expressions with variables,
     successor and maximum, the constraints `<`, `<=` and `=`, and a
     lift across a gap.
  3. The route to test, by instantiation, as D5-Sig's judgments are
     D5's of the elaboration: a declaration binds level variables under
     constraints, and its judgment holds when, for every assignment of
     natural numbers that meets the constraints, its instance holds in
     D5-Sig. At an assignment, a lift across a gap is that many
     `cLift`s and a maximum is a number. D5, D5-Sig and `LibLogRel`
     stay unchanged.
  4. The question: does this route give the variant, and at what
     cost; whether Stab, Safe and Norm follow from D5-Sig's at an
     instance; what a sound checker takes, one that accepts only when
     every instance holds, which is all the bridge that would check
     Quince's terms needs; what a decider would need beyond it,
     complete reasoning on level constraints and conversion that does
     not depend on the value of a level.
  5. Outcomes: if the route works on a small system, the variant is
     planned as a feature over D5-Sig by this route; if it fails, record
     where. The other route draws `LibLogRel`'s levels from any
     well-founded order in place of `nat` (`HasSort`); it would reopen
     cells of D3, D4 and D5, so it is the owner's to decide, and is not
     to be started.
  6. Left out: polymorphic inductive families, since item 8 is still
     being built, and level inference.
  7. Order: it does not interrupt item 8
     (`../plans/d5-families.md`), and item 9 still follows item 8. The
     experiment takes the experiments slot of `selecting-work.md`
     (item 2 of its list), on the thread that is not building item 8.
  8. References, read by the relaying side as abstracts only, to check
     against the works before a header or the map cites them: Bezem,
     Coquand, Dybjer and Escardó, "Type Theory with Explicit Universe
     Polymorphism" (TYPES 2022, doi 10.4230/LIPIcs.TYPES.2022.13);
     Kovács, "Generalized Universe Hierarchies and First-Class Universe
     Levels" (arXiv 2103.00223), for the other route; MetaRocq pull
     request #704, which the backlog names, and Danielsson, Favier and
     Kubánek (POPL 2026), which `../product-line-review.md` names.
  The experiment is `../experiments/level-variables.md`, set up by the
  entry above.
- 2026-11-17: how D5's variant with inductive families (item 8 of the
  owner's decision of 2026-11-16, its schema (A) by the owner's
  decision of 2026-11-17 below) reuses D5, whose syntax and judgments
  are closed inductive types, and by which technique. Options: (a) a
  closed syntax and judgments of its own, D5's files restated with the
  family's cases added, each copy listed in
  `scripts/near-copy-pairs.txt` as waiting on the `LibLogRel` file the
  D-ladder's deduplication ((p6) of `../plans/cubical-reuse.md`) would
  make of it: a third copy of most of D5's 171 files, 138 of which
  already copy D3's; (b) the family as a feature first, generic over
  the terms and the judgments as `LibLogRel`'s files are (its schema,
  its rules, its case of the logical relation with that case's laws,
  and the validity of its rules), in `theories/MLTTTarget/Families/`,
  and the variant's assembly (its closed syntax and judgments, and the
  proofs that dispatch to the cases) after it, taking from `LibLogRel`
  what the deduplication has made generic by then and restating
  anything else only with a `waits on` line or a boundary; (c) an
  elaboration into D5, as D5-Sig's: D5 has no W-types, so a recursive
  family has no image with its ι-rule judgmental, and an elaborated
  family is not generative, the experiment's point against (B); (d)
  D5's syntax and judgments extended in place by the three forms over
  a signature, D5's theorems holding at the empty one: the least code,
  but the owner's decision of 2026-11-16 keeps D5 itself unchanged.
  Chosen: (b), with D5's technique, `LibLogRel`'s Kripke logical
  relation with neutral terms, the family a new case of it: the
  experiment found its obstacles in its own model of closed terms,
  which D5's relation does not share (its "Verdict"). The motive stays
  a term, as in the experiment, a function of the indices and the
  family's element into a universe `U l`, its type decoded by `El`, so
  that the syntax's substitution needs no arity from the signature;
  D5's codes give elimination into any type of a universe. The two
  parts the owner's decision places in the variant are proved in
  (b)'s validity part. Cost of (b): the variant's cells come only with
  the assembly, which waits on the files it needs being generic,
  where (a) would give them sooner at about the cost of D5's 26,000
  lines again. Reversing it costs the feature's files, which (a)'s
  copies could still instantiate. Plan:
  [`../plans/d5-families.md`](../plans/d5-families.md). Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-11-17: owner decision, relayed by another session, on item 8 of
  the owner's decision of 2026-11-16 below (inductive families, which
  the backlog's line of 2026-11-16 left waiting on the owner after the
  experiment "Inductive families on a small system" stopped
  inconclusive). The text, unchanged:
  D5's variant for inductive families takes (A), the schema of global
  declarations (a former `Ind d ps is`, constructors `Con d k ps xs`
  and an eliminator `Elim d ps P bs is t`, typed from each
  declaration). The owner's words: "Go with a".
  1. **On the evidence so far.** `docs/experiments/inductive-families.md`
     ended inconclusive at its budget, and its verdict offered this
     choice. The experiment is not revived, and (B) is not probed.
  2. **The two parts the verdict lists as not shown** are proved in
     D5's variant itself: the motive's and branches' meanings from
     their computed types, and the family's meaning at related
     parameters.
  3. **How the variant reuses D5,** whose syntax is closed, is settled
     by the batch that plans it, under your rules. Note especially the
     rule of `systems-and-layers.md` that no new system starts from a
     copy.
  4. **Item 9 follows** over items 7 and 8, as the 2026-11-16 decision
     says.
- 2026-11-17: the shape of the Norm column's record, part (c5) of
  `docs/plans/certificates.md` (item 5 of the owner request of
  2026-11-16 below). Options: (a) a record over closed terms, as the
  Cons records are, each open system restricting its theorem to the
  empty context; (b) a record over a judgment in a context, `Ty G t A`,
  a relation `Rel G t n A` and a predicate `normal G A n`, a closed
  system giving `unit` as its contexts; (c) two records, for closed and
  open terms. Chosen: (b). The request asks for one record, and most
  Norm cells of sections 6 and 7 and STLC_NbE's state normalisation in
  any context, which (a) would weaken; normality at a type covers the
  cubical rows, whose normal forms are read at a type's shape. Reversing
  it costs `LibCert/Normalizing.v` and the certificates written on it;
  it stops being cheap once parts (c5b) to (c5d) land. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-17: how `Certificates` gives D2-W's Cons certificate, found
  writing part (c3b) of `docs/plans/certificates.md`. D2-W proves its
  consistency through its translation into D2
  (`MLTTSigmaId_WeakJ_to_MLTTSigmaId`), and the rule "Nothing else
  imports a translation" (`systems-and-layers.md`, "Translations")
  kept `Certificates` from restating it. Options: (a) `Certificates`
  may import a translation whose theorem fills the cell it certifies;
  (b) D2-W's Cons cell goes to `check_map.py`'s `CERT_EXCEPTIONS`,
  though it fits the record `Consistent`. Chosen: (a). The rule keeps
  translations leaves of the import graph, and `Certificates` is one
  too, imported only by the audit, so (a) adds no path through a
  translation; (b) would mark as fitting no record a cell that fits
  one. Cost of reversing: one sentence of the standard, one exception
  in `check_standards.py`, and the certificate `ConsDependent.D2W`,
  cheap while no other file imports a translation. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-16: the sorts of the Cons records of `LibCert/Consistency.v`
  (owner request of 2026-11-16 below, item 1), found writing the first
  certificates of part (c3) of `docs/plans/certificates.md`. Options:
  (a) as part (c1) wrote them, one sort for types and terms, so that a
  simply typed system's certificate packs its types and terms into one
  sum type; (b) two sorts, `term` and `type`, which a dependent system
  sets to one. Chosen: (b). Sections 1 to 5 have separate sorts of
  types and terms, and under (a) each of their certificates would state
  its judgment over a sum that no theorem of the system mentions; under
  (b) each states the system's own judgment unchanged, and a dependent
  system loses nothing, its two sorts being one. Cost of reversing:
  the three records' parameters and every Cons certificate's statement,
  cheap while the certificates restate their cells' theorems and no
  other file uses them. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-16: how variant (A)'s model of closed terms, in the
  experiment "Inductive families on a small system"
  (`docs/experiments/inductive-families.md`, batch 4), chooses a
  type's case and relates terms. Options: (a) as batch 3 defined it,
  two-sided, a case chosen by judgmental equality to a head form, the
  relations typed; (b) one-sided, a case chosen by closed weak-head
  reduction to a head form, the relations partial equivalences on
  untyped terms, as in PER models. Chosen: (b). Under (a) the
  model's irrelevance, which the conversion rule needs, asks that no
  type be judgmentally equal to two head forms and that equal Π-types
  have equal domains, injectivity and no-confusion of judgmental
  equality, which only a model proves; reduction is deterministic and
  gives both. Its cost is that canonicity says a closed term of a
  family reduces to a constructor, not that it is judgmentally equal
  to one, which would need subject reduction; consistency is
  unaffected. This revises the item-8 entry's "model of closed terms
  (canonicity and consistency by gluing)" below, which stands
  otherwise. Reversing it costs the experiment's `Model.v`,
  `ModelProps.v` and `ModelExamples.v`; it stops being cheap when the
  fundamental lemma of batch 5 is built on it. Decided under the
  reversible-decision rule; the owner may overturn it.

- 2026-11-16: owner request, relayed by another session, on the lemma
  of item 2 of the owner's decision of 2026-11-16 below (excluded
  middle at a level implies `Resize` there). It changes nothing in the
  order of work. The text, unchanged:
  1. **The type.** `LEM l`: for each code `A` of `U l`, if `El A` is a
     proposition, then `El A + (El A → Empty)`. This is Coq-HoTT's
     `LEM` (`ExcludedMiddle.v`, line 11) at one level. If another form
     suits D5 better, use it and say so in the commit message.
  2. **A context that assumes it,** as `funext_axioms n` does for
     function extensionality, so that a context can assume univalence
     and excluded middle without resizing.
  3. **Why.** Quince's reals are to become the Dedekind cuts, with
     excluded middle a hypothesis of each theorem that needs it. Those
     theorems would be checked in a context that assumes this type.
  4. **No new consistency work** is asked beyond item 2's.

  The Coq-HoTT locator is the owner's, to check against the work
  before a header cites it. The backlog line of 2026-11-16 on D4's
  and D5's Cons carries the request with the lemma.
- 2026-11-16: owner request, relayed by another session (resent after
  a session that received it at 16:31 ended without recording it),
  finishing the request of 2026-10-22 on typed certificates and the
  backlog line of that date on the Cons and Norm certificates. The
  owner approved the text after a review that another session checked
  against the repository. Coherence work; no headline theorem changes.
  The aim is fewer distinct shapes and names for agents to learn. The
  text, unchanged:
  1. **Cons certificates.** Add `LibCert/Consistency.v` with records
     `Consistent` (no closed term of the empty type), `NonDegenerate`
     (two closed terms are not equal) and `Canonical` (each closed
     term of a base type equals a canonical one), over a system's own
     judgments, with `Type` judgments through `inhabited`. *Check:*
     compiles; one toy instance each.
  2. **Rule.** Each `present` Cons cell names at least one certificate
     in `Certificates/`, typed by one of the three and naming its own
     system's judgment. *Check:* `check_map.py`, generalising the Dec
     rule to a table of records per column, with a fixture.
  3. **Task.** Write certificates for the 20 present Cons cells,
     sections 1–6 first. *Check:* `check_assumptions.sh`.
  4. **Rule.** The map's Cons cell text uses the record's word; C1b–C4
     become "non-degeneracy". *Check:* `check_map.py`.
  5. **Norm**, after Cons: one record, "each typed term is related to
     a normal one". Report which cells do not fit before writing any.
     *Check:* as 2.
  6. **Rule.** In `cells.txt` the certificate comes first, and no
     entry's last name starts with `_`. *Check:* `check_map.py`.
  7. **Escape.** A cell fitting no record says so in its notes and in
     the check's exception table. *Check:* the table.
  8. **Not now:** Safe, Stab and Bound certificates; renames; any
     all-column bundle. Report after Norm whether a Safe certificate
     would have been used.

  The (p6) notes of the same day keep their order; the work takes the
  coherence slot as `selecting-work.md` ranks it (item 1, a coherence
  defect of the map). Recorded as a defect in the map's "Coherence
  defects" section, its parts in `docs/plans/certificates.md`.
- 2026-11-16: the shape of a constructor in variant (A) of the
  experiment "Inductive families on a small system"
  (`docs/experiments/inductive-families.md`, batch 3). Options: (a)
  arguments in any order, a non-recursive one's type depending on
  earlier recursive ones, as Rocq allows; (b) the non-recursive
  arguments first, then the recursive ones, whose domains and indices,
  like the return indices, depend on the parameters and the
  non-recursive arguments only, with a declaration typed over the
  signature before it. Chosen: (b). Under (a) the model's case for a
  family needs its argument types' meanings at prefixes holding the
  family's own elements, and the declaration's derivations live in
  contexts holding the family, so the model cannot be built family by
  family; a type before the family cannot take the family's elements,
  so (a)'s extra dependence is only trivial (`(λ _. ℕ) v`), and no
  family the owner's items 8 and 9 name needs it. Reversing it costs
  the experiment's scratch files; it stops being cheap when D5's
  variant is built on (b). Decided under the reversible-decision
  rule; the owner may overturn it.

- 2026-11-16: how item 8 of the owner's decision below (inductive
  families, experiment first) is run. Options for where: (a) a small
  system as a directory under `theories/`, which needs a row in
  `docs/standards/systems-and-layers.md` and in
  `scripts/check_standards.py` and its name in `EXPERIMENT_VARIANTS`,
  changes that, while two sessions share the repository, belong to the
  other one; (b) scratch files outside the repository, reproduced in
  the experiment's note, as route (g) and the predicative hierarchy
  were. Options for what is compared: (A) a schema of global
  declarations, each family its own former, constructors and
  eliminator; (B) one former of indexed W-types with families
  elaborated into it, indices by identity types; (C) a universe of
  descriptions inside the theory, which needs the type of
  descriptions and a large eliminator before any family. Options for
  the proof: a Kripke relation with neutral terms, as D5's, or a model
  of closed terms (canonicity and consistency by gluing). Chosen: (b),
  (A) against (B), and the model of closed terms
  (`docs/experiments/inductive-families.md`): (b) needs no change
  outside the experiment's lane, (C) costs most before its first
  family, and closed terms test the family's case and the eliminator's
  at the least cost, leaving neutral terms out, which the note says.
  Reversing it costs the experiment's batches and nothing under
  `theories/`; it stops being cheap when D5's variant builds on the
  verdict. Decided under the reversible-decision rule; the owner may
  overturn it.

- 2026-11-16: how the global signature over D5 (item 7 of the owner's
  decision below) is built. Options: (a) a variant row with its own
  terms, a constant former and δ-reduction, restating D5's syntax and
  metatheory, which the rule against starting from a copy
  (`systems-and-layers.md`) forbids unless each part comes from a
  library, and most of D5's are not yet generic over its terms; (b)
  contexts with definitions (let-bound variables), which changes D5's
  judgments, against the owner's "D5 itself unchanged"; (c) judgments
  over a signature defined as D5's judgments of its elaboration: axioms
  and opaque constants are variables of a context, definitions are
  substituted by their bodies. Chosen: (c), the row D5-Sig, its files
  in `MLTTTarget/Signature/`: D5 is unchanged, δ holds as conversion
  and an opaque constant does not unfold, and each of Stab, Safe, Norm
  and Dec is D5's carried through the elaboration, as D4's are D3's in
  its contexts. Its cost is that definitions are inlined, so a term's
  elaboration can be larger than the term; a checker would unfold
  lazily, which (a) would show, and which stays open. Reversing it
  costs the files of `docs/plans/d5-signature.md`'s landed parts.
  Decided under the reversible-decision rule; the owner may overturn
  it.

- 2026-11-16: which statement of function extensionality D5 gets as a
  type (item 5 of the owner's decision below), and where it is held.
  Options for the statement: (a) the HoTT book's Axiom 2.9.3, `happly`
  an equivalence, as Coq-HoTT's `Funext` states it; (b) weak function
  extensionality, the book's Definition 4.9.1 (first edition, the
  online build in the library, p. 146): a family of contractible types
  over a code has a contractible type of sections; (c) the naive form,
  pointwise-equal functions equal. Chosen: (b): it is stated with the
  contractibility that univalence's statement already uses, needs no
  term for `happly` (whose J would sit in the type), and §4.9 of the
  book derives (a) from it without univalence (Theorem 4.9.5) and it
  from univalence (Theorem 4.9.4), so a library of book HoTT can work
  from it and a context with univalence covers it; (c) has the same
  strength, but the book does not state it. The type is held in
  `LibLogRel/FunextAxiom*.v`, beside the axioms the owner's item names,
  though only D5 uses it, against the second-user rule of
  `systems-and-layers.md`: the owner's item places it there, and D4
  can take it unchanged. Reversing either costs the batch's five files
  and nothing built on them. Decided under the reversible-decision
  rule; the owner may overturn it.

- 2026-11-16: how `selecting-work.md` reads the priority of the
  owner's decision below ("Items 4 and 6 come first"; items 5, 7, 8
  and 9 "one batch in three, beside the refactoring slot"). Options
  for items 4 and 6: (a) ahead of everything, reviews and coherence
  defects included; (b) after a due review, the refactoring slot and
  a coherence defect, ahead of the list's items 2 to 5; (c) as
  ordinary work under items 2 to 4. Chosen: (b): reviews and
  coherence defects are short and their rules say they come before
  other work, while (c) would put the D-ladder's and the cubical
  rows' properties ahead of what the owner asked for first. The
  features slot opens once items 4 and 6 are done, since they "come
  first", and is counted like the refactoring slot: when neither
  of the last two batches on `main` is a features batch (commit
  message beginning "Feature (D5):"), the next batch, after a due
  review and the refactoring slot, is the features slot's first open
  item, in the order 5, 7, 8, 9; when both slots are due the
  refactoring slot goes first. Reversing it costs a paragraph of
  `selecting-work.md` and nothing landed, until a "Feature (D5):"
  batch lands. Decided under the reversible-decision rule; the owner
  may overturn it.

- 2026-11-16: owner decision, relayed by another session, on D4's and
  D5's Cons, which the entry of 2026-10-20 below left blocked on the
  owner's choice of a model route, and an owner request for features
  over D5. The route is chosen, and the block lifts.
  1. Univalence through C5: D4's and D5's Cons go by the route the
     map's C5 notes describe, translating D4 and D5 into C5 and using
     C5's consistency. This covers univalence, not propositional
     resizing; these cells wait on C5's Norm, Dec and Cons, and then
     on the translation.
  2. Resizing reduced to excluded middle: no constructive model of
     univalence with propositional resizing is known (de Jong and
     Escardó, "On Small Types in Univalent Foundations", LMCS 19(2),
     2023, arXiv 2111.00482, p. 8:2, as the owner quotes it; Uemura's
     cubical assemblies, arXiv 1803.06649, fail it). So D5 gets a
     lemma: excluded middle for propositions at a level implies D5's
     `Resize` at that level, as de Jong and Escardó's Proposition 2.7
     (i) does in their setting; and the consistency of univalence with
     excluded middle, and so with resizing, rests on a model on paper,
     Voevodsky's simplicial-set model with a classical metatheory
     (Kapulkin and Lumsdaine, JEMS 23(6), 2021, arXiv 1211.2851). When
     D4's and D5's Cons land, the map's note says which part is
     mechanized (univalence, through C5), which rests on the lemma and
     which on that paper model.
  3. No other model is chosen, and no classical model in Loquat is
     asked for.
  4. D5's consistency and canonicity in the empty context, with no
     axioms assumed, now, from its logical relation as D3's; the cell
     is then split, the empty-context part present and the part under
     the axioms waiting on item 1.
  Items 5 to 9 are features for a later use, checking terms of a
  library of book homotopy type theory against D5's theory; that
  checking, and any exporter or translator, is outside Loquat's scope.
  Each is built as a variant row over D5 or a feature module, D5
  itself unchanged:
  5. Function extensionality as a D5 type, beside `UA` and `Resize`
     (`LibLogRel/UnivalenceAxioms*.v`), so that a context can assume
     it without univalence; item 1's work says how a context assuming
     it is covered (derived from univalence in D5, or validated by C5).
  6. An experiment timing D5's typing and conversion deciders by
     `vm_compute` inside Rocq on terms of growing size, with no
     extraction (which would add the OCaml toolchain, the owner's to
     approve). It informs whether the decider's design scales before
     more is built on it; usual experiment rules, at most six batches.
  7. A global signature over D5: constants that unfold (δ), opaque
     constants and typed axioms, with the row's Stab, Safe, Norm and
     Dec; the backlog's line of 2026-10-19 names it as a variant of D2,
     and it is built over D5 instead, or as a feature both can use.
  8. Inductive types, experiment first: can a schema for
     parameterized and indexed inductive families, with eliminators, be
     specified and proved on a small system first; then a variant of D5
     with it, schema and technique chosen under the reversible-decision
     rule.
  9. Two higher inductive types as stated rules, over items 7 and 8:
     `GraphQuotient` and `Trunc n`, encoded as Coq-HoTT does at commit
     fd312335 (`Colimits/GraphQuotient.v`, `Truncations/Core.v`), point
     constructors and the eliminator's computation on them judgmental,
     path constructors and their computation rules signature axioms;
     their Cons stays out of scope for this row.
  Priority: items 4 and 6 first; items 5, 7, 8 and 9 interleave with
  other work, one batch in three, beside the refactoring slot, in a
  slot written into `selecting-work.md` and removed when item 9 lands
  (the entry above says how the two are read). The citations in items
  2 and 9 are the owner's, not checked against the works here.

- 2026-11-16: owner's note, relayed by another session, on the (p6)
  deduplication pattern, after a second-opinion review of `d39b0718`
  (which, with `9cdf3e87`, stays). (1) Hypotheses by group: a library
  lemma takes only the hypotheses its proof uses, in groups (the basic
  ones; the substitution theorem); `Default Proof Using "All"` had
  made D1's, D2's and D2-W's `ctx_refl`, `_conv_well_subst` and
  `conv_well_subst1` require `TypingSubst`, a coherence defect fixed
  by splitting `SubstStability.v`'s section. (2) Hypotheses once per
  system: where a group recurs (`h_level` appears in 14 of D5's
  files), declare it in `LibLogRel` as a property class, like
  `TypingBaseProperties`, with one instance per system; new library
  files use it, and old ones are converted when touched. (3) Restate
  only audit-listed statements: other callers use the library lemma,
  and a wrapper file that holds only one-line proofs is deleted with
  its `identical` line in `scripts/duplicate-exceptions.txt`. (4) Each
  (p6) batch reports the identical pairs it retired and the statements
  it restated. (5) Standards: `pitfalls.md`'s advice on `Default Proof
  Using "All"` gets item 1's caveat, and the review checklist reads
  "statement unchanged" as the closed statement that `About` prints.
  This follows `LibLogRel`'s convention and does not pre-empt (p5): if
  module types are adopted, each class becomes a module type and each
  instance a row. Items 1 and 5 landed as one batch; items 2 to 4 apply
  to every (p6) batch after `9fd88492`, the batch in progress when the
  note came (`docs/plans/cubical-reuse.md`, part (p6)).

- 2026-11-16: how `selecting-work.md` reads R6 of the owner's
  recommendations of the same day ("work selection takes one such gap
  in the refactoring slot, after (p6)'s open item"). Options: (a) a
  restated-feature gap is taken only when (p6) has no item that can be
  started, keeping "Interleaved refactoring"'s cadence of one
  refactoring batch after every two others, and that cadence outlives
  (p6); (b) a restated-feature gap alternates with (p6) items in the
  slot now. Chosen: (a), since (p6) has a checkpoint at 20 batches that
  (b) would delay, and "after (p6)'s open item" reads most simply as
  "behind it". Reversing it costs a paragraph of `selecting-work.md`
  and nothing landed, until a "Reuse (restated):" batch lands. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-11-16: owner recommendations on libraries and extensibility,
  relayed by another session, approved by the owner after two reviews of
  Loquat kept in the owner's notes. Three groups: additions to part (p4)
  of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md) (items 1
  to 5, landed with this entry); standing rules for the process and the
  standards (items 6 to 8 and two more, a restated feature being a gap
  and the simple systems and the two families left apart), with two
  rules recorded for (p5) and not yet adopted, in a batch of their own;
  and tooling (items 9 to 11), one batch each, taken when interleaving
  allows and not ahead of cells. The (p4) items:
  - 1. The pilot's note reports in three layers, each saying what adding
    a former edited in it: the interface and typing; the per-former
    cases of the gluing relation and the fundamental lemma; the closed
    parts (normal forms, readback, the final induction).
  - 2. The stop criterion's "the definition of the relation" means a
    relation shared by several products; writing a new product's own
    closed relation, as D3 and D5 each have one, is not an edit.
  - 3. A file that needs two features' constructors is an interaction
    module, named for both, belonging to neither; editing or adding one
    that names sums is not an edit to a file of the universe, Π or the
    booleans; the note counts the interaction modules each added former
    required.
  - 4. The pilot's features take dimension terms, cofibrations and
    entailment as a parameter and import neither `CartesianInterval`
    nor `CartesianInterval_Conj`; the note says whether they
    instantiate at both cofibration languages, or why one was enough.
  - 5. The comparison of classes and module types watches shared
    definitions (the product files that unfold a definition from a
    shared file), the instance form (under classes a shared lemma
    applies the instance variable as the function, which defeats
    `setoid_rewrite` on goals stated through the method's name), and a
    shared base under module types (per-former module types take the
    base syntax as a parameter, since including it in each makes them
    impossible to combine).
- 2026-11-16: owner decision, relayed by another session, correcting
  item B of the follow-up entry below. Item B said to group (p4)'s
  interface fields by type former "as `LibLogRel` groups them", which
  reads as choosing type classes; the owner did not mean to decide
  that. Route (b), `LibCubical`'s module types and functors, chosen on
  2026-11-13, stays decided for the files it covers. Whether new
  library code uses classes or module types grouped per former is open,
  and (p4) decides it on evidence:
  - Its first deliverable builds the same per-former interface twice
    on its first stage (booleans and Π with their universe codes):
    (i) classes, one per type former for its names, computation
    equations and laws, consumed in sections, after `LibLogRel`; and
    (ii) module types, one per type former, with functors for the
    shared files, after route (b), but each field declared once, in its
    former's module type. Both are carried through the per-former laws
    and one shared case, the gluing relation's case for Π or the
    fundamental lemma's.
  - For each version the note measures fields per former and how often
    each is declared; hand-written lines and words, instances or
    functor applications included; the equations needed where `cbn`
    stopped and the proofs they changed; compile attempts and time per
    file, from the batches' own builds; what an error looks like when
    an instance or a field is missing, one example each; and what
    assembling a product that is not a prefix (booleans and sums
    without Π) requires.
  - The pilot then continues, with sums and their Kan case, in the
    version the measures favour, the note recording why; the owner may
    overturn the choice at (p5). If the measures do not separate them,
    it continues with (ii), which extends the route already chosen.
  - Budget: two more batches, eight in all; the stop criteria are
    unchanged. The rest of item B (fields per former measured;
    induction and inversion principles do not bound the
    computation-rule fields; `LibCubical` not converted in the pilot)
    and items A, C and D stand.
- 2026-11-16: owner decision, relayed by another session, refining
  the reuse decisions of the same day (the two entries below): four
  items, approved by the owner after an independent review of the code
  at `38a61e65` and `b5132f17`. Items A, B and C change part (p4) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md); item D,
  libraries made visible in the writing workflow and the system map,
  lands in its own batch.
  - A. The flags fallback (item 5 below) is rescoped. C4 and C5 differ
    in their terms (`ty`, `tm`) as well as their cofibrations (C4's from
    `CartesianInterval`, C5's from `CartesianInterval_Conj`, whose
    `ccanon` writes `cand` even for a cofibration without one), so
    proving C4 a fragment of C5 needs translations of terms,
    cofibrations and normal forms, an estimated 3 to 5 of the six
    batches. The fallback instead gates C5's 53 newer typing rules
    behind one flag and derives the flag-off system's Safe and Norm
    from C5's, with `cand` allowed: option (f), one syntax with each
    system a set of flags. It proves nothing about C4's existing files;
    linking them is a separate later item, whose cheap first step is
    entailment's conservativity on cofibrations without `cand`, through
    the two libraries' `entails_sound` and `entails_complete`.
  - B. (p4)'s first deliverable, within its six batches, is its
    interface convention: fields grouped by type former and stated once
    per former, as `LibLogRel`'s `TermFormers.v` groups them (`Has*`
    classes, per-former law classes such as `BaseFormerLaws`), not
    re-declared in each shared file's module type as `LibCubical` does
    (50 module types, 2,989 `Parameter Inline` fields, 839 distinct,
    `ty` declared 36 times). The pilot measures fields per former and
    their re-declarations. Induction and inversion principles remove
    inversion uses but not computation-rule fields, so they do not
    bound the fields. Converting `LibCubical` is not part of the pilot.
  - C. Route (g2) is a candidate way to close (p4)'s products, not a
    reversal of the decision of 2026-11-13 not to adopt route (g). Its
    pilot code was never committed. Its measured cost at two products
    is 3% more lines by hand for the syntax and 8% more words for the
    judgments, 36% more lines and 86% more words with the generated
    text; "cheaper from the third
    product" is the note's projection and holds only if the build
    generates the products. That decision's third reason (C4's universe
    rules untested) is what (p4) now tests; its fourth (committed
    products state every rule twice, generated ones leave the source
    tree) stands at any number of systems. If (p4) uses (g2), its note
    says which of the two it chose and at what cost, for the owner's
    decision at (p5).
  - D. Libraries visible in the process: the writing workflow's search
    step covers `LibCubical` as well as `LibLogRel`, and a step before a
    new file is created names where its lemma should live; the system
    map gets a table of features by system naming the library file that
    holds each, or "restated", with `scripts/check_map.py`'s parser
    changed to match; `selecting-work.md` is not changed yet, and a
    dated backlog line proposes a selection item that reads the table.

- 2026-11-16: owner decision, relayed by another session, item 2 of
  the entry below on reuse: no new system or feature starts from a
  copy. A new file that keeps 80% or more of the lines of an existing
  file fails the duplicate check, unless its plan names the library
  file it waits on, or records a boundary, which needs a library
  attempt of at most two batches and that attempt's result. Variants
  built for an experiment are exempt. The check covers every system,
  not only the cubical chain, and compares against all files, not only
  same-named ones, so a renamed copy is caught; the exemption for
  `Nbe*`, `Eval*` and `Gluing*` files ends for anything begun after
  C5's Norm. Landed as `scripts/check_standards.py`'s check of near-copy
  pairs, `scripts/near-copy-pairs-frozen.txt` (the 642 pairs of that
  day) and `scripts/near-copy-pairs.txt` (pairs added since, with
  their reasons), stated in `systems-and-layers.md`. How the check
  reads the rule was decided under the reversible-decision rule; the
  owner may overturn it. Each part costs a few lines of the script and
  a regenerated frozen list to reverse, until batches cite the frozen
  list's lines:
  1. The share is of a file's body, the file without its header,
     imports and blank lines, not of all its lines as the cubical
     chain's near-copy warning counts. Headers and blank lines are not
     copied proof, and they made the fixtures' small files near-copies
     of each other by their headers alone; on the tree, counting all
     lines found 493 pairs outside the exemptions, counting bodies 642,
     since a header that differs no longer dilutes a copied body.
  2. A pair counts when either file keeps 80% of its body in the
     other's, the owner's "keeps 80% or more of the lines of an
     existing file" read both ways, since the tree does not record
     which file of a pair is the newer.
  3. Pairs present that day are frozen, as `scripts/duplicate-exceptions-other.txt`
     froze identical pairs: the rule is for new files. A frozen line
     that no longer names a pair fails, so the list shrinks as (p6)
     and the other deduplication go on.
  4. "Variants built for an experiment" are the eight variant
     directories of that day (`CartesianGlue_Plain`,
     `CartesianInterval_Conj`, `CartesianPaths_SNe`,
     `CartesianUniverses_SNe`, `MLTTSigmaId_WeakJ`, `STLC_Intrinsic`,
     `STLC_NbE`, `STLC_Scoped`), each named by the map's "Experiments"
     section, listed in the script; a batch starting such a variant
     adds its directory. The translation
     `MLTTSigmaId_WeakJ_to_MLTTSigmaId` is no variant and is not exempt.
  5. The normalization exemption covers the `Nbe*`, `Eval*` and
     `Gluing*` files of the cubical rungs C1a to C5, fixed by name in
     the script, and C5's `Soundness.v`, which item 1 of the entry
     below has C5's Norm copy: without it the rule would block what
     item 1 asks. A later rung's normalization takes no exemption.
- 2026-11-16: owner decisions, relayed by another session, on reuse:
  Loquat favours library-based reuse over copying, and builds an
  extensible base, a collection of features that systems compose,
  not a strict ladder of rungs. In the owner's words: "I want to
  favor library based reuse techniques over copying in general", and
  "I want to build a proper extensible base and so want to build as
  if there will be more systems than simply c5 and c6. I'm not sure I
  want the library to be built as if it is a strict ladder, it is more
  a collection of features." The relaying session's review, of the
  code at `75e91ecc`, found that C5 imports about 9% of what it uses
  (through `LibCubical`, C1a and its `_Conj` variant), that about 66%
  of the lines of its Norm files match C4's files of the same names,
  and that (p6)'s 65 commits until then took 10,468 lines out of the
  D-ladder's rungs and added 3,403, while `LibLogRel` gained 11,385.
  Five changes, approved by the owner:
  1. C5's Norm finishes as planned, by copy and edit
     ([`../plans/c5-norm.md`](../plans/c5-norm.md)): only
     `GluingFundamental.v` and `Soundness.v` are left to copy, the
     rest being new mathematics under any route. Checkpoint: if Norm
     has not landed after about 120 more commits whose subject begins
     "C5:", counted after `e8175606`, the batch that reaches the count
     records where Norm stands in the backlog and says so in its
     commit message.
  2. Standing rule: no new system or feature starts from a copy (the
     duplicate check's near-copy threshold of 80%, extended to every
     system, to files of other names, and, for anything begun after
     C5's Norm, to `Nbe*`, `Eval*` and `Gluing*` files). It lands in
     its own batch, which records it here.
  3. Part (p6) of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md)
     continues, with a checkpoint: after 20 more (p6) batches, counted
     after `75e91ecc`, one dated report, in the plan's (p6) section,
     gives the identical pairs removed, the lines removed from the rungs
     per batch, and whether a fix to a moved lemma now lands in one
     file. If the rung lines removed per batch fall below about 80
     (half the rate of about 160 until `75e91ecc`), what is left of
     (p6)'s first item is recorded as a boundary and the item ends.
  4. Part (p4) becomes a feature pilot that starts with the universe,
     replacing its fragment of C1b-SNe's booleans and paths and the
     circle: budget six batches, run after C5's Norm. Normalization is
     built from features, each with its own modules over an interface
     (its clauses, its case of the gluing relation and of the
     fundamental lemma, its own induction and inversion principles):
     booleans and Π with their universe codes first, then sums last,
     with their code and their Kan case. At least one product is not a
     prefix of the others (booleans and sums without Π, say). It stops
     when adding sums edits a file of the universe, of Π or of the
     booleans, or the definition of the relation, or when the
     hand-written text exceeds the restated fragment by more than a
     quarter, and its note says which. The note compares the result
     with C5's Norm, where 70 commits were copying and 107 new
     mathematics.
  5. Flags, (f), is the fallback, with its own budget of six batches,
     run only if item 4 stops: C5's 53 newer typing rules gated behind
     one flag, C4 proved a fragment of C5, and C4's Safe, then its
     Norm, derived from C5's. It stops if C4's Norm needs cases
     reproved with the flag off. This replaces (p4)'s "the baseline
     takes what remains of the six batches"; it is not run if item 4
     succeeds, since a collection of features is the aim.
  Unchanged: C5's Norm, then (p4), then the owner's decision (p5); the
  interleaving of (p6); reviews and coherence fixes first.
- 2026-11-15: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`), revising part of the entry below on the clauses
  of C5's gluing family at sums and identity types. A term's payload at
  a sum, its path at an identity type and the type's endpoints were
  glued at the identity stage only (`EA (fun n => n) dvar`);
  reification, part (n5d4), reifies each by the part's own
  reification, which asks it glued at every later stage (`gl`), and a
  later stage's clause names another payload, equal to the first only
  through `tinl`, whose injectivity under judgmental equality no lemma
  gives before normalization. Options: (a) hold them glued at every
  later stage (`gout`), as `gfam` holds a Π or Σ type's arguments; (b)
  add a projection-like eliminator law and keep the clause. Chosen:
  (a), which asks nothing new of the typing rules: the fundamental
  lemma's cases at an injection, a pair and an identity type have
  these terms glued at every stage anyway (`gout_of_gl`). Reversing
  costs the clauses' cases in `GluingFamilyMove.v`, `GluingSumIdExt.v`,
  `GluingSumIdRen.v`, `GluingAgreeSum.v` and `GluingAgreeId.v`; it
  stops being cheap once (n5d5)'s rules of injections, pairs and
  identity types build on it. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-15: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the clauses of C5's gluing family at its new
  types (`GluingClauses.v`, `Gluing.v`), part (n5d2) of C5's Norm.
  Options at the natural numbers: (a) as `bool`'s, a computation whose
  readings at the identity stage are normal forms of the term (`gnf`);
  (b) McTT's `glu_nat`, an inductive relation over numerals and
  neutrals (`theories/Core/Soundness/LogicalRelation/Definitions.v` at
  2643df3). Chosen: (a), for the natural numbers, the empty type and
  unit: C5's values of the natural numbers are normal forms read back
  as they stand, so a numeral's predecessor is its own normal form and
  `NfOfInv.v` gives the term's predecessor, where McTT's domain needs
  the induction; (a) also reuses every law of `bool`'s clause. At sums
  and identity types: the parts glued at every renaming and stage, as
  `teq_sum` and `teq_id` hold them (an identity type's at its type and
  at its path type), a term an injection with its payload glued at its
  part, or a pair whose cofibration is equivalent to the reading's,
  whose path is constant under it and glued at the path type, or a
  neutral that is a normal form of the term. Reversing costs the
  clauses' cases in the laws (`GluingConvParts.v`, `GluingParts.v`,
  `GluingReflectBase.v`, `GluingExt.v`, `GluingSumIdExt.v`); it stops
  being cheap once (n5d5)'s rule of `natrec` builds on (a). Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-11-15: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): C5's relation of normal forms (`NfOf.v`) at a
  pair of an identity type, part (n5c) of C5's Norm. Uniqueness
  (`NfOfUnique.v`) needs the two pairs' paths at one path type, so the
  identity type's endpoints equal, and `E_idpair` needs the first
  path constant under its cofibration, `T_idpair`'s premise; neither
  follows from the clause as (n5a) stated it without inverting an
  equality of identity types or a typing of `idpair`, which C5 lacks
  before soundness. Options: (a) the clause also relates the type's
  endpoints to normal forms, as `idJ`'s and a stuck composition's at
  identity types do, and states the path constant under the
  cofibration; (b) inversion of identity type equality first, from
  normalization, which is circular before (n5e). Chosen: (a). The
  gluing at identity types, part (n5d), is to give the two new
  premises. Reversing it costs restating the clause and its cases in
  `NfOfInv.v` and `NfOfUnique.v`; it stops being cheap once (n5d)'s
  gluing builds on the clause. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-15: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): `idJ`'s congruence (`E_idJ`) in C5's
  fundamental lemma, part (n4) of C5's Norm. `csem_idJ` and the
  guarded judgments under it asked `ckv A A'` and `ckv C C'`, which the
  motive of a type equality (`cv_tyeq`) does not give, since `ckv` of a
  pair is not closed under `TE_split`. Options: (a) a weaker pair
  predicate, `ckp` (NbeKanPair.v): equal and Kan as a relation at
  every substitution of dimensions (`csv`, `ckanv`), its left side
  valid, which `cv_tyeq` gives and which has every law of `ckv` those
  congruences read, `ckanv` under substitutions of terms new; (b)
  `cv_tyeq` strengthened to carry `ckv` of the pair, which fails at
  `TE_split`; (c) a congruence in the type annotations of `idJ` alone,
  composed with `csem_idJ` at equal types by transitivity, which needs
  the same Kan relation between the motives. Chosen (a): the
  congruences' proofs change only in the names of the laws, and the
  callers at equal types pass `ckp_ckv`. Reversing it costs
  NbeKanPair.v and the signatures of seven files; it stops being cheap
  once (n5) builds on `csem_idJ`. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-15: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the motive of a typing in C5's fundamental
  lemma, part (n4) of C5's Norm. `E_natrec_zero` and `E_natrec_succ`
  premise only the typing of their `natrec`, whose motive gives the
  `natrec` in the model but not its base, step and scrutinee, which
  `csem_natrec_zero` and `csem_natrec_succ` ask, nor the predecessor
  of a successor scrutinee. Options: (a) a clause in the motive
  (`cnat_coh`, NbeFundMotive.v) keeping the premises of `T_succ` and of
  `T_natrec`, the predecessor of a successor scrutinee among them, as
  `cs1ind_coh` keeps `T_s1ind`'s for `E_s1ind_loop`; (b) premises
  added to the two rules, as `E_sumrec_inl` has, which reopens C5's
  Stab inductions; (c) semantic inversions of `natrec` and of the
  successor in the model. Chosen (a): it touches only the fundamental
  lemma's files, where (b) touches C5's specification and (c) the
  model. Reversing it costs NbeFundMotive.v's clause and the few
  places that take the motive apart; it stops being cheap once (n5)
  reads the motive. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-14: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the route of `idJ` at a pair in C5's
  completeness model, part (n4) of C5's Norm. `vidJ` evaluates
  `idJ_pair` with the pair's path as a variable, and `idJ_pair`'s
  typing needs that path constant at `a0` where the pair's cofibration
  holds (`T_idpair`'s premise, used by TransportTyping.v's
  `has_ty_idJ_pair`), which no judgment over every related substitution
  states. Options: (a) guarded judgments: NbeSemJudg.v's judgments at a
  context whose head, under each substitution, is related to a given
  term at every later stage where a given cofibration holds
  (`cgsem_tm_eq`, NbeSemGuard.v), with the rules `idJ_pair` uses
  restated over them, a semantic `has_ty_idJ_pair` over them, and both
  `E_idJ_pair` and the congruence's pair case read off it, at the
  substitutions consing the pair's path; (b) every semantic judgment
  made generic over a relation of substitutions, which rewrites every
  rule of the model; (c) `has_ty` of `idJ_pair` added to
  `E_idJ_pair`'s premises, as the entries of 2026-11-07 added premises,
  which gives the computation rule but not the congruence, whose
  scrutinee is a pair only in its values. No type of C5 relates exactly
  the paths constant where a cofibration holds, so no ordinary context
  can carry the guard. Chosen (a): it touches no existing file, and the
  guarded rules are the existing ones with the substitutions'
  relation swapped, as NbeSemGuardPath.v's path rules show. Reversing
  it costs the guarded files only; it stops being cheap once the
  fundamental lemma's case of `idJ` builds on them. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-14: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`), extending the entry of 2026-11-08 on the
  clauses of C5's completeness model: `[TNat]`'s clause also asks that
  a numeral's predecessors be well-founded (`nwf`, NbeNwf.v, the
  third conjunct of `cnumeric`). Found while planning `natrec`'s
  congruence: where the scrutinees read a successor at a stage, the
  recursive call must be related at every later stage, and there the
  predecessor may read a longer numeral, since `nsame` lets a neutral
  under the successors become one at a later stage; so induction on the
  normal form read at one stage, the plan's route, does not close, and
  a computation reading more successors at each later stage was related
  at `nat`. Options: (a) add `nwf`, an inductive predicate over the
  readings, on which `natrec`'s congruence inducts; (b) replace the
  clause by an inductive relation with zero, successor and neutral
  cases, as the circle's `s1per`, which reopens every law of the
  relation at `nat`; (c) keep the clause and give up `E_natrec`, which
  the fundamental lemma needs. Chosen (a): it adds one conjunct, which
  the laws carry by inclusion of readings, and a composition's
  predecessors are its tube's or its base's (NbeComNatWf.v). Reversing
  it costs that conjunct's proofs; it stops being cheap once
  `natrec`'s congruence builds on it. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-14: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): C5's relation at sums asks the neutral it
  reads to be read at a sum. `sum_at`'s neutral case asked only that
  both sides read the same neutral (`cneut`), at any type, so a
  computation reading `RNe T ρ δ e` with `T` no sum was related at a
  sum, and `vsumrec` reads it as `abort`, which no relation at the
  motive holds: `sumrec`'s congruence failed at it. Options: (a) the
  neutral case asks a reading `RNe (TSum A B) ρ δ e` (`cneut_sum`,
  `NbeRelations.v`); (b) a clause of `teq_sum` asking every neutral
  reading of either side, at every stage and fuel, to be at a sum;
  (c) `vsumrec` at a neutral of any type, which needs the summands'
  types the syntax of `sumrec` does not carry. Chosen (a): `sum_at`'s
  laws carry it with one typed variant of each neutral lemma, and
  every producer already reads a neutral at a sum (reflection at a sum
  and a stuck composition at a sum read `RNe (TSum _ _)`), so 15 files
  changed; besides `sum_at`, the statements changed are
  `cneu_sum_cneut`'s, which concludes `cneut_sum`, and the section of
  `NbePerMove.v`, which gains the hypothesis `dcneut_sum`. `[TId]`'s
  `id_at` has the same gap for `idJ`, whose `vidJ` reads `RNe (TId _ _
  _)`; it gets the same change when `idJ`'s congruence comes
  (`docs/plans/c5-norm.md`). Reversing costs those 15 files; it stops
  being cheap once C5's fundamental lemma builds on `sumrec`'s
  congruence. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-11-13: owner decision, relayed by another session, extending
  the freeze of option (d) (the entry below "completing the next entry
  on how the cubical rungs share code") to the rest of
  `scripts/duplicate-exceptions.txt`: an `identical` line for a pair
  with no cubical file (no directory `Cartesian*` or `LibCubical`) is
  added only with an owner decision. Until today the freeze held for
  cubical pairs alone, so a new copy on the D-ladder could still be
  listed with "imports D1's …" as its reason, the reason option (d)
  stopped accepting for the cubical rungs. 209 of the file's 490
  `identical` lines are such pairs, all of D1 to D5 and D2-W (at
  `6c4053f5`, by `grep -c '^identical'` over the file and over its
  lines that name no `Cartesian*` or `LibCubical` directory).
  - The 209 lines are frozen in the new
    `scripts/duplicate-exceptions-other.txt`, beside
    `scripts/duplicate-exceptions-cubical.txt`, which stays as it is.
    `scripts/check_standards.py` fails on an exceptions line for such a
    pair that the new file does not hold, and on a line there that the
    exceptions file no longer has; a file that the backlog's
    deduplication makes generic leaves both. A second file, not one
    list for both kinds, because the cubical list is edited by every
    (p3) batch and is named in earlier entries here.
  - A new line for such a pair is added to both files in a batch that
    cites the owner's decision for it; the script cannot check the
    decision, so `review-checklist.md` asks for it.
  - Variants are not exempt. The cubical freeze has no exemption
    either (its list holds a pair of C1b-SNe and C4-SNe), and the
    standard's "A variant does not copy a sibling" already says a
    variant restates only what its terms or technique change. Files
    that differ are not touched by this: a variant still restates
    them freely.
  - Left as they are: lines for cubical normalization and gluing pairs
    (214 today), which option (d) allows until part (p5) of
    [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md) decides;
    `name` lines, which record two notions under one name, not a
    copied file; and the near-copy warning, which stays on the cubical
    chain.
  - Reversing it costs the new file, the script's second case, its
    fixture lines and the paragraphs of `systems-and-layers.md` and
    the exceptions file's header that state it.
- 2026-11-13: owner decision, relayed by another session, scheduling
  the design batch that item 4 of the entry on how (p3) goes on left
  open: the rows of route (b) are tried re-cut by layer, as the map's
  experiment "Rows by layer" (budget two batches, scratch copies), after
  (p3)'s folding (item 2) and its rewriting of skip reasons (item 3),
  and before (p3) converts another file. If the layered rows build with
  no downstream file edited and a further file converted on them needs
  no row edit, the layout is adopted for the rest of (p3), and the
  existing rows of C1c to C5 are moved to it as (p3)'s next step. If the
  order in which rows must compile (a row aliasing a law after the file
  that proves it) makes the layers impractical, the note says where,
  and (p3) goes on with the per-file rows. No dedicated timing builds,
  per the owner's request withdrawing them.
- 2026-11-13: owner request, relayed by another session: item 1 of
  the entry below (build time measured by clean builds, three runs
  each, before and during (p3), and again when it ends) is withdrawn,
  because the builds take too long. No batch runs those timing builds,
  and the measure "Build time per rung is no worse than at `57e50c7e`"
  in [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md) is no
  longer checked by dedicated timing builds; a batch may still note a
  build time it sees in a build it runs anyway. A batch that started
  the measurement stops it and records no result. Items 2 to 4 stand,
  and the next (p3) batches make items 2 and 3 before converting
  another file.
- 2026-11-13: owner decision, relayed by another session, on how part
  (p3) of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md) goes
  on, after an independent review of its first thirteen batches. Four
  changes; the next (p3) batches make the first three of them, in this
  order, before converting another file.
  1. Build time: a clean build of C1c to C5 and the audit, three runs
     each, at `608251fb` (the commit before (p3)) and at the batch's
     own start, recorded in `../experiments/cubical-reuse.md`; again
     when (p3) ends. It was last measured in the pilot (p1), before any
     of the conversions of per-rung wrapper (`gen`) files.
  2. Folding: a `LibCubical` section file whose lemmas a functor file
     takes through a `gen` notation is folded into that functor once no
     unconverted file uses it, so that each hypothesis is stated once,
     as a field, not as a section hypothesis, a field and a `gen`
     argument. At `f952da5c` that is `Contexts.v` (into
     `ContextLaws.v`), `EquivTyping.v`, `IdentityEquivTyping.v` and
     `IsEquivTyping.v`; `GlueTyping.v` follows once C2's and C3's
     copies are converted; `KanTyping.v` and `KanSystems.v` stay while
     C1b (`CartesianPaths`) uses them. A wrapper file converted from now
     on becomes one functor file, with no separate section file unless
     an unconverted file still uses it, as batch 13 did for
     `CtxConv.v`.
  3. Skip reasons: a batch that leaves a file copied writes the reason
     in that file's lines of `scripts/duplicate-exceptions.txt` and
     `scripts/duplicate-exceptions-cubical.txt`, not only in its commit
     message; one batch now rewrites the lines whose reason still reads
     "imports …" for a file already skipped (`ComLaws.v`,
     `Induction.v` and `TypingInversion.v` among them).
  4. The design as built: the interface is one module type per shared
     file or small group, chained by `Include` (`Row` to `RowContexts`
     to `RowLaws`; `RowContexts` to `RowTyping` to the typing rows),
     with fields moved down to `RowContexts` where the duplicate-name
     check requires, not the layers by type former the plan first
     described. The plan's "The interface, under (b)" now says so.
     Whether to re-cut the rows into a few rows by layer and type
     former is left open, to a design batch the owner may schedule.
- 2026-11-13: how `scripts/check_standards.py` warns on near-copies
  (option (d), owner decision of 2026-11-13, made in part (p3)'s first
  batch of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md)).
  On the tree that day, 313 cubical files are near-copies that are not
  identical to their partner apart from header and imports, 226 of them
  normalization or gluing files. Options: (i) one warning per
  near-copy on every run, 313 lines beside the 316 of the line-count
  guideline, among which a new one goes unseen; (ii) warn only on
  files outside normalization and gluing, which misses the copies C5's
  Norm goes on making, the most a warning can serve; (iii) a list, `scripts/near-copies.txt`, like the
  exceptions file: a near-copy not listed warns, a listed file no
  longer one fails, and each line gives what in its proofs changes,
  with the 313 present listed as made before the check. Chosen: (iii),
  since a warning then appears once, in the batch that makes the copy,
  where its plan must say what changes. Also chosen: the chain is
  C1a, C1b, C1c, C2, C3, C4 and C5 (`CartesianInterval` to
  `CartesianTarget`), the variants left out as experiments; a file is
  compared with the same-named file of every lower rung, the best
  match counting, and skipped when it is identical to one of them,
  which the duplicate check covers; "unchanged" is difflib's matching
  of whole lines, header included, over the newer file's lines, close
  to `diff`'s count the plan measured. The lines for cubical pairs
  outside normalization and gluing frozen on that day, 100, are kept in
  `scripts/duplicate-exceptions-cubical.txt`. Reversing any of this
  costs an edit of the script, its fixture and the list, and stays
  cheap while the list is generated; decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-13: owner decision, relayed by another session, answering
  the entry below, "waits on the owner: the route for files that
  differ": option 3. Route (g) is not adopted, and files that differ
  between the cubical rungs stay restated, as near-copies under option
  (d), each with its reason. No follow-up is planned: (p6) drops its
  items on such files and on identical files route (b) could not take.
  The pilot (p1b) stays on record as evidence
  (`../experiments/cubical-reuse-route-g.md`). Reasons, from an
  independent review of the pilot: the slice is small (about 5,200
  lines across C2 to C5) and rarely needs one fix in several rungs (one
  to four such commits per file in its history); the pilot measured
  only the additive step from C2 to C3, not C4's universe rules (33 new
  rules), where the interaction modules would be; and committed
  products state every rule twice, in a less readable form, while
  generating them at build time takes files out of the source tree. No
  plugin or other new dependency is involved.
- 2026-11-13: waits on the owner: the route for files that differ
  between the cubical rungs and prove by induction over the syntax or
  the derivations, part (p2) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), on the
  evidence of the pilot (p1b), now done
  (`../experiments/cubical-reuse-route-g.md`, "Verdict"). The pilot
  built C2's and C3's `Syntax.v`, `SyntaxLaws.v`, `SubstLaws.v`,
  `Typing.v` and `Renaming.v` under route (g) closed as flat products
  (g2), with today's statements, and added the circle with no base file
  edited; by hand, the two products cost 3% more lines (syntax) and 8%
  more words (judgments) than today's copies, 4% more compressed, and
  each further rung about 198 lines and 1370 words against a copy's
  356 and 4710. The products' types, fixpoints and judgments are
  generated from the features (about 110 lines and 3500 words a
  product). Options:
  1. (g2) with the generated text committed beside the features and
     checked for staleness by a script that `make verify` runs, so the
     files stay in the source tree: written by hand, it costs less
     than a copy from the third product; counted with the generated
     text, a product's judgments cost about 4870 words against a copy's
     4710.
  2. (g2) with the generated text produced by a dune rule, not
     committed: the cheapest in text, but route (e)'s concern, files
     outside the source tree, which weighed against (e) in the entry on
     identical files.
  3. The slice stays restated in each rung, as near-copies under option
     (d), each with its plan's reason.
  Recommendation: option 1 for the five files of the slice, converted in
  C2 and C3 first and then C4 and C5 in (p6)'s third item, measuring
  each against its copy, with the other files that prove by `judg_mut`
  (`CofStability.v`, `DimStability.v`, `DimConv.v`, `Functionality.v`,
  `GluingFundamental.v`) left restated until a batch tries one. It keeps
  the files in the tree, as the owner preferred for identical files,
  and opens the rungs to new formers, as the vision's "Extension and
  variation" asks, at a cost in text that no one writes. Undoing it
  costs the converted rungs' slice, restated from the products. The
  pilot left out normalization, universes and C4's and C5's formers.
- 2026-11-13: owner decision, relayed by another session, on when the
  existing developments are refactored, in
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md):
  1. Part (p3) converts each identical file in every rung that holds
     a copy, C2 to C5 alike, not C5's alone.
  2. Part (p6), the refactoring of existing developments, is
     interleaved: once (p3) is done, one (p6) batch between every two
     other batches, as `selecting-work.md`'s new paragraph
     "Interleaved refactoring" says, with
     commit messages beginning "Reuse (p6):". Its items, in order: the
     D-ladder's `LibLogRel` deduplication; identical files (b) could not
     take; files that differ between rungs; normalization and gluing
     copies, each when its route is decided.
  3. Part (p5): if (p4)'s route is adopted, the existing rungs'
     normalization and gluing copies are converted to it, not only
     C6's; and (p4) runs right after C5's Norm is done, before C6.
  4. Files that differ between rungs: once their route is decided after
     (p1b), the existing ones in C2 to C5 are converted, not only new
     ones.
  This replaces (p6)'s "ordinary candidate work", which no item of
  `selecting-work.md` selected: the `LibLogRel` line had stayed open
  since 2026-10-19.
- 2026-11-13: route (g)'s pilot, part (p1b) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), goes on with
  closure (g2), flat products whose features state their clauses as
  equations over the constructors, rather than (g1), products that wrap
  each feature's inductive type in a constructor. Evidence, the probe of
  batch 1 (`../experiments/cubical-reuse-route-g.md`): within 5% in
  lines (273 against 286), but (g1) changes the shape of every product's
  types, so downstream case analyses change and each product needs a
  hand-written induction principle, and it failed six compiles to
  (g2)'s one. Reversing it costs the pilot's batches built on (g2)
  inside the scratch files, nothing under `theories/`; it stops being
  cheap once a rung is moved to (g2) after the owner's decision (p2).
  Decided under the reversible-decision rule; the owner may overturn it.
- 2026-11-13: owner decision, relayed by another session, completing
  the next entry on how the cubical rungs share code: option (d) is
  adopted, and part (p3) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md) runs right
  after (p1b), before C5's remaining Norm parts.
  - Option (d): importing its own rung's modules is no reason for a new
    copy of a cubical file outside normalization and gluing
    (`Nbe*`, `Eval*`, `Gluing*`, allowed until (p5) decides); and a file
    sharing its name with one of another rung of its extension chain,
    with 80% or more of its lines unchanged (lines `diff` does not mark
    as added, over the newer file's lines), is a near-copy, warned on,
    whose batch says in its plan what in its proofs changes.
    `standards/systems-and-layers.md`, `review-checklist.md` and the
    header of `scripts/duplicate-exceptions.txt` say so from today;
    `scripts/check_standards.py` enforces it in (p3)'s first batch: a
    warning on near-copies, and a failure on a new exception line for
    such a cubical pair that is not in the list as of this entry (for
    instance a frozen copy of the list's cubical lines, which may only
    shrink), each with a regression case.
  - The 80% threshold is chosen for this decision, after the measure
    the reuse plan used; the owner may change it, and a warning blocks
    nothing.
  - Order: (p1b), then (p3), then C5's remaining Norm parts.
- 2026-11-13: owner decision, relayed by another session, taking part
  of the question "waits on the owner: how the cubical rungs share
  code" (part (p2) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md)) now, for the
  files that are identical across the cubical rungs apart from header
  and imports, outside normalization and gluing (those wait for
  (p4)): route (b), an interface of module types in `LibCubical`, each
  shared file a functor that a rung takes with `Include`. Evidence: the
  pilot (p1) (`../experiments/cubical-reuse.md`), where all three routes
  qualified. Why (b): among them it shares the structure with the
  fewest lines (1431 against (c)'s 1656); a lemma added to a shared
  file reaches every rung with no rung edit, where (c) adds two lines
  to every rung; it keeps today's bodies of shared definitions by
  `Parameter Inline`, where (c) restates each by a tactic; and (e),
  though cheapest, takes the rungs' files out of the source tree and
  shares nothing once a rung's copy must differ. (p1)'s outcomes ranked
  (e) after (b) and (c) by their wording, not by evidence; the owner
  weighed it separately. What the decision allows and asks:
  - `Parameter Inline`, not `Axiom`, inside a `Module Type` under
    `theories/LibCubical/`; `scripts/check_standards.py`, `AGENTS.md`
    and `standards/proofs.md` change with it in (p3)'s first batch.
    Every theorem a rung includes is still audited after
    instantiation, as all 2806 were in the pilot.
  - Each rung's `Row.v` names its aliases' targets in full, so that the
    rows of two rungs differ and need no exception lines (the pilot's
    finding).
  - An identical file that proves by induction or inversion takes (b)
    only where the interface can carry what it uses as lemmas; one that
    cannot stays copied, with that reason, and the pilot (p1b) may
    propose route (g) for such files.
  Still open: the route for files that differ between rungs, which
  waits for (p1b); and the rule changes of option (d) (no new copy
  with "imports its own rung's modules" as its reason, and a warning
  on near-copies), not yet decided. This revises the next entry in
  part: (p2) no longer waits for (p1b) for identical files.
- 2026-11-13: owner request, relayed by another session: the pilot of
  route (g), part (p1b) of
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), listed in the
  map's "Experiments" section as "Route (g) on C2 and C3", runs next,
  before C5's remaining Norm parts, which resume once its note is
  written. The decision on how the rungs share code (p2) waits for it
  too.
- 2026-11-13: owner request, relayed by another session, revising the
  next entry, which excluded option (f) and made extensibility a
  requirement of every route: extensibility orders the exploration, it
  does not close off alternatives. The vision's new section "Extension
  and variation" treats how a system is extended as a technique under
  comparison, starting from open designs, which the literature on the
  expression problem and modular metatheory proposes, and keeps closed
  designs open to experiment. In
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), option (f)
  is the closed baseline of the normalization experiment (p4), not
  excluded, and the section the next entry cites as "Extensibility, a
  requirement of every route" is now "Extensibility, a first-rank
  measure": routes are compared on it with their lines, and none is
  ruled out by it. The owner's entries of 2026-11-13 on how the cubical
  rungs share code say what is tried first, not what may be tried.
- 2026-11-13: owner decision, relayed by another session, overturning
  the entry below that added option (f): Loquat is meant to be an
  extensible toolkit, so option (f) of how the cubical rungs share code,
  one syntax with each rung a set of flags, is not taken: it needs every
  type former known in advance, and a new former would change every
  existing rung. Every route must instead let a type former or a rung
  be added as new files, editing no file of an existing rung and no
  shared file existing rungs use ("Extensibility, a requirement of every
  route" in [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md)).
  The pilot (p1) checks it, and the normalization experiment (p4) now
  tests parts per type former that a rung puts together. The vision's
  "Design options as parameters" stays right for options within one
  system, not for extending one.
- 2026-11-13: owner request, relayed by another session, adding an
  option to the entry "waits on the owner: how the cubical rungs share
  code" below: (f) one syntax for the extending rungs with each rung a
  set of flags its typing judgment checks, as the vision's "Design
  options as parameters" proposes. The normalization experiment (p4)
  of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md) now tests
  it; adopting it stays the owner's, since a rung would then own its
  judgment but not its syntax.
- 2026-11-13: owner request, relayed by another session, revising the
  two entries below: option (c) of how the cubical rungs share code is
  a record interface passed explicitly, with a class only if instance
  inference proves needed, not type classes in `LibLogRel`'s style;
  the mechanism follows the least powerful one that captures the reuse
  ("Choosing the mechanism" in
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md)); and the
  pilot (p1) also measures, for each variant, the compile attempts and
  the diagnosis of failures, which break a tie before the preference
  for (b).
- 2026-11-13: owner request, relayed by another session: the pilot
  (p1) of [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md),
  listed in the map's "Experiments" section as "Reuse across the
  cubical rungs", runs before C5's remaining Norm parts, which resume
  once its note is written. This settles when the pilot runs; the rest
  of the entry below still waits on the owner, who decides on the
  pilot's evidence.
- 2026-11-13: waits on the owner: how the cubical rungs share code.
  Each rung of section 7 that extends another starts as a copy of the
  rung below, and `LibCubical` takes the shared parts afterwards: about
  89% of the lines of C3's files named as C2's are unchanged from C2's,
  and `scripts/duplicate-exceptions.txt` lists 235 cubical pairs of
  files identical apart from header and imports, 136 of them files of
  normalization or gluing. The evidence and the parts are in
  [`../plans/cubical-reuse.md`](../plans/cubical-reuse.md).
  Options: (a) keep the current practice, copying and then extracting
  after reviews; (b) one interface of module types in `LibCubical`,
  layered by type former, that each rung implements once in a
  `Row.v`, with shared files as functors included by each rung; (c)
  the same interface as type classes, in the style of `LibLogRel`'s
  `GenericJudgments.v`; (d) only the rule changes: stop accepting
  "imports its own rung's modules" as a reason for a new copy, and warn
  on near-copies; (e) one source per identical file, from which dune
  generates each rung's copy. Recommended: (d) in any case, and the
  route among (b), (c) and (e) chosen by the plan's pilot (p1), four
  batches on scratch copies outside the repository, which may run
  before the decision (rule 4 of `selecting-work.md`'s "Evidence
  first"). It is the owner's: it changes the standard of
  `systems-and-layers.md`, set by the owner request of 2026-10-20;
  route (b) relaxes the ban on `Parameter`, part of the "closed
  theorems" commitment; and conversion rewrites the proofs behind
  present cells of several systems, though no statement. A conversion
  of C5's files outside normalization (p3) waits for the decision.
  The pilot is done (2026-11-13, `docs/experiments/cubical-reuse.md`):
  (b), (c) and (e) all qualify on both files, none edits a file
  outside C5's own to take C5, and its outcomes select (b), with fewer
  lines than (c); the note sets out what the outcomes do not weigh,
  among them that (c) needs no `Parameter`.
- 2026-11-12: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): what the Kan predicate at a sum asks of the
  parts in C5's Norm (part (n4), (S3) of `docs/plans/c5-norm.md`),
  besides the predicate of the left side's parts against the right
  side's. Options: (a) the right side's parts with themselves, which
  relates the right side's payload to its own composition at the part;
  (b) the left side's parts with themselves, the right side's payload
  related to the left side's composition at the part through the
  premises swapped and `ckan_at_sym`. Chosen: (b), replacing (a), which
  landed first (`NbeKanSumInj.v`, `NbeKanSumNe.v`, `NbeKanSum.v`): a
  hypothesis on the left side only is what the predicate against every
  right side (`NbeKanSigmaAny.v`'s pattern) and an induction on the left
  type (C4's `NbeKanLineAll.v`) can give, while (a) asks it of an
  arbitrary right side. Reversing costs the three files' hypotheses; it
  stops being cheap once C5's `NbeKanLineAll.v` builds on it. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-11-12: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the route of the clause of a pair's
  cofibration in C5's gluing at identity types (part (n4) of
  `docs/plans/c5-norm.md`). The clause relates a glued pair's path, at
  a dimension where its cofibration holds, to the end `a0` at the
  underlying type. Options: (a) gluing at the underlying type at each
  such stage, from the computations related to the fixed one's shifts
  that the agreement gives, as `glue_sum_out` glues a payload; (b) the
  path relation of `id_at` (`NbeIdGluePath.v`) read at the dimension,
  whose relation is the path type's line `ty_dshift A` at an extended
  stage, moved to `A` by `NbePerSim.v`'s `teq_sim`. Chosen: (a): (b)
  needs `teq_sim`'s hypothesis `U_sim` on the universe relations, which
  no motive lemma of C5 assumes, so it would add a hypothesis to
  `cglue_id`, `cstat_id` and the fundamental lemma that uses them,
  while (a) needs only the hypotheses the clauses at the other types
  have. Reversing it costs only the clause's proof until `cglue_id`
  lands, and after that `cglue_id`'s statement and its callers.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-11: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the route of C5's readback at the circle (part
  (n4) of `docs/plans/c5-norm.md`). Options: (a) the plan's, readback
  agreeing at pointwise-equal stages (`vrel_shift`, `eval_vrel`'s
  readback clause); (b) the route of a consult the owner approved
  relaying, sent by another session on 2026-11-11 and unverified:
  C4's `rbs1` and `s1per` unchanged, the stages' gap closed by the
  fuel order and the tube's regularity. Chosen: (b), for trial when
  C5 resumes: `rbs1` quantifies over every stage and every value
  above the tube, so (a)'s premises are not at hand there and would
  push a regularity premise into `rbs1` and its users. Reversing it
  costs nothing until (n4)'s readback lands, and after that only that
  file. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-11: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): where the citation sweep of the owner request
  of 2026-11-07 goes in the order of work, now that its precondition is
  met (the sibling repository's high-risk files swept, reported on
  2026-11-11 by another session relaying the owner's approval, with no
  priority set against other work). Options: (a) before C5's remaining
  Norm parts, part by part as `docs/plans/citation-sweep.md` splits it;
  (b) after C5's Norm; (c) one part between each two of C5's. Chosen:
  (a). The sweep looks for defects in landed files' credits and in what
  their headers claim, which `selecting-work.md` ranks above new work
  as it ranks reviews and coherence defects, while C5's Norm restates
  C4's proofs on the next rung, which rule 2 there calls later. A
  part's verdicts are in `docs/sources/citation-sweep.md`. Reversing it
  costs nothing but order: C5's parts can resume at any part boundary.
  Decided under the reversible-decision rule; the owner may overturn it.
- 2026-11-08: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`; the owner may overturn it), extending the entry
  below: `teq_sum` and `teq_id` (`NbePer.v`) also take the reflections
  of a neutral at the two closures related, as `teq_sigma` does at its
  family, and `teq_id` the two ends of the type related, as `teq_path`
  does. Symmetry (`NbePerSym.v`) must move the relation's clauses from
  the left closure to the right, and they read only the left, so
  without these it does not go through; the premises are read by the
  same transitivity step as at `teq_sigma`. Options: (a) add the
  premises; (b) state the clauses over both closures, which doubles
  them and leaves extensionality and irrelevance with more cases.
  Chosen (a), the precedent of C4's Σ. Reversing costs these two
  constructors and the cases of `NbePerIrrel.v`, `NbePerExt.v` and
  `NbePerSym.v`; it stops being cheap once C5's fundamental lemma
  discharges the premises.
- 2026-11-08: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the clauses of C5's completeness model at the
  types C4 lacks, part (n4c) of C5's Norm (`NbePer.v`). `[TNat]` and
  `[TEmpty]` follow `[TBool]`: the same normal form at each stage, with
  a numeral's shape persisting at later stages under its predecessors
  (`nsame`, against (b) a fixpoint on numerals, which would also need a
  neutral clause); `[TUnit]` asks `tstar` at each stage. `[TSum]` and
  `[TId]` ask at each renaming and stage the same head with related
  parts, or the same neutral (`sum_at`, `id_at`), against (c) reading
  them through normal forms, since evaluation keeps `RInl`, `RInr` and
  `RIdPair` values; a head persists at later stages (`cstab`). `[TId]`
  asks, where the pair's cofibration holds, its path constant at `a0`
  (`T_idpair`'s premise), and both `[TSum]` and `[TId]` relate the
  closure a neutral reading holds to the type's own, as `teq_sigma`
  does at a neutral pair's family. Why: each clause is what evaluation
  reads at that former: `vnatrec` at the predecessors, `vsumrec` at the
  payloads, `vidJ` at the path and the neutral's closure. Reversing it
  costs rewriting those constructors and whatever laws of `teq_` have
  been proved over them; it stops being cheap once C5's laws of the
  model (symmetry and transitivity of `teq_`) build on them. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-11-08: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it): the normal forms of C5's Norm,
  part (n1). A composition at `nat`, a sum or an identity type is
  neutral exactly where no equation of `Typing.v` applies to its normal
  tube and base. Options: (a) side conditions on the neutral form that
  exclude those heads, as C4's `ne_com` excludes a constant boolean;
  (b) a value former of the composition at these types, with
  eliminators stuck on it, as C4's circle has `nf_fhcom`. Chosen (a):
  `Typing.v`'s header says the eliminators do not compute on these
  compositions, as at `bool`, and (a) keeps one neutral form for what
  is stuck. A system of normal forms ranges over the clauses of
  C1a-Conj's `Normal.nf`, not C1a's equations, since C5's cofibrations
  have conjunction; a clause with no satisfying substitution is
  `entails [conj C] cbot`. Reversing costs `NormalForms.v` and what
  builds on it; it stops being cheap once part (n2)'s readback builds on
  these forms.
- 2026-11-08: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), extending the entry below:
  `E_idpair` also takes `T_idpair`'s equation under the cofibration,
  which typing its right side needs and which the typing of its left
  side gives only by inverting `idpair a p : TId A a0 a1` through
  `T_conv`, so through injectivity of `TId`. Options: (a) add the
  premise; (b) prove injectivity first, which needs a model. Chosen
  (a), as in the entry below; it costs the premise at the rule's uses
  (`Functionality.v`, `DimConv.v`, `ScontrTyping.v`,
  `TransportTyping.v`, `Examples.v`), and the other stability
  inductions went through unchanged. Reversing costs the rule and those
  uses; it stops being cheap once C5's Norm builds on the rule.
- 2026-11-08: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on C5's equations of `sumrec` on
  an injection and of J on a pair, which took the typing of their left
  side. Typing the right sides inverts `tinl t : TSum A B` or
  `idpair a p : TId A a0 a1` through `T_conv`, and meets injectivity of
  `TSum` and `TId`, which C5 does not have at this stage. Options:
  (a) state the premises of the eliminator and the constructor, as
  `E_fst_beta` does; (b) prove injectivity first, which needs a model.
  Chosen (a), as `docs/plans/c5-safe.md` anticipated: it costs the three
  rules' premises and two examples, and the five stability inductions
  went through unchanged. It makes the equations' premises stronger
  only until injectivity is available, at which point the left side's
  typing gives them back. Reversing costs the rules and `Examples.v`;
  it stops being cheap once C5's Norm builds on these rules.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), extending the entry below: `T_idJ`
  also takes `wf_ty phi Gamma A`, which C5's `DimConv.v` needs for
  `E_idJ`'s equality of `A`, and which the premise on the singleton
  does not give without injectivity of Σ types; adding the premise is
  cheaper than proving that injectivity before Norm. Reversing costs
  C5's rule, `DimConv.v`'s case of J and Examples.v; it stops being
  cheap once C5's Norm builds on the rule.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on the rules of C5 that extend
  the context by a type their other premises do not show well-formed:
  `T_sumrec`, `E_sumrec`, `E_natrec`, `T_idJ` and `E_idJ`, which C5's
  Stab met as goals `wf_ctx` of the binder's type in renaming and
  substitution. Options: (a) add the premises (`wf_ty` of the summands,
  of the motive under `nat`, of the singleton), as C4's `T_lam` takes
  its domain and `E_natrec` has no other source of the motive's
  well-formedness; (b) derive them by a presupposition lemma, which
  needs substitution and so cannot come before these inductions.
  Chosen (a): the added premises are redundant given the
  presuppositions and the other rules stay as they are. Reversing
  costs C5's rule premises, the five inductions' hint sets and
  Examples.v; it stops being cheap once C5's Safe or Norm builds on
  these rules.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on two questions that the
  experiment "Swan's identity type in Cartesian cubical type theory"
  left to C5's plan ([c5-spec.md](../plans/c5-spec.md)). First, C5's
  cofibrations. Options: (a) add conjunction and the equality of
  interprovable cofibrations to C1a, so that C1b to C4 rebuild and every
  induction on cofibrations there gains a case; (b) C5's terms and
  judgments over C1a-Conj's cofibrations, C1a's faces, unifiers and
  face systems restated for them when C5's Norm and Dec need them.
  Chosen (b): it reopens no present cell, and (a) would touch the
  proofs of five rows before C5 has a judgment. Second, J. The
  paper's J is defined by transport and singleton contractibility on
  an element `(α, p)` (MSCS 2021, §2.16, p. 454), but an element of an
  identity type has no projections, so J on a variable cannot be a
  definition. Options: (a) a term former `J_{u.C}(p, c)`, as the
  paper writes it, whose equation with transport and singleton
  contractibility takes the identity type's `A` from its premises;
  (b) the same former carrying `A`, as C4's `com` carries its type,
  so that the equation's right side, whose composition is in `A`, is
  a function of its left side, as evaluation and a deterministic
  reduction need. Chosen (b). The equation applies to pairs only, and
  J's typing is a rule. The directory is `CartesianTarget`, after
  D5's `MLTTTarget`.
  Reversing either costs C5's files only, and stops being cheap once
  C5's Stab builds on them.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on how the experiment "Swan's
  identity type in Cartesian cubical type theory" starts
  (`docs/experiments/swan-identity.md`). Options: (a) add conjunction
  to C1a itself, which every cubical row builds on, so that each
  rebuilds and its proofs by induction on cofibrations gain a case;
  (b) a variant, C1a-Conj, over C1a's dimension terms, with
  cofibrations of its own and C1a's entailment restated with the
  paper's rules for conjunction (MSCS 2021, §2.16, p. 454), and
  equality of cofibrations defined as interprovability, its one rule;
  (c) conjunction only as the comma of hypotheses, as C1a has it,
  which cannot state the cofibration `(α ∧ αt⟨r'/z⟩) ∨ (r = r' ∧ αb)`
  of the identity type's Kan operation (p. 455). Chosen: (b), since it
  answers the question without reopening present cells, and C1a's
  names for cofibrations are shadowed rather than renamed, so the
  restated files read as C1a's. Normal forms in (s2) are disjunctions
  of conjunctions of equations, decided by C1a's unifier on each
  choice of conjuncts. Cost of reversing: the variant's files; it
  stops being cheap once C5's Spec builds on the outcome.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on part (e3d3c3) of
  [c4-dec.md](../plans/c4-dec.md): where C4's checker gets the
  regularity of a closure related to a type, which moving the relation
  to stronger hypotheses needs (a `tsplit`'s branches are checked under
  them), since a stage that makes the stronger hypotheses hold reaches
  the closure through two shifts, which compose only at a regular
  environment (`NbeRegular.v`'s `comp_eq_shift_comp`), and the faces of
  the relation give the regularity only of the closure's instances.
  Options: (i) in `CheckerConvFaces.v`'s `crel_ty_cof`, as
  `CheckerCtxCof.v`'s `crel_ctx_cof` already holds it of a context's
  closures; (ii) in `CheckerCases.v`'s `ty_of`; (iii) a hypothesis of
  `CheckerBool.v`'s `checks`, which every caller supplies. Chosen: (i).
  Why: every site that builds the relation already has the regularity
  (from `crel_ty`, a context's closures or a hypothesis of
  `crel_ty_cof_pointed`), so (i) changes only the patterns that read the
  relation, about twenty, where (ii) changes about ninety of `ty_of` and
  (iii) every call of a check; and (i) drops the regularity hypothesis
  of `CheckerSyn.v`'s `crel_ctx_cof_cons`. Reversing it costs those
  patterns; it stops being cheap once part (e3e)'s recursion builds on
  the checker's statements.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on part (e3d) of
  [c4-dec.md](../plans/c4-dec.md): the form of C4's checker on
  closures. Options: (i) as C3's checker (`CartesianCircle/Checker*.v`),
  deciders by recursion on the syntax, each case deciding a judgment
  (well-formedness, an inferred principal type, a checked type), so
  soundness and completeness are proved case by case at once, and each
  search over fuels, to read a closure back or unfold it, runs only on
  closures whose relation to a type of a typed subterm the recursion
  has already established, which is what makes the search end; (ii) a
  function over fuels with separate soundness and completeness, as
  C4-SNe's `Checker.v`, `CheckerSound.v` and `CheckerComplete.v`, the
  plan's earlier split into (e3d3) the checker, (e3d4) its soundness and
  (e3e) its completeness. Chosen: (i). Why: under (ii) a run out of fuel
  cannot be told from a term that has no type, since a closure's reading
  needs a fuel that no bound computes, so the decider of typing would need
  a further proof that some fuel settles every input, typed or not, while
  under (i) the relations justify each search; C3, whose cases (i) follows,
  is the nearest system. Unlike C3's, the deciders take a context of
  closures, not of types, since a λ's domain read off a closure has no
  syntactic form to extend a context with, and each answers for every
  context and type related to its closures: a term has the type for all
  of them, or for none, with their existence a hypothesis that justifies
  the searches. Reversing it costs the checker's case files; it
  stops being cheap once part (e3e)'s recursion and the certificate (e4)
  build on them.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on part (e3c) of
  [c4-dec.md](../plans/c4-dec.md): how C4's checker reads the head of a
  type it infers and gets parts it can compute with, such as the domain
  that extends the context when it checks a λ against an inferred Π
  type. Options: (i) types as closures `(A, ρ, δ)` of the completeness
  model (`NbeCtx.v`'s `cteq`), the form a code's value already takes
  (`Domain.v`'s `RCode`): the checker's contexts are lists of closures,
  a context extended by the variable reflected at one (`GluingParts.v`'s
  `cvar0`), its inferred types closures, a decoding's head read through
  its code's value at a fuel found by search, closures compared by
  reading them back, and soundness and completeness stated for every
  syntactic context and type related by `cteq` at the identity
  environment, as `GluingPiParts.v`'s `nbety_of_cteq` reads them; (ii)
  a syntactic `whd` that unfolds decodings of code formers, with a
  fragment that keeps the codes in types canonical; (iii) normal types
  as the checker's types, as C4-SNe's checker and McTT's take them;
  (iv) C3's checker with syntactic types, its head views replaced by a
  search for the parts over an enumeration of types, each candidate
  judged by the decision of type equality. Chosen: (i). Why: (ii)'s
  completeness, a decoding equal to a former unfolding to one, needs
  the normalization of C4's reduction, which C4 lacks (its Safe is
  subject reduction and determinism, its Norm by evaluation), and no
  fragment of canonical codes is closed under the substitution that
  gives an application's type, which makes redexes of code variables;
  (iii) fails since normal Glue types and neutral `unglue`s are not
  typed (`NfOf.v`'s header), so a context of normal types is no context
  of the typing judgments that soundness states; (iv) judges each
  candidate only once its well-formedness is decided, the checker's
  own question, on candidates outside the recursion on the input. Under
  hypotheses, a decoding of a system of codes may have a different head
  on each face, and a type that is a Π on every face need not equal one
  Π whose parts are types, since types have no systems: so a term that
  reads the head of a type (an elimination, and a λ, pair, path
  abstraction or `glue` checked against a type) is in the fragment only
  under absurd hypotheses, as C3's checker takes them, or pointed ones
  (`Pointed.v`), read at the stage of their face's unifier
  (`CtxConv.v`'s `has_ty_unifier`); others, compared face by face,
  stand under any. This narrows C3's fragment, whose types have no
  decodings and whose heads `whd` reads under any hypotheses. The
  decider of inference then says whether a term has a type, not which
  syntactic one, since an application's type exists only as a closure;
  the certificate reads only the deciders of well-formedness and of
  typing (`DecCircle.v`). Reversing it costs the checker of part (e3d)
  and its soundness; it stops being cheap once part (e3e)'s
  completeness builds on the checker's closures.
- 2026-11-07: owner request (relayed by another session working for the
  owner), after a sibling repository was found with a header citing a
  textbook theorem whose formal statement proved only one step of its
  proof, at a single point, with hypotheses the book derives: "This is
  very concerning and we need to schedule a wholistic review to detect
  similar cases." For this repository the owner chose a permanent review
  check now (`reviewing.md`, `review-checklist.md`): a header or comment
  that cites a numbered result states the same result or names each
  difference, the cited statement read in the source, and a map cell's
  state covers only what the formal statement proves. New and changed
  files get the check from now on; the sweep of the files already
  citing numbered results waits until the sibling's high-risk files are
  swept, and uses what that sweep learns (one backlog line).
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on part (n4f3) of
  [c4-norm.md](../plans/c4-norm.md), the last: how C4's Norm states normalization under
  cofibration hypotheses. Options: (i) the plan's normal trees, after C2's and C3's
  `NormalTrees.v`, a term equal under the hypotheses to a tree of systems with normal forms at
  its leaves; (ii) face by face, as C2-Plain's `FaceNormalization.v`: on each consistent face of
  the hypotheses, the instance at the face's unifier related by `nf_of` to its normalization,
  and shared by equal terms; (iii) a tree related to the term leaf by leaf by `nf_of`, a new
  relation. Chosen: (ii), since C4's normal forms are related to terms by `nf_of`, not equal to
  them (a normal Glue type is not well typed), so (i)'s equation does not hold, and C2-Plain met
  the same obstacle and took (ii); (iii) would add a relation that nothing reads. Reversing it
  costs `FaceNormalization.v`'s statements and the map's Norm cell for C4, whose wording names
  faces; a tree of (iii) would build on (ii)'s faces. It stops being cheap once C4's Dec reads
  the faces.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on part (n4d7b3d3b) of
  [c4-norm.md](../plans/c4-norm.md): how to prove `GluingS1indStuckIh.v`'s hypothesis `HP`, the
  `s1ind` of the variable related in the model to `s1ind_comt`'s reading. Options: (i) the plan's
  untested route, NbeS1indGlue.v's `cper_s1ind_hcom` applied to `HP`'s reading directly, which
  asks its premises along trivial directions and at the stuck stages afresh, as NbeS1indSide.v
  proves them for `s1var` from NbeS1indCom.v's instances; (ii) the model's own result for
  `s1var`, NbeS1indSides.v's `s1v_sides_one`, with its inductive hypotheses discharged by
  `s1vrel_hcom_holds`, read at NbeSemS1indCong.v's `s1bsub` as `csem_s1ind` reads `s1var_rule`,
  and moved to `HP`'s reading along cofinal and similar environments. Chosen: (ii), since every
  premise of (i) is already proved inside the model's induction, and what (ii) adds is only
  moves of computations, which the collection has lemmas for. Reversing it costs the two
  lemmas `s1var_side` and `s1ind_side_term` and the move of part (n4d7b3d3b3), none of which
  a headline theorem states; it stops being cheap once (n4d7b3d3b3) lands on it.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on part (n4e7e6c2) of
  [c4-norm.md](../plans/c4-norm.md): where the validity of a line comes from in the induction on
  the level that gives C4's Kan predicate at every closure. Options: (i) from a composition's
  premises, `gp_self` and `gp_rel`; (ii) the predicate at the levels below asked only at valid
  lines (`gkanv`), each site that applies it showing its line valid; (iii) a field of validity in
  `gcom_prem`. Choice: (ii), the plan's fallback. Why: (i) fails, since `gp_self` relates the line
  under no renaming and `gp_rel` only at renamings into well-formed contexts, and C4's model is not
  Kripke in renamings (NbePerRen.v), so neither gives the equality at every renaming that `kvalid`
  asks; (ii) has three sites, a line of codes' decodings and its `is_equiv` line, valid from the
  codes' relation at the universe, which is Kripke in renamings, and a rule's line, valid by its
  completeness; (iii) would ask validity at every premise the Kan cases build for a former's parts.
  Reversing costs the hypotheses of fourteen files and the three sites; it stops being cheap once
  the fundamental lemma (n4f) builds on `gsem_T_com`.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on part (n4e7e6b) of
  [c4-norm.md](../plans/c4-norm.md): how the Kan predicate's induction in C4's gluing gives a
  decoding line its equality at every renaming and stage, which `unat_of_teq` asks. Options:
  (i) `teq_` under renamings, after `teq_shift`; (ii) the motive asking its lines equal to
  themselves at every renaming and stage. Choice: (ii). Why: (i) fails by induction at
  `teq_glue`, whose clauses quantify over stages and over computations at the closure's own
  environment, not renamed ones, so a renamed derivation's clauses are not the original's; under
  (ii) an instance's line is valid by the completeness model, and the parts' lines are valid
  from the line's, the type formers' clauses quantifying over renamings and stages. Tested:
  `GluingKanMotiveValid.v`'s motive holds at the leaves with no hypothesis. Untested: the parts'
  lemmas over valid lines. Reversing costs that file and the restated parts' lemmas; it stops
  being cheap once (n4e7e6c) builds on it.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on where the Kan predicate's induction in C4's gluing
  (part (n4e7e6) of [c4-norm.md](../plans/c4-norm.md)) gets the naturality (`unat`) of the code a
  decoding line reads, which `gkan_el_code` asks and `GluingKanMotiveLeaves.v` leaves as a
  hypothesis. The plan had it from the universe's `urel`, untested. Options: (a) from `urel`, which
  holds only of a typed code, so the motive would carry the line's typing at every part;
  (b) from the line's own equality in the completeness model at every renaming and stage of its
  environment. Choice: (b). Why: it reads only the model's equality, by which the
  motive already relates its lines, where (a) carries typing through every part. Tested: `NbeUnatOfTeq.v`'s `unat_of_teq`
  holds so. Untested: how the motive gives the equality at every renaming, part (n4e7e6b), since
  `teq_` has no law under renamings. Reversing costs that file; it stops being cheap once
  (n4e7e6c) builds on it.
- 2026-11-07: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on how `gkan_glue_off` in C4's gluing
  (part (n4e7d3b3) of [c4-norm.md](../plans/c4-norm.md)) relates a composition's value
  to the value of `com_glue`. It revises the route of the entry of 2026-11-06 on a composition
  at a Glue line off its cofibration, which moved the value along the model by `gk_left_l`.
  Options: (a) keep `gk_left_l` and restate what it reads (`ic_kan`, the composition in `T` at the
  on-stages) as relations; (b) read it from the ties, since `gcom_tie` ties the composition and
  `gl_com_glue_at` ties `com_glue` to terms equal by `E_com_glue`, so `gtie_cper` relates the values.
  Choice: (b). Why: it asks no model predicate, as `gcom_rel_base` already does. Tested:
  `gkan_glue_off` holds so, with `gglue_parts_kan` holding gluing's predicates only. Reversing costs
  restating `gk_left_l`'s premises as relations; it stops being cheap once (n4e7) supplies the
  record.
- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on where C4's gluing gets a
  composition's relations in the model, part (n4e7) of
  [c4-norm.md](../plans/c4-norm.md). Commit 86d8a8c7 left `cvalid` of the closure as a
  hypothesis for the induction to supply. Options: (a) carry `cvalid` of the closure down the
  induction, for which no supply was found at a decoding's abstraction: its closure comes from a
  code's value, the premises of `teq_el_l` and the fields of `urel` were read and relate no code inside
  it at a universe, and the Kan clause `ucl` speaks of the whole abstraction, not its parts, so it seems
  to need a hereditary clause in the universe's relation, reopening the model's code rules, not tried; (b) read them from the composition's instance, whose line is
  typed, so `cvalid_wf` makes it valid and Kan against any closure on the right, as
  `gtie_com_of_ckan` asks. Chosen (b). Tested: `gkan_tie_all` holds at every regular closure, and
  `gcom_self` gives `gp_com` from the fields the tie reads. Untested: `gp_com_tube` and
  `gp_com_base` by the same route, dropping the `ckan_at` of the parts' predicates, and `gkan_el_code`'s
  `ckan_at` and `el_code_cper` through the instance; `el_rel`'s `unat` is not touched by this. Reversing
  costs `gkan_tie_all` and `gcom_self`, and later the removals built on them. It stops being cheap once
  the parts' predicates lose their `ckan_at`, (n4e7d) of the plan.
- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on how `coe_is_equiv` in C4's
  gluing (part (n4e6c) of `docs/plans/c4-norm.md`) meets the coercion at
  `is_equiv`'s line. Options: unfold the line and compose `gkan_pi`,
  `gkan_sigma` and `gkan_path`'s parts, as the plan said; or read the
  coercion from the predicate at the level below, `GK` of (n4e6), since
  the line is glued at level `j`. Choice: the second. Why: `is_equiv` is a
  type at level `j`, so `GK` gives `gkan` at it directly, and `gl_coe_fun`
  takes the same hypothesis, so the case needs no parts of the formers'
  cases. Tested on `coe_fun` (`GluingCoeFun.v`, whose coercions read
  `gcoe_line` from `GK`); not tested at `is_equiv`'s line, parts (n4e6c2)
  and (n4e6c3). Reversing costs those two parts' proofs of the coercion.
  It stops being cheap once (n4e6d)'s `com_u` case reads them.
- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"; the owner may overturn it), on how `icom_glue` in C4's gluing
  (part (n4e5e) of `docs/plans/c4-norm.md`) meets a line whose cofibration
  `a'` only entails the code's both ways. Options: carry `a'` in the term
  and cross to `csubst delta (csubst1 r' c0)` by `E_glue`, `E_com`,
  `E_split` and `E_unglue`, as the plan said; or state `gl_icom_at` at the
  line with `a' := csubst (dup delta) c0`, as C3's `glued_icom_glue_eval`
  does, leaving the case one step by `TE_glue`. Choice: the second. Why:
  `gglue_parts` holds `a'` only in its two entailments, which hold
  trivially at that cofibration, and the substitution law then makes the
  term's cofibration the closure's, so the theorem needs no congruence of
  the terms. Not tested: the move in the case, part (n4e5f), which also has
  to bring `com` at `a'` to `com` at the code's cofibration. Reversing costs
  one file's theorem. It stops being cheap once (n4e5f)'s case reads it.
- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on what a Glue type's parts hold of its equivalence, C4's Norm part
  (n4e5c4) ([c4-norm.md](../plans/c4-norm.md)), found planning it. It revises
  the entry of 2026-11-05 on what those parts hold for `gtie`, and overturns its
  ground for rejecting `gtie` of the whole equivalence. `gl_contr_extend` asks
  `gtie` of a contraction, `app (snd f') v`, and the parts held only the
  function's (`gfun_tie`), which says nothing of the second component; reading a
  normal form (`gequiv_nf`) does not give it, since no lemma relates a value to
  the evaluation of its readback. Options: (a) `gglue_parts` holds the type related
  to `equiv T B` and `gtie` of the whole term (`gequiv_tie`), replacing the
  function's, which `gglue_parts_fun` reads from it; (b) hold both, stating the
  function's twice; (c) drop the ties from `gcom_prem` at these lines, which `gkan`'s
  cases read at every former. Chosen (a). The entry of 2026-11-05 held that the
  whole moves along `glu_agree` only given an equivalence closed under renaming,
  and took that closure as missing. `teq_sigma` holds its parts at every renaming,
  so a Σ type is so closed (`teq_sigma_cteq_fam`), and `gequiv_tie_agree` moves the
  whole as `gty_tie_agree` moved the function. The supply (`gglue_on_fun`) already
  had the whole from typing. `gequiv_nf` stays: reification at the equivalence could
  now replace it, which no decision waits on. Tested: `make verify` with every move
  and reader of the clause. Untested: reading the tie of a contraction, part
  (n4e5c4b). Reversing costs this clause and its moves, and leaves
  `gl_contr_extend`'s `Yc` unsupplied; it stops being cheap once (n4e5c5) reads the
  contraction's tie. Decided under the reversible-decision rule; the owner may
  overturn it.

- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how gluing reads a composition at a Glue line off its cofibration, C4's Norm part
  (n4e5) ([c4-norm.md](../plans/c4-norm.md)). Evaluation reads such a composition stage by stage,
  as composition in `T` where `∀z.α` holds and as `com_glue` elsewhere. Options: (a) C3's split by
  stage (`GluingComAtGlue.v`, `GluingGluePartAt.v`), which reads its relation at each stage; (b) move
  the composition along the model to `com_glue`, as `NbeKanGlue.v`'s `gk_left_l` relates them, since
  C4's clause (`gglue_tm`) asks only the `unglue` at one stage and later stages go through `gl`. Choice:
  (b), not yet tested, with the on-cofibration case apart as `gkan_glue_on`, since a line's instance
  need not be a Glue type there. Why: it spares a counterpart of `GluingGluePartAt.v`, and the model
  already has the relation. Reversing costs a new file after C3's and a change to (n4e5f) only; it
  stops being cheap once (n4e5f) lands on it. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on where a line's relation to its closure lives, C4's Norm part
  (n4e4e) ([c4-norm.md](../plans/c4-norm.md)), found planning it. Under `com_path`'s
  `plam` the inner tube holds the path's endpoints, whose ties to the closure's
  endpoints `gcom_prem` could not give: a normal form does not say which term a tube's
  end is related to. Options: (a) `gpath_parts` holds the endpoints' ties, which moving
  along `glu_agree` cannot carry without the relation; (b) `gpath_parts` holds `gty_rel`
  of the path line, which `glu_agree` cannot carry either, since a path's `teq_path` has
  parts only at stages and so no `cteq_fam` follows under a renaming; (c) a law of `cteq`
  under renaming, a new theorem over every clause of `teq_`; (d) `gcom_prem` holds
  `gty_rel` of the instance's line ([gp_rel]), the rule `T_com` giving it from
  `genv_line` and `genv_ty_rel`. Chosen (d): each builder has the relation at hand, at a
  Π or Σ part from the parts of `teq_pi` and `teq_sigma`, at a decoding's abstraction
  from `unat` of the code line, and it spares `gkan_tie`'s separate premise, revising
  the sentence of the entry below that `gkan_tie` takes `gty_rel` of the line: it now
  reads it from `gcom_prem`. A cost, tested in building it: `gkan_el_code` asks `unat`
  of the code line, since `teq` at a decoding relates the codes it reads under no
  renaming, and (n4e7) must give it from the universe's `urel`. Untested: the path case
  itself, (n4e4e2). Reversing costs the field, its bullet in each builder
  (`GluingKanFill.v`, `GluingKanStage.v`, `GluingKanPiLine.v`, `GluingKanPiFam.v`,
  `GluingKanSigmaSnd.v`, `GluingKanSigmaFst.v`, `GluingKanCode.v`) and the premise on
  `gkan_el_code`; it stops being cheap once (n4e7) reads the field. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on an argument's tie in composition at Π and Σ lines, C4's Norm part
  (n4e4c) ([c4-norm.md](../plans/c4-norm.md)), found building it. `gfam` and
  `gpi_tm` ask `gtie` of an argument, and the argument under `com_pi`'s `λ` is a
  filler of the coercion, whose tie relates the composition at the instance's line
  under the context's environment to the composition at the closure: the model's
  Kan predicate across two lines, which neither `gkan` nor `gcom_prem` gives, and
  which `ckan_line` gives only for two substitution instances of a type in one
  context. Options: (a) `gkan` also concludes the tie, proved case by case, which
  at Π reads the instance's line, of no known head; (b) a predicate `gkan_tie` at the
  closure, read by the cases of `gkan` and proved apart, from the closure's Kan
  predicate against any right side, as `ckan_at_el_any` and `ckan_at_con_any` already
  are, by the induction of (n4e7); (c) restrict `gkan` to lines that are instances
  of the closure, which fails at a decoding, whose abstraction is no such instance.
  Chosen (b): it separates a question of the model from gluing's cases. `gkan_tie`
  takes `gty_rel` of the line, since normal forms do not say it, and `gfam` holds it
  of a domain. Untested: that the Kan predicate against any right side holds at every
  former with parts that are not decodings, part (n4e8), generalising
  `NbeKanPiAny.v`. Reversing costs the hypothesis `gkan_tie` in `GluingKanPiLine.v` and
  what reads it; it stops being cheap once (n4e8) lands. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-06: owner decision (relayed by another session working for the
  owner, whose proposal the owner answered "Yes and strip the lines in one
  commit"): file headers no longer carry a `Dependencies:` field. It
  repeated the imports directly below it and had drifted: the relay measured,
  at c3861f1a, 1,398 header entries naming a module the file does not
  import, in 845 files, and 1,594 imported modules missing from their
  headers, in 87 files. The requirement goes from `file-layout.md`, its
  checks from `check_standards.py`, and the step from the import policy in
  `reviewing.md`. `System:`, `Layer:` and prose saying that a file re-exports
  a module stay.
- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the induction of C4's composition in gluing, part (n4e) of
  `docs/plans/c4-norm.md`. C3's `glued_com_at_all` goes by the size of the
  line, which fails at `TEl` of a code: its decoding has any size. Options:
  (a) a lexicographic measure on level and size, which fails since
  `glu_el` holds the decoding at the same level; (b) a Kan clause in
  `guniv_tm` at the decodings of a code's reading, as the completeness
  model's `ukel`, which reopens the code rules of (n4d8a) to (n4d8e), each
  then proving Kan; (c) induction on the line's derivation in `glu_`, whose
  `glu_el` and `glu_glue_on` hold the decoding's and the `T`'s derivations
  as subderivations. Chosen: (c). Its motive cannot be about the derivation's
  own type, since `com_pi` composes in `B[F]` under `rho`, not in `B` under
  `F` consed to `rho`, and evaluation reads the syntactic line: it quantifies
  over syntactic lines related to the derivation's closure in the model
  (`cteq`, or `clsame` if inverting `cteq` at a part costs more), and concludes
  at the identity stage, each later stage taking the line's derivation at
  that stage. `gl_model` and `glu_agree` move the result along the model.
  Untested: the inversions at Π and at a decoding, until (n4e3) and (n4e4).
  Reversing costs what is built from (n4e2) on, since (n4e1) depends on no
  induction; it stops being cheap once (n4e4) lands. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-06: owner request (relayed by another session working for the
  owner): "I want to gradually approach perfection through review. [...]
  clean up the worst offenders now and then make it a policy to check
  during review that each file [imports] exactly what it needs and
  nothing else." The owner wrote "ports"; the relay reads "imports". The
  policy is a review check, not a script (`reviewing.md`,
  `review-checklist.md`), since telling takes a compile.
- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), revising the entry below that chose option (d), on `unglue`.
  That entry has an eliminator read the parts its argument's clause names,
  which serves `app`, `fst`, `snd` and `papp`, whose terms name no part of
  their type. `unglue a f g` names its cofibration and equivalence, and
  no inversion of type equality relates them to the clause's: its
  instance is not the `unglue a' f' g` that the clause glues. Options: (a)
  `gsem_T_unglue` and `gsem_T_glue` take the judgments of `B`, `T` and `f`
  and state the clause at the instance's own parts (`gglue_at_parts`),
  with `T_unglue` taking the Glue type's formation as `T_glue` does and as
  C2-Plain's does (decision of 2026-11-01), and the fundamental lemma's
  motive at `wf_ty` holding a Glue type's parts' judgments, `W_glue` being
  the only rule at a Glue type; (b) a clause asking `unglue` at every
  naming of the type as a Glue type, which reflection cannot supply for a
  neutral, whose reification needs `f'` glued; (c) a hereditary motive on
  `has_ty`, rejected in the entry below for the same reason as there.
  Chosen: (a). `GluingGlueRules.v` proves both rules so; the rule's change
  is part (n4d6p) of `docs/plans/c4-norm.md`. The rules' judgments stay the
  same relation, so no headline changes in content. Untested: the motive,
  until (n4f). Reversing costs the premise's uses and restating the two
  rules; it stops being cheap once (n4f) reads the premise. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), revising the entry below on where C4's gluing gets the
  family of an eliminator. Building that entry's option (a) showed its
  cost: `Presupposition.v` imports the Kan typing files, which apply
  `LibCubical`'s lemmas to the rules premise-free, so premises on `T_fst`
  and the others have no premise-free form before it, and the library
  lemmas (`has_ty_fst_equiv` among them) would gain premises across C1c,
  C2, C3 and C4. A copy of the judgments fails at `T_conv`, whose
  validity reads an equality's right side. Options now: (a) as below,
  with that cost; (d) `gsem_tm` holds a term at some type glued to the
  closure, not at its instance type. An eliminator then reads the parts
  its argument's clause names, and needs no judgment at the family: the
  argument, glued at a type glued to the domain's closure, is glued at
  that clause's domain, since two types glued to one closure are equal
  (`gl_at_type`), and the result is glued at that clause's instance.
  The instance type is recovered where its own judgment holds
  (`gsem_tm_inst`), which soundness has from a type's well-formedness by
  presupposition. Only introductions must name a type: `T_lam` needs the
  family's judgment and `T_plam` the line's, which their premises do not
  give, since a term's judgment no longer gives its type's. Chosen: (d),
  with those two rules taking those premises, part (n4d4p) of
  `docs/plans/c4-norm.md`, whose use in `LibCubical` is three sites, and
  each system's instance a wrapper. Untested: that the rest of (n4d) to
  (n4f) go through at the weaker judgment; `gsem_T_app` is its first
  test. Reversing means restating each rule at the instance type, with
  (a)'s cost; it stops being cheap once (n4f) reads the judgment. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-11-06: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on where C4's gluing gets the family of an eliminator.
  `T_app`, `T_fst`, `T_snd`, `T_papp` and `T_unglue` premise only the
  typing of their argument. Gluing's rule at each reads the instance's
  parts (`gl_pi_app` takes a `gfam` of the instance's `T2`, and every
  conclusion names it), which only a semantic judgment at the family
  supplies: the clause at `TPi A B` names other parts, which no
  inversion of type equality relates to these (decision of 2026-11-05
  on the parts' stages), so `gsem_tm` at the Π type does not give it.
  C3 needs no such premise, since its shapes read the type's syntax.
  Options: (a) the rules take the family's well-formedness as premises,
  as McTT's `wf_app`, `wf_fst` and `wf_snd` do
  (`theories/Core/Syntactic/System/Definitions.v` at `2643df3`),
  admissible by `Presupposition.v`, as C2-Plain's `T_unglue` of
  2026-11-01; (b) keep the rules and carry a hereditary motive, as the
  completeness model's `cv_ty` does, which `T_conv` reaches only through
  a semantic reading of both sides of every rule of equality; (c) a
  copy of the judgments with the premises, which needs its own
  presupposition. Chosen: (a), a few premises against an induction over
  every rule of equality. The rules' judgments stay the same relation,
  so no headline changes in content. `gsem_T_app` takes the family's
  semantic judgment as a premise, so part (n4d4b) changes no rule; part
  (n4d4p) of `docs/plans/c4-norm.md` does. Reversing costs (b)'s
  induction and the premises' uses; it stops being cheap once (n4f)'s
  fundamental lemma reads the premises. Decided under the
  reversible-decision rule; the owner may overturn it. Revised by the
  entry above, the same day.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the glued substitutions and semantic judgments of C4's Norm
  part (n4d3) ([c4-norm.md](../plans/c4-norm.md)). What a substitution holds:
  (a) `csub_per` from the context's environment to the closure's at every
  stage and renaming, as the plan said; (b) `gtie` of each variable's term.
  Chosen (b): `gtie` already quantifies over stages and renamings and moves by
  its laws, and `csub_per_of_tie` gives (a) from it. Levels, whose place C3's
  shapes hold: (c) one level for both judgments, before the substitution; (d)
  one level for a type, since `glu_pi` asks one level of its family, and for a
  term a level at each substitution, since a variable's entry has its own.
  Chosen (d), a derivation at another level being got from the model by
  `gl_model` and `glu_of_teq`. A weakened type's closure is not its closure,
  which C3's shapes ignore; `gl_model` crosses by the model's `cteq_ty_ren_l`.
  Untested: (n4d4)'s rules read (b) and (d). Reversing costs `GluingEnv.v` and
  `GluingSemantic.v`; it stops being cheap once (n4d4) builds on them. Decided
  under the reversible-decision rule; the owner may overturn it.

- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on a Glue type's equivalence under reification, C4's Norm part
  (n4d2c3) ([c4-norm.md](../plans/c4-norm.md)), found planning it. A normal
  Glue type keeps the equivalence's normal form at its faces. That came from
  reification at `equiv T B`, which, once `greif` takes `gtie` of the term,
  asks `gtie` of the whole equivalence, through its second component; the
  entry below keeps only the function's in `gglue_parts`, since the whole does
  not move along `glu_agree`. Options: (a) `gglue_parts` holds the normal form
  itself, the closure's equivalence reading back to a normal form of the term
  (`gequiv_nf`), which moves along related equivalences by `cper_crb` and under
  renaming by the readback's own law; (b) reification at Σ asks `gtie` only of
  the first projection, which does not pass under a binder of the second
  component; (c) hold `gtie` of the whole equivalence, the option the entry
  below rejected. Chosen (a): it replaces `greify`, and `grr_glue` no longer
  asks reification at the equivalence. Tested: every move of `gglue_parts`, and
  reflection and reification at a Glue type reading it. Tested on 2026-11-06 by
  `gsem_W_glue` (`GluingGlueForm.v`), which supplies it by reification at the
  equivalence, with `gtie` of the term from its typing (`genv_tm_tie`), so the
  fundamental lemma is not needed for it. Reversing costs
  `GluingEquivNf.v` and the conjunct in the moves of `gglue_parts`, and puts
  `greify` back; it stopped being cheap once (n4d6c) read it. Decided under the
  reversible-decision rule; the owner may overturn it.

- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on what a Glue type's parts hold for `gtie`, C4's Norm part
  (n4d2) ([c4-norm.md](../plans/c4-norm.md)). The entry below left a Glue
  type's `unglue` untested, through `cper_unglue_rel`, which relates the
  context's Glue type to the closure's. Options: (a) `gglue_parts` holds that
  relation at every stage and renaming, as `cper_unglue_rel` asks; moving it
  along `glu_agree` then needs the Glue types related at renamed closures,
  and `teq_glue` quantifies over stages only; (b) it holds `gtie` of the
  equivalence, which moves along `glu_agree` only given an equivalence closed
  under renaming, through its second component; (c) it holds, at each stage
  where the cofibration holds, `gtie` of the function at its Π type and that
  Π type related to the closure's: off the cofibration `unglue` reads
  `vunglue` at any closure (`cper_cung_glue_l`), so nothing relates the Glue
  types, and `teq_sigma` holds the Π type at every renaming. Chosen (c):
  `GluingTieGlue.v`'s `gtie_unglue` proves the crossing from the function's
  `gtie`, taken as a hypothesis, and this supersedes the entry below's
  `cper_unglue_rel`. Untested: moving (c) along `glu_agree`, part (n4d2b).
  Reversing costs that one hypothesis until (n4d2c) lands; it stops being
  cheap once (n4d2c)'s clauses are read by (n4d3). Decided under the
  reversible-decision rule; the owner may overturn it.

- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how gluing supplies a type's reading, C4's Norm part (n4d)
  ([c4-norm.md](../plans/c4-norm.md)), found planning it. `tyof` asks that
  a type read in its context's environment as its closure does (`nbety`).
  A glued substitution relating its terms to the closure's environment in
  the completeness model (`csub_per`) gives that, but extending it under a
  binder by a term `b` glued to `x` needs `b` under that environment related
  to `x`, and gluing relates them only through normal forms, which do not
  say that a family reads alike at the two. Options: (a) `gbase` holds the
  relation, so that reflection proves it of each neutral, by an induction
  on `ne_of` through every elimination; (b) the clauses ask it of their
  arguments as a premise (`gtie`), and reification takes it of the term and
  passes it down its eliminations, while reflection needs none: at a
  syntactic term the model's fundamental lemma supplies it, and at the bound
  variable a relation of the domain to the closure, which `gfam` holds at
  every stage and renaming; (c) as (b), with that relation in `tyof`, which
  would move along a derivation only given a closure of the model under
  renaming, which the collection does not have. `teq_pi` quantifies over
  renamings, so `gfam` moves without that closure. Chosen (b): no induction
  on `ne_of`, and it asks nothing of the neutrals. Tested so far only by its
  laws (`GluingTie.v`, `GluingTieLaws.v`) at application, the projections,
  path application and the variable. Untested: the clauses' change, part
  (n4d2), and a Glue type's `unglue`, whose relation crosses to the closure
  through the equivalence's and `cper_unglue_rel`. Reversing costs those two
  files until (n4d2) lands; it stops being cheap once (n4d3)'s semantic rules
  read the clauses. Decided under the reversible-decision rule; the owner may
  overturn it.

- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the Σ clause in C4's gluing
  ([c4-norm.md](../plans/c4-norm.md), (n4c5c)). `gsigma_tm` asks the
  second projection glued at the family at the first projection, which
  needs that first projection glued at every later stage (`gout`);
  reflection reads a computation at the identity stage alone. Options:
  (a) make that part conditional on `gout`, at every renaming, as C3's
  clause at Σ is, with reification taking `gl` beside the relation, as
  C3's takes `glued`, so `gl_fst` supplies `gout`; (b) keep the clause,
  and state reflection of a computation neutral at every stage, each with
  its own normal form, at a type glued at every stage, which every case
  must then read through other parts at every stage and which restates
  `no_app`'s readback at each; (c) drop `tyof` from the term relation of
  the family's instance, which `nf_of_unique_all` and every clause's
  `gbase` read. Chosen (a): the smallest change, and C3's form, whose
  proof (n4c5) follows; (b) is the fallback. The renaming quantifier is
  needed since a `gout` at a renamed context does not rename back, and
  the argument is any computation pointwise equal to the renamed first
  projection, so that the family's index needs no move. Untested until
  (n4c5c) lands. Reversing costs the Σ cases of the `Gluing*.v` files
  named in the map's defect, and stops being cheap once (n4d)'s semantic
  rule for pairs builds on it. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-05: owner request, relayed by another session, on
  `pitfalls.md`, which had grown to 1,160 lines. Consolidate it once, in
  one commit with no `.v` changes; search it before adding to it, as its
  header says; and each review consolidates its one section consolidated
  longest ago, as `reviewing.md` says. No script checks it, since whether
  two entries describe one trap takes judgment.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the circle's clause in C4's gluing
  ([c4-norm.md](../plans/c4-norm.md), (n4c3)). As it stood, `gs1` read a
  stuck composition's tube and base fuel by fuel, each fuel with its own
  terms, so it could not follow two computations `s1per` relates, which
  agree only from some fuel on, and the agreement of two derivations'
  relations failed at the circle. A clause closed under cofinal readings
  at the identity stage alone fails too: `csnd` reads the first projection
  at every stage. Options: (a) state `gs1` over computations, a normal
  form read from some fuel on (`crnf`) or a stuck composition (`chcom`)
  with its tube and base glued at their stages, after the model's
  `s1per`, one term per computation; (b) keep the per-fuel clause and ask
  the agreement only at pointwise equal computations, which leaves the
  path endpoints of the decision below unmet; (c) add closure under
  `s1per` as a clause, which makes reification read an arbitrary related
  computation, and so restates (a) with an extra step. Chosen (a), since
  `gs1_per` then goes by induction on `s1per` (`GluingS1Per.v`), and the
  clause's other laws carried over to it. Untested
  until (n4c5) reifies at the circle, where `gs1_nf` and `gs1_hcom` must
  give `nf_of`. Reversing costs `GluingS1.v`, `GluingS1Per.v` and the
  circle's cases in the `Gluing*.v` files; it stops being cheap once
  (n4c5) builds on it. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the parts' stages in C4's gluing clauses
  ([c4-norm.md](../plans/c4-norm.md), (n4c)), the question the plan left
  for reflection to read. As they stood, a Π, Σ or path clause held the
  type's parts at the identity stage alone, and a Glue clause its `B` at
  one stage and no relation of its cofibration to the closure's. Reading
  C3's cases against them: readback under a binder reads a part at every
  later stage (`nf_plam`'s premise is the line under a fresh dimension);
  `gl` at a later stage gives other parts by its own existential, and
  nothing relates them to the first without inversion of type equality;
  and `nf_glue` and `no_unglue` need the type's cofibration entailing the
  closure's both ways. Options: (a) hold the parts at every later stage
  in the clause, with the cofibration's entailments, and relate two
  stages' parts by `nfty_of_unique`, since both read the closure; (b)
  prove injectivity of type formers first, which needs normalization, the
  result this part leads to; (c) restate the clauses by C3's shapes, which
  the decision on the family's form reversed. Chosen (a). The fundamental
  lemma supplies it, each part being valid at every stage and renaming,
  and `teq_glue` already has `B` at every stage, so `glu_of_teq` is
  unchanged but for that case. Untested until (n4c4) proves reflection
  and reification on them. Reversing costs the clause laws of the
  `Gluing*.v` files; it stops being cheap once (n4d) builds on them.
  Decided under the reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how reflection at a path type reaches its endpoints in
  C4's gluing ([c4-norm.md](../plans/c4-norm.md), (n4c)). A neutral path
  at `d0` reads its type's endpoint at one fuel less, so it is related to
  the endpoint's computation in the model without being pointwise equal
  to it, and at a universe `glu_ext` cannot move a code's environment
  across that. Options: (a) relations of two derivations at closures the
  model relates agree on pairs it relates, after McTT's
  `glu_univ_elem_per_univ_typ_iff` (`Soundness/LogicalRelation/Lemmas.v`
  at `2643df3`); (b) the path clause asks its endpoint
  at every computation related to it, which only moves the same theorem
  to the fundamental lemma; (c) `E` closed under cofinal readings, which
  needs the same induction over a new relation of environments. Chosen
  (a), because `T_conv` in the fundamental lemma needs it anyway, moving a
  glued term between the closures of two equal types. It is stated for
  two given derivations, not as one relation at both closures: a Glue
  clause reads `unglue` through its own closure, so the two relations
  agree only on related computations. Untested until (n4c3) proves it.
  Reversing costs that part alone until (n4c4) uses it. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): Σ's clause in C4's gluing family asks the first
  projection in the completeness model at every renaming, not only at the
  identity (`gsigma_tm`). Renaming the family needs `cper` at the renamed
  closure, and `teq_` has no closure under renaming: `teq_ren` takes the
  derivation at the renamed closure as given, and `teq_glue`'s premises
  over arbitrary computations do not follow from the same premises at the
  original closure, since not every computation is a renaming of one.
  Options: this clause; or the same as a general renaming of `teq_`, which
  looks false by induction for that reason (read off the definitions, not
  attempted). Chosen since `teq_sigma` holds its `RA` at every renaming, so
  reflection can supply the stronger clause; (n4c) and the fundamental
  lemma are its test. Reversing costs `gsigma_tm`'s uses in `GluingMove.v`,
  `GluingExt.v` and `GluingFamilyRen.v`, about 40 lines, until (n4c) and
  (n4d) build on it. Decided under the reversible-decision rule; the owner
  may overturn it.

- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`): the form of C4's gluing family `glu_`. The relation
  `gl` names the type, as C3's `rglued` does, and a clause holds a type's
  parts as an existential, so that no inversion of type equality is needed;
  `creg c` sits in `gbase`, since Glue's clause at a computation that is
  not regular breaks equality of computations; `cper` guards the family's
  members and is asked again in the clauses, Σ's asking it at the first
  projection, rather than being held in `E`; and the laws of `GluingExt.v`
  are proved together, since Σ's clause compares members at the first
  projection, which asks extensionality and irrelevance of each other.
  Reversing any of them costs `Gluing.v`, `GluingMove.v`, `GluingExt.v`,
  `GluingFamilyMove.v` and `GluingLevels.v`, about 1000 lines, and whatever of (n4c) has been written
  over them. Not yet tested against reflection, which is (n4c)'s test of
  them. Waits on no one.

- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), reversing point (1) of the decision below on C4's Norm part
  (n4b3) ([c4-norm.md](../plans/c4-norm.md)): how a level reads lower
  ones. Reading the clauses for reflection, which that decision left
  untested, shows the step-indexed form cannot carry it. At the closure
  `TPi (TPi TBool TBool) TBool` at level 1, the Π clause asks, at level
  0, that for any `x` glued to `b` at `TPi TBool TBool` the computation
  `capp (creflect ...) x` be glued to `app u b` at `TBool`. Level 0
  asks nothing of `x` at a Π closure, while its clause at `TBool` asks
  that the reading, which holds `x`'s readback, be a normal form of
  `app u b`. So `x` may read as anything, and reflection is false there.
  This is an argument on the definitions, not a mechanized refutation.
  Options to repair the form: (i) make level 0 trivial, as C4-SNe's is:
  the same failure one level up, with the domain two levels deep; (ii)
  ask reflection only of levels above a closure's depth: at
  `TPi (TU 0) (TEl (var 0))` the family's code may be arbitrarily deep,
  so no level serves; (iii) bound the fuel a clause reads by the level:
  a computation's value at fuel `m` is not below its value at a lower
  fuel, which is what stepping down a level would read, so reification
  loses the reading it has; (iv) option (b) of that decision, an
  inductive family indexed by the closure and the relations it defines,
  as `teq_` and McTT's `glu_univ_elem_core` are, whose induction reaches
  every level and argument and which needs an irrelevance lemma. Chosen
  (iv); (i) to (iii) are from reading the definitions, not from attempts
  in Rocq. Point (2), relations over computations, stands. Also read off
  the clauses, for (n4c), and untested: closure under term equality
  needs the type glued as well as the term, since a clause holds a
  type's parts only in `gtp_at`; the parts of a Glue type must hold
  their `nfglue_of`, since `unglue` names the cofibration and equivalence
  and `nf_of_unique_all` is what relates two choices of them; and a
  syntactic `TPi A B` needs its own `A` and `B` glued, by recursion on
  the type in the fundamental lemma's motive, as C3's `GluingValid.v` is,
  since `gtp_at`'s parts are existential and no injectivity is at hand.
  Reversing costs the family's files, part (n4b); it stops being cheap
  once (n4c)'s reflection builds on it. Decided under the
  reversible-decision rule; the owner may overturn it.

- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on two points of the gluing relation's form, C4's Norm part
  (n4b3) ([c4-norm.md](../plans/c4-norm.md)), written after the earlier
  decisions of today chose recursion on a level. (1) How a level reads
  lower ones. A Π clause is contravariant, so stepping down one level
  at each clause, as C4-SNe's fragment without Π does, leaves the
  relation not monotone, and the fundamental lemma needs monotonicity to
  go under a binder. Options: (a) each clause quantifies over all lower
  levels, as step-indexed relations do; (b) an inductive family indexed
  by the relation it defines, as `teq_` is and as McTT's gluing is
  (`glu_univ_elem_core`, `theories/Core/Soundness/LogicalRelation/Definitions.v`),
  which needs an irrelevance lemma and no recursion on a level. Chosen (a): it keeps
  the level of the earlier decision, monotonicity is immediate, and it
  uses the shape of `uels` (`gbelow`). (2) What the relation is over.
  Options: (a) a reading at one fuel, as C3's `rglued`; (b) computations
  and environments at every fuel, as the completeness model. Chosen (b),
  found while writing (a): `tyof` asks that a closure read, and at one
  fuel it may not, when its environment is out of fuel at a variable it
  decodes. Each clause is stated at one stage, under an outer quantifier
  over stages, as C3's `glued` over `rglued`. Neither is yet tested by a
  proof reading the clauses, which (n4c)'s reflection and reification
  are next to do. Reversing costs `Gluing.v` and `GluingExt.v`; it stops
  being cheap once (n4c)'s reflection builds on them. Decided under the
  reversible-decision rule; the owner may overturn it.

- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), revising the form chosen earlier today for the gluing
  relation of C4's Norm part (n4) ([c4-norm.md](../plans/c4-norm.md)): it
  keeps option (ii)'s recursion on a level and indexing by the type's
  reading, and overturns "states each equation at the normal type".
  Found when planning (n4b): since (n4a2) (variant (a′)) a normal Glue
  type's `T` is a chain of Glue types with the placeholder `abort`,
  which is not well typed, and C4's syntax has no system of types to
  write it with, so no equation at such a normal type can hold, and any
  neutral with such a motive has none either. Options: (a) normal forms
  as C3's relation to terms (`NfOf.v`), whose uniqueness reads C3's
  inversion of type equality, which C4 lacks before soundness, with each
  clause that reads a type's parts also holding that the type reads as
  the normal type those parts are related to, so that completeness
  (`nbe_complete_ty`) gives two equal types one normal type and the
  induction hypothesis equal parts; (b) (n4) for plain terms first, as
  C2 did, whose plainness substitution through `TEl (var 0)` does not
  preserve, so motives would have no `TEl`; (c) a type-level system in
  C4's syntax, so that normal forms are typed, a change to the Spec
  reopening every present file; (d) quoting normal types to codes, for
  which a neutral's level is not available. Option (a) chosen, tested by
  building it: `NfOfUnique.v`'s `nf_of_unique_all` is closed, with no
  inversion of type equality. Not tested: that gluing can supply each
  clause's reading, which (n4b)'s clauses are next to show. Reversing it
  costs only `NfOf.v`, `NfOfCtx.v`, `NfOfInv.v`, `NfOfNbe.v` and
  `NfOfUnique.v`; it stops being cheap once (n4c)'s reflection builds on
  it. Decided under the reversible-decision rule; the owner may overturn
  it.

- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how C4's readback writes a Glue code off its cofibration
  (part (n4a2) of [c4-norm.md](../plans/c4-norm.md)). Options: (a) as
  C3 writes a Glue type, its part a chain of Glue codes over `cbool l`
  with `abort` for each equivalence; (b) its part a system of codes,
  `tsplit` at each face, as C4's syntax can write (`rbsys`, with
  Domain.v's `nflift` pushed under `tsplit`). Option (b) chosen: a chain
  is not a typed term, and a system of codes is, as the paper's codes
  of Glue types are composed along a system (Angiuli et al., MSCS 2021,
  §2.12), so normal codes need no relation standing in for typing. A
  Glue *type*'s part stays a chain, since C4's types have no systems.
  Reversing costs `readback_code`'s clause and the lemmas of
  `NbeSemCodesGlue.v`; it stops being cheap once (n4b)'s normal codes
  build on it. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the form of the gluing relation of C4's Norm part (n4)
  ([c4-norm.md](../plans/c4-norm.md)). C3's `Gluing.v` recurs on a shape
  and matches the syntactic type at each clause (`SPi s1 s2, TPi T1 T2`),
  reading its parts by `Injectivity.v`'s inversion of type equality. In
  C4 a type `TEl a` has no such head: its shape is that of `a`'s reading,
  which varies with the stage, and it may equal a type of any head.
  Options: (i) C3's relation, with a clause unfolding `TEl` by the
  equations of codes, and C4's inversion proved first, which C4-SNe gets
  only from soundness, so that it would need an argument over codes the
  experiment "Injectivity under a cubical universe" did not need; (ii)
  C4-SNe's form (`CartesianUniverses_SNe/Computability.v`): the relation
  recurs on a level, is indexed by the type's reading, and states each
  equation at the normal type read back from it, so that closure under
  equal types needs no inversion. Option (ii) chosen: that experiment
  built its whole soundness half this way with no inversion of type
  equality. C4-SNe's fragment has no Glue types, composition or circle,
  so whether C3's clauses at them carry over to this form is untested.
  Reversing it costs only (n4)'s own files, of which none exists yet; it
  stops being cheap once (n4c)'s reflection builds on it. Decided under
  the reversible-decision rule; the owner may overturn it.

- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how C4's Norm part (n3d8h3c) gets the family's instance
  on the right of a Π or Σ type ([c4-norm.md](../plans/c4-norm.md)).
  Found when planning it: `ucl` asks the Kan predicate against every
  right side, and a composition at `TPi A' B'` evaluates to a body at
  `B'[F]` (`KanEquations.v`'s `com_pi`). So `ckan_at_pi`'s `HF'` and
  `ckan_at_sigma`'s counterpart, `B'[u]` under an environment equal to
  `B'` under that environment extended by `u`'s value, are needed at
  arbitrary `B'`, where the fundamental lemma's `ckan_line_pi` has them
  from the family's validity. Options: (a) `teq_pi` and `teq_sigma`
  carry the instance on each side, as `teq_glue` carries its
  equivalences; but `teq_sim` moves a derivation up a similarity, from
  `⟨τ⟩B` to `B`, where an instance of `B` is an instance of `⟨τ⟩B` only
  at the term `⟨τ⟩u`, and `cclo_sim` chooses its renaming and
  substitution fuel by fuel, so no one term serves; (b) ask `ucl` only
  against right sides with a predicate of stable instances; its
  instances sit at a level, `ucl` at `teq j` sees only levels up to
  `j`, and a right side valid at a higher level does not lower without
  its left side; (c) ask `ucl` only against abstractions and decodings
  and reach raw right sides by transitivity through their abstractions,
  which needs validity of the right side in `ckv`'s clause at `TEl`,
  where a Fixpoint on the left side cannot recur on it; (d) evaluate
  every composition at its type's abstraction, whose instances hold by
  form, which changes `Evaluation.v` and every `NbeKan` file reading
  `com_pi`; (e) prove the law for every type: a substituted term and
  the term under the environment of the substitution's values compute
  alike, in both directions, up to closures under a substitution, and
  `teq_` moves along that, as it does along similarity and cofinality.
  Abel's habilitation thesis, §3.5 (p. 26, footnote 8), as C3's
  `SubstOrder.v` cites it, notes the extensional equality. Chosen (e):
  it is true of every term without typing, so it removes `HF` and `HF'`
  rather than moving them; C3's `SubstOrder.v`, `SubstOrderLaws.v` and
  `EvalSubstOrder.v` give one direction as a template; and each part is
  additive, leaving the present files alone until the last. Split in
  the plan as (n3d8h3c1) to (n3d8h3c6). Untested: the second direction,
  and `teq_` moving along an order that is not pointwise in the fuel.
  Reversing costs only the new files until (n3d8h3c5) removes the
  hypotheses. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on where C4's Norm asks the Kan clause at a code
  (`csem_kan`, `NbeSemJudg.v`; [c4-norm.md](../plans/c4-norm.md),
  part (n3d8h3b)). Found when planning (n3d8h3): `csem_kan` asked the
  clause at every regular environment, which the formers without parts
  meet (`NbeKanCon.v`), but a code with parts reads the clause of its
  parts: at `cpi a b` the predicate at the abstraction asks it at
  `TEl a`'s code line (`ckan_at_el_any`), and an environment related to
  nothing gives no clause of `a`'s value, and no induction on the
  derivation at the line is available (the decision of 2026-11-05 on
  the design and split of (n3d8h1c2b)). Every consumer reads the clause
  under a substitution related by the context. Options: (a) keep the
  statement and discharge it at each former, which has no proof at a
  former with parts; (b) ask it at the substitutions related by the
  context, at the stages satisfying its hypotheses, as `csem_tm_eq`
  relates values; (c) drop the definition and give each rule the clause
  through its own premises at once, which would mix the restatement
  with the proofs of (n3d8h3c) to (n3d8h3e). Chosen (b). Untested: the
  clause at Π and Σ, whose codomain's slot reads `b` under a variable
  related at the abstraction's domain, must move that variable to one
  related at `TEl a` to use `csem_tm_eq`'s premise on `b`. Reversing
  costs the definition's arguments in eight files; it stops being cheap
  once (n3d8h3c) builds on it. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), changing the route of C4's Norm part (n3d8h2b), the Kan
  predicate at a Glue type off its cofibration against right sides
  that are decodings ([c4-norm.md](../plans/c4-norm.md)). Found when
  planning it: the plan read the right side's layers off the
  derivation at the line's generic point and went by induction on
  them, through NbeKanElNe.v's `ckan_at_el_any` with the sides swapped;
  but `ckan_at_el_any` asks the predicate at the abstraction of the
  code read at every later stage, whose layers come from the derivation
  at that stage, and no bound on them holds across the stages:
  `teq_el_r` relates the left side only to the code read at the
  identity stage, and the code read at a later stage only to that
  code shifted, by a derivation that may add layers. NbeNeLayers.v's
  layers serve the reading of a neutral composition, which asks one
  stage at a time, not a relation. Options: (a) add to `teq_el_l` and
  `teq_el_r` the relation of the other side to the code read at every
  later stage, and read layers by structural induction on an
  infinitely branching predicate, parametrised by where the left
  side's cofibration fails; (b) ask of every code a computation reads,
  in `urel` and in `teq_el_l` and `teq_el_r`, that its decoding be at
  its head (NbePer.v's `chead`: neither a decoding nor a Glue type whose
  cofibration holds), as every code evaluation reads is; then a
  decoding on the right related to a Glue type off its cofibration
  reads, at each stage, a Glue type off its cofibration
  (NbeCanon.v's `teq_glue_off_chead`), where NbeKanGlueEl.v's
  `ckan_at_glue_el` applies, with no induction; (c) restrict `ucl`'s
  right sides, which fails since the cases at Π, Σ and Glue types ask
  the predicate against arbitrary parts. Chosen (b): it adds a property
  of computations, which the laws move as they move `ccode`, rather
  than a family of derivations to every law of `teq_`, and it serves
  the same case of (n3d8h3) at every code former, where a decoding on
  the right reads a code with the left side's head. (n3d8h2b) is split
  into (h2b1) `chead`, `cheads` and their moves (NbeCanon.v, landed
  with this entry); (h2b2) `urel` asks `cheads` of its computations,
  with its producers; (h2b3) `teq_el_l` and `teq_el_r` ask it of their
  code lines, with the laws and producers of `teq_`; (h2b4) the
  predicate. Untested: that reflection at a universe, whose neutral
  codes may read codes at later stages, reads them at their heads.
  Reversing costs NbeCanon.v and, once (h2b2) lands, the new conjunct
  of `urel`; it stops being cheap once (h2b3) changes `teq_`. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how C4's Norm part (n3d8h2c3) gets the types at `r'`
  that `ic_kan_widened` (NbeKanIcomKan.v) asks
  ([c4-norm.md](../plans/c4-norm.md)). Found when planning it: `ucl`
  asks the Kan predicate against a right side related only at the
  later stages of the line (`ckan_rel`'s premise), and
  `ic_kan_widened` asks the two Glue types' `T` and `B` at `r'` equal
  at every pair of environments reached by renamings and later stages
  (`HTr`, `HBr`); `teq_glue`'s clauses at the parts hold at later
  stages only, and `teq_` is not closed under renamings (decision of
  2026-10-31 on the law under renamings), so neither the derivation nor
  the bundle gives them against such a right side. Options: (a) make
  `teq_glue`'s clauses at `T` and `B` Kripke in renamings, restating
  its case in the ten or so law files and its producers; (b) read
  them off `teq_glue`'s clause at the equivalences, whose types are a
  Σ of Π types and relate `T` and `B` at every renaming (`T` as the
  functions' domain, `B` as the domain of the second component's type
  at the two functions), which holds only where the cofibration holds,
  and ask `HBr` only there, as `HTr` already is, which every use of it
  allows. Chosen (b): it changes two hypotheses and their five uses,
  and the clause it reads exists since (n3d8h2c1). (n3d8h2c3) is split
  into (h2c3a) the inversion (NbeEquivParts.v) and the weaker `HBr`;
  (h2c3b) the Kan predicate at two Glue types of decodings off their
  cofibrations against a right side related at the later stages;
  (h2c3c) its instance at `com_u`'s abstraction. Untested: that
  `kreach`'s pairs normalise to a renaming of a later stage of the
  line's generic point, as (h2c3b) needs. Reversing costs the
  quantifier on `HBr` and NbeEquivParts.v; it stops being cheap once
  (h2c3b) builds on it. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), changing the source of the Kan predicate in C4's Norm part
  (n3d8h2c2c3b2) ([c4-norm.md](../plans/c4-norm.md)), `coe_fun` from
  `r'` to the point of the line of `is_equiv` types related along it.
  The plan took the predicate from the bundle's (`cuhyps`, at the
  tube's decodings at every renaming of every later stage of the
  composition's stage), but the coercion's target is the line's
  point, which no dimension at those stages names, so the bundle's
  predicate cannot be instantiated there. Options: (a) add to the
  bundle the predicate at the tube with a dimension skipped, at every
  later stage and point; (b) take it from NbeKanLineEl.v's
  `cuniv_all_el`, the predicate at the decodings of every tube related
  at `TU j`, at every environment and stage, at the stage of the
  point, for the tube with that point skipped. Chosen (b): it is
  proved, and (a) would move the same obligation to every producer of
  the bundle, which take it from `cuniv_all_el` anyway. Reversing it
  costs only NbeKanIsEquivFun.v's `cper_coe_fun_line`. It also
  suggests that the bundle's own predicate is derivable from
  `cuniv_all_el` wherever the bundle is built, which a later part may
  use to drop it. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), changing the technique of C4's Norm part (n3d8h2c2c)
  ([c4-norm.md](../plans/c4-norm.md)), the Kan predicate along the
  line of `is_equiv` types that `coe_is_equiv` coerces along. Options:
  (a) as planned, the predicate assembled by hand at each former of
  `is_equiv`, by `ckan_at_pi`, `ckan_at_sigma`, `ckan_at_path`,
  `ckan_at_hfiber` and `ckan_at_el`, each fed the equalities of its
  parts at every reached pair; (b) NbeKanLineAll.v's induction on
  `ckv`, which already composes those lemmas along a type, freed of
  its hypothesis at universes (`cuhyps_kan`, the clause this part
  helps to prove) for types without a universe in them
  (`ty_univ_free`, `ckan_line_ckv_free`), and applied to `is_equiv`
  over two code variables and a function variable, instantiated at
  the line's substitution. Chosen (b): `is_equiv` over decodings has
  no universe in it, the induction is proved once, and (a) would
  repeat its cases at a fixed type. It needs `ckv` of `is_equiv` over
  decodings, which no lemma gives yet. Reversing it costs the
  `ckv` builders and the generalised induction, both kept as lemmas
  that stand on their own. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), revising the route of C4's Norm part (n3d8h2c1a)
  ([c4-norm.md](../plans/c4-norm.md)), `teq_abs`'s move at the `equiv`
  types of two Glue types. Found when building it: the planned route,
  `cabs` moved along renamings and shifts of dimensions of both types,
  is false. An abstraction's slot computes to the closure the original
  part computes to, say `RLam u ρ δ`, while the renamed original
  computes to `RLam (ren (up S) u) (a :: ρ) δ`; `ccof` compares
  closure bodies syntactically, so the two are not cofinal, and
  `cabs (ty_ren S X) (ty_ren S B)` fails where `cabs X B` holds.
  Similarity relates them (`csim_ren_cons`, `cclo_sim_ren_r`), and
  `teq` is closed under it (NbeSimLevels.v's `teq_sim_lvl`), but only
  for whole derivations, which an induction on one derivation does not
  reach. Options: (a) leaves of `cabs` related up to similarity, with
  a move of `teq` at decodings along `csim` of codes, which no lemma
  gives; (b) the move as a relation on left closures, `amov X E B ρ`
  (every derivation at `B` under `ρ` moves to `X` under `E`), proved
  one former at a time and composed along the type, so that at the
  `equiv` types the parts are moved by `teq_sim_lvl` for every
  derivation; (c) the clause at the equivalences stated without their
  type, as relations built from those of `T` and `B`, which C3's Kan
  proofs at Glue types, read at `equiv T B`, would not follow. Chosen
  (b): it reuses `teq_abs`'s cases unchanged and needs no new lemma
  about evaluation. Split: (h2c1a1) `amov` one former at a time, with
  `teq_abs` by induction on the type through it; (h2c1a2) `amov` along
  similarity and cofinal environments, and at `equiv` types. Reversing
  costs NbeAbsCong.v and `teq_abs`'s proof, and stops being cheap
  once (n3d8h2c1b)'s `teq_abs` builds on (h2c1a2). Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8h2c1), `teq_glue`'s
  clause at the equivalences ([c4-norm.md](../plans/c4-norm.md)).
  Found by building it (the change was reverted): with the clause in
  `teq_glue` (the relation `RE` a constructor argument, the derivation
  at `equiv T B` and the relation of `f` and `f'` appended last), the
  laws of `teq` carry it with a few lines each (symmetry,
  transitivity, irrelevance, extensionality, cofinality, similarity,
  shifts, renamings, lifts, lowering), given three small lemmas: the
  similarity of the `equiv` types of similar Glue types, the lift of
  an `equiv` type, and a Glue type equal to itself giving its `equiv`
  type equal to itself where the cofibration holds. Two files do not
  follow: NbeAbsMove.v's `teq_abs` moves a derivation to an
  abstraction along `cabs`, a Fixpoint on the type, which has no
  clause at `equiv X1 X2` and cannot recurse there (`equiv B1 B2` is
  no subterm of the Glue type), so it needs `cabs` moved along
  renamings and dimension shifts of both types; and NbeGlueStages.v's
  `cteq_glue_off` needs the clause from `cglue_stage_at`, whose
  producer at `com_u`'s codes (NbeKanUCong.v's `cuhyps_stage`) cannot
  give it before (n3d8h2c2). Options: (a) one part; (b) (n3d8h2c1a)
  `cabs` along renamings and dimension shifts, and so at the `equiv`
  types of two Glue types it relates, before the change; (n3d8h2c1b)
  the change, with the laws, `teq_abs` by (h2c1a), and
  `cglue_stage_at`'s new clause, which NbeSemGlueTy.v gives from the
  typing and `cuhyps_stage` takes as a hypothesis carried as
  `cuhyps_kan` is, until (n3d8h2c2). Chosen (b): (h2c1a) builds
  without the change, and (h2c1b) is then mechanical. Reversing costs
  only the plan's lines. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), revising the decision of 2026-11-04 on the content of C4's
  Norm part (n3d8g7c4b2) and the plan of (n3d8h2c)
  ([c4-norm.md](../plans/c4-norm.md)). Found when planning (n3d8h2c):
  `ucl` (NbeKanClause.v) asks the Kan predicate at the abstraction of
  a decoding against every right side that `teq j` relates to it, and
  `teq_glue` (NbePer.v) relates two Glue types' equivalences only by
  their first components applied (`capp (cfst f)`) and by the
  ungluings, which read only those. Composition at a Glue type off its
  cofibration reads the whole equivalence: where the cofibration holds
  at the target it extends a fiber by the equivalence's contraction
  (NbeKanIcomContr.v's `icc_equiv` reads `ic_hyps`'s clause, the two
  equivalences related at `equiv T B`). So a right Glue type whose
  equivalence has the left's function and another second component, a
  neutral one say, is related by `teq_glue`, but its composition need
  not be related to the left's, and `ucl` cannot hold at a Glue code
  off its cofibration: neither at `com_u`'s codes ((n3d8h2c)) nor at
  `cglue`'s ((n3d8h3)). `ckan_at_glue_glue`'s premise `HE` is that
  clause, which `NbeKanLineGlueAll.v` gets from the syntax and
  `teq_glue` cannot give. Options: (a) `teq_glue` asks the two
  equivalences related at `equiv T B` where the cofibration holds, at
  every later stage, as the congruence rule of Glue types asks
  `f ≡ f' : equiv T B`; its producers give it (from the typing at the
  rules, and at `com_u`'s codes from the bundle, which relates
  `coe_is_equiv` too, the relation the decision of 2026-11-04 moved
  away); (b) keep `teq` and ask `ucl` only against right sides related
  by a stronger family that relates the equivalences, which every
  consumer of the clause against every right side (NbeKanElNe.v's
  `ckan_at_el_any`, through `teq_el_r` and `teq_glue_r`) would then
  have to produce, a second copy of `teq`. Chosen (a): it is the
  semantic reading of the rule's premise, and (b) duplicates the
  relation. The clause takes its relation as an argument of the
  constructor, as `RT` is, so that inductions on `teq_` get its
  hypothesis; under an existential it would be a nested occurrence,
  for which Rocq's induction principle gives none. Untested: that
  `com_u`'s `coe_is_equiv` is related at its type given only the
  bundle's Kan predicate at the tube's decodings. (n3d8h2c) is split into
  (n3d8h2c1) the clause in `teq_glue` and the laws of `teq`, with the
  producers that have it from the syntax, and the others taking it as
  a hypothesis; (n3d8h2c2) the clause at `com_u`'s equivalences from
  the bundle; (n3d8h2c3) the Kan predicate at the abstraction of
  `com_u`'s Glue type against a Glue type off its cofibration, by
  `ckan_at_glue_glue`, as planned before. Reversing costs the clause
  and its producers' proofs; it stops being cheap once (n3d8h2c3)
  builds on it. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8h2), the Kan clause at
  the decodings of `com_u`'s codes (`cuhyps_kan`, NbeKanUCong.v;
  [c4-norm.md](../plans/c4-norm.md)). Found when planning it: `ukel`
  of a `com_u` code at every renaming and stage is `ucl` at the
  identity stage of the code under the moved bundle
  (NbeKanUHyps.v's `cuhyps_move`); where the code's cofibration
  (`a ∨ r = r'`) holds there, the code reads its part's code, the
  tube's at `r'` or the base's, whose clause the bundle's relations at
  `TU j` give (`urel` asks `ukel`), moved by NbeKanStages.v's
  `ucl_rcof`; where it fails, `ucl` asks the Kan predicate at the
  abstraction of a Glue type off its cofibration against every right
  side related to it, which by `teq_`'s constructors (`teq_glue`,
  `teq_glue_r`, `teq_el_r`) is Glue types whose cofibrations hold and
  decodings of codes over a Glue type off its cofibration, as
  NbeNeLayers.v's layers are over a neutral decoding. Options: (a) one
  part; (b) three: (h2a) the reduction to the identity stage and the
  case on the cofibration; (h2b) the right side's layers over a Glue
  type off its cofibration and the predicate by induction on them,
  through NbeKanGlueOn.v's `ckan_at_glue_on_l` and `ckan_at_head_r` at
  the Glue layers and, at the decoding layers, `ckan_at_sym` with
  NbeKanElNe.v's `ckan_at_el_any` and the left side substituted by the
  stage (NbeKanLeftSubst.v); (h2c) the two Glue types, by NbeKanGlue.v's
  `ckan_at_glue_glue` with the bundle's hypotheses moved to the
  abstraction: the tube's decodings Kan by the bundle, the base's by
  NbeKanLineEl.v's `ckan_at_el`, and the equivalences as
  `urel_com_u` reads them. Chosen (b), (h2c) before (h2b), since it is
  the case that tests whether the bundle gives `ckan_at_glue_glue`'s
  premises, which would change the bundle if it does not. Untested:
  that the left Glue type, off its cofibration at the identity stage,
  meets at later stages only cases `ckan_at_glue_cases` already
  separates. Reversing costs only the plan's lines. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), revising the design of C4's Norm part (n3d8h1c2b2), the
  reading of the right side's composition at the stages where the left
  code line reads a neutral code ([c4-norm.md](../plans/c4-norm.md)).
  Found when planning it: the reading is cofinal in both directions,
  and the direction in which the composition reads at all needs the
  right side's layers (Glue types whose cofibration holds, decodings
  whose code reads a code) to be finitely many. Induction on the fuel,
  as the decision on the design and split of (n3d8h1c2b) chose, bounds
  the composition's reading by the reflection's but gives no such
  bound, since the abstraction at which a decoding composes reads its
  parts only cofinally (`cabs`), not at the same fuel. Options: (a)
  induction on the fuel, as planned; (b) induction on an inductive
  predicate of layers, read off the derivation at the generic point,
  which is finite, and moved to the abstraction along `cabs`,
  similarity and cofinal readings, which the derivation is not; (c)
  induction on the derivation, which fails at `teq_el_r`, as that
  decision found. Chosen (b), split into (c2b2a) the layers and their
  moves and (c2b2b) the reading by induction on them; (c2b2a) landed
  with it (`NbeNeLayers.v`). Reversing costs `NbeNeLayers.v`, which
  nothing else reads yet; it stops being cheap once (c2b2b) builds on
  it. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the design and split of C4's Norm part (n3d8h1c2b), the
  right sides that `teq_el_r` and `teq_glue_r` relate to a decoding of
  a neutral code ([c4-norm.md](../plans/c4-norm.md)). Found when
  planning it: at a stage where the left code line reads a neutral
  code, `ckan_at_el_l` asks the right side's composition related to
  itself and to one that the left composition agrees with there, and
  for an arbitrary right side both need what that composition reads
  there. The right side, related at the generic point to a neutral
  decoding, is through `teq_glue_r` a Glue type whose cofibration
  holds and through `teq_el_r` a decoding whose code reads a code with
  a decoding so related, down to `teq_ne`. Taking the agreement from the
  full Kan predicate at the stage instead regresses: where the left
  reads a neutral code and the right a code, `NbeKanEl.v`'s
  `el_code_stage` gives agreement only in the other direction, so each
  such stage asks the predicate at a later stage where the readings
  flip back, with no bound on the flips. Options: (a) the right side's
  reading, by induction on the fuel: there the right side's composition
  reads, up to the fuel, the reflection of the left's neutral
  composition at a closure equal to the left's target, each layer
  consuming fuel (composition at a Glue type whose cofibration holds
  evaluates at its part one fuel lower, and `vcom_el` at a code the
  composition at the abstraction lower still, whose premises
  `ckan_prem_el_abs` gives with the sides swapped); (b) induction on the
  derivation at the generic point, which fails at `teq_el_r`, since the
  abstraction's premises carry another derivation than its
  subderivation; (c) evaluation reading the codes of types equal to
  neutral decodings as neutral codes, which reverses the reading of
  Glue codes that `urel` records and reopens the files that read
  `vcom_el`. Chosen (a). Split: (c2b1) the layers at one fuel,
  composition and reflection at a Glue type whose cofibration holds
  and at a decoding whose code line reads a code, with the premises
  moved to the part and to the abstraction; (c2b2) the reading, by
  induction on the fuel; (c2b3) `NbeKanElNeRR.v` restated for every
  right side, the stages where it reads its base or tube reached
  through the Glue layers and the decoding's own check of the
  direction and cofibration, and `ckan_at_el_l`'s hypotheses at neutral
  stages discharged. Reversing costs only the plan's lines until (c2b1)
  lands; it stops being cheap once (c2b3) builds on the reading.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the design of C4's Norm part (n3d8h1c2), the right
  side's own Kan predicate where a decoding's code line reads a neutral
  code ([c4-norm.md](../plans/c4-norm.md)). `ckan_at_el_l` used that
  predicate only for the right side's composition related to itself,
  its tube and its base (`ckan_rr`), and asking it of a decoding with
  itself is circular, since its own neutral stages ask it again.
  Options: (a) the right side's predicate from an induction on stages
  or on the line; (b) `ckan_at_el_l` asking only `ckan_rr`, given
  without the right side's predicate: by reflection (`cper_reflect`),
  which relates a computation to itself stage by stage where it reads
  one neutral, and by gluing to its tube and base, which are related
  to themselves by the premises. Chosen (b), split into (c2a) the case
  of `teq_ne`, where both code lines read neutral codes alike and the
  two compositions one neutral composition, and (c2b) the right sides
  that `teq_el_r` and `teq_glue_r` relate to a neutral decoding. (c2a)
  landed with it: a decoding is Kan with itself given only the
  predicate at its abstractions (`ckan_at_el_self`), which the clause
  at the decodings gives. Reversing costs `NbeKanElNeRR.v` and the
  weakened hypothesis of `ckan_at_el_l` in four files; it stops being
  cheap once (n3d8h1c3) builds `ckan_at_el` on it. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the order of C4's Norm parts (n3d8h1c2) and (n3d8h5)
  ([c4-norm.md](../plans/c4-norm.md)). (n3d8h1c2), the right side's own
  Kan predicate where a decoding's code line reads a neutral code,
  needs a design for the right sides a neutral decoding is equal to,
  and its relation at the composition's target, where the code line
  may read a code although the generic point reads a neutral one.
  Options: (a) that design next; (b) first the congruence of the
  predicate at the formers C4 shares with C3 ((n3d8h5)), which reads
  neither the clause nor the decodings. Chosen (b): it is on the path
  to the fundamental lemma either way and waits on nothing, and (a)
  then starts from a fresh reading of the case analysis. Reversing
  costs nothing but the order. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8h1c)
  ([c4-norm.md](../plans/c4-norm.md)). The consumers of `ukel` give the
  Kan predicate at a decoding against every right side, and
  `NbeKanElLeft.v`'s `ckan_at_el_l` asks for that the right side's own
  predicate at every stage, which an arbitrary right side does not
  have. Options: (a) the switch of `urel` first, with the consumers'
  proofs after it; (b) first weaken what `ckan_at_el_l` asks: at a
  stage where the code line reads a code, the predicate at the
  abstraction, against every right side as `ucl` gives it, already
  relates the right side's composition to itself, its tube and its
  base, so the right side's own predicate is asked only where the code
  line reads a neutral code; then that predicate there through
  `teq_ne`'s relation stage by stage; then the switch. Chosen (b): each
  part leaves `make verify` green, and the first two test, before the
  switch builds on them, the plan's claim that the consumers can be
  given from the clause. Reversing costs restating the four
  `NbeKanEl*.v` statements that (n3d8h1c1) weakened, which nothing
  outside them reads yet; it stops being cheap once `ckan_at_el` is
  proved from them in (n3d8h1c3). Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the order of C4's Norm parts (n3d8h1c) and (n3d8h1d2)
  ([c4-norm.md](../plans/c4-norm.md)). Options: (a) the plan's order,
  switching `urel` from `ukan` to `ukel` first and then proving that
  the clause glues along the stages at `teq j`; (b) the gluing first,
  stated of `ukel` (`NbeKanStages.v`), since in that form it does not
  read `urel`. Chosen (b): it tests the claim of the decision of
  2026-11-05 on how gluing at a universe gets the clause, that no
  induction across stages is needed, before the switch builds on it,
  and leaves (n3d8h1c) the switch and its consumers. It holds for
  every family of derivations, so the switch may ask `ukel` of each
  side without `ukan_stages`'s condition. Reversing costs moving one
  file's lemma after the switch; it stays cheap. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how to state the Kan clause stage by stage, C4's Norm
  part (n3d8h1b) ([c4-norm.md](../plans/c4-norm.md)). The clause at a
  stage where a computation reads a code is the Kan predicate along
  the abstraction of the code's decoding; its laws move it along equal,
  cofinal and similar computations, whose codes have equal, cofinal or
  similar closures. Options: (a) the predicate at the code's closure
  only, with the laws proved for `teq l` by moving the predicate along
  related closures, inside the induction on the level that proves the
  relation's laws; (b) the predicate at every closure related to the
  code's by `clsame`, the equivalence those relations generate on
  regular closures, so that the laws need nothing of the derivations
  and the move is proved once, at `teq j`, by the producers. Chosen
  (b): the relation's laws stay as they are, and the move is needed by
  the producers in either option. Also chosen: the clause lands as
  `ukel` beside `ukan`, and `urel` switches to it with its consumers in
  (n3d8h1c), so that each part leaves `make verify` green; and the
  moves of the predicate along `clsame`, the first parts of (n3d8h1d),
  come before (n3d8h1c), which they do not wait on, since they test
  what the decision on the clause's form left untested. Reversing
  costs `ucl`, `ukel` and their five laws (`NbeKanClause.v`,
  `NbePerLaws.v`, `NbeCofReadings.v`, `NbeSimLevels.v`,
  `NbeShiftLaws.v`, `NbeRenLaws.v`); it stops being cheap once the
  producers ((n3d8h1d)) are proved in this form. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how gluing at a universe gets the Kan clause, C4's Norm
  part (n3d8h1a) ([c4-norm.md](../plans/c4-norm.md)). The clause
  `ukan` (`NbeKanClause.v`, decision of 2026-11-05 on its form) is
  about syntactic lines whose generic point is a shift of the
  computation, and a line varies only through its term's dimensions,
  so the clause of a computation that a glued one agrees with at one
  stage covers no line through the glued one. A survey of the ten
  files whose `cper_glue` reaches `cglue_univ` found that agreement
  from the stage on, which would let `ukan_cof` carry the clause, holds
  only where the stage's choice persists (a constant scrutinee, a true
  cofibration, `r = r'`), and fails in seven of them, wherever a later
  stage can flip the choice (`cper_split`, `cper_app_fst_split`,
  `cper_s1ind_shift_loop`, `cper_unglue_glue`, `cper_cung_glue_l` and
  `_r`, `NbeKanGlue.v`'s `gk_left` and `gk_right`, `el_stage`).
  Options: (a) agreement from the stage on in `cagree`, which breaks
  those seven; (b) `cglue_univ` taking the glued computation's clause
  as a hypothesis, which its users, gluing at an arbitrary type, cannot
  give; (c) the clause stated stage by stage: at every stage where the
  computation, renamed, reads a code, the Kan predicate along the
  abstraction of its decoding that `ckan_at_el_l`'s third premise
  reads (`el_env`'s environment over the code's), against every right
  side. Chosen (c): it depends on a computation only through the code
  it reads at each stage, which agreement at that stage preserves up
  to cofinal environments, so gluing and reflection give it stage by
  stage and `ukan_stages` needs no induction across stages; the
  predicate at a line of decodings is then assembled from it by
  `ckan_at_el_l` and `ckan_at_el_ne`, whose other premises (the right
  side's own predicate, and the stages that read a neutral code) move
  from `ukan_stages` to the clause's consumers. Untested: the Kan
  predicate along the abstraction under cofinal code environments, and
  those consumers. Reversing costs `ukan`'s definition and laws
  (`NbeKanClause.v`, `NbePerLaws.v`, `NbeRenLaws.v`, `NbeSimLevels.v`,
  `NbeShiftLaws.v`) and its consumers (`NbeKanCode.v`,
  `NbeKanLineEl.v`); it stops being cheap once the clause at the code
  formers, (n3d8h3), is proved in this form. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8h), the fundamental
  lemma ([c4-norm.md](../plans/c4-norm.md)). C3's took
  `NbeValidDeep.v`, `NbeFundMotive.v`, `NbeKanLineCong.v`, the rules
  of `NbeSemComGlue.v` and `NbeSemS1indComRule.v`, and
  `NbeFundTyEq.v`, `NbeFundGlue.v`, `NbeFundS1.v` and
  `NbeFundamental.v`, none of which C4 has; C4 adds the Kan clause at
  each code, at `com_u`'s codes (`cuhyps_kan`), and wherever it glues
  along the stages (`ukan_stages`), untested in Rocq. Options: (a) the
  files restated from C3 first, with the clauses as hypotheses, and
  the clauses last; (b) the clauses first, `ukan_stages` before the
  others, then the files. Chosen (b), by rule 1: whether
  `ukan_stages` holds as stated could change the relation at a
  universe, which every later part reads, while the files restated
  from C3 are predictable. Planning (n3d8h1) found already that the
  clause given by gluing at a universe is not reached through the
  clause of the computation glued to (the plan's (n3d8h1)), so its
  first part is that question. Reversing costs only the plan's lines.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7d), the semantic
  rules of composition ([c4-norm.md](../plans/c4-norm.md)). C3's
  (d3f4d) took four files: `NbeKanLineEq.v`, the Kan predicate as a
  relation between types with `ckanv`, the congruence's motive;
  `NbeSemEquiv.v`; `NbeSemCom.v`; and `NbeSemComTypes.v`. C4 has none
  of them, and its predicate has a level, so transitivity along a line
  asks the middle pair equal at that level, which `ckanv`, at every
  level, recovers by the predicate's cumulativity (`ckan_line_cumu`).
  Options: (a) one part per file, in that order, each a later part's
  dependency; (b) the four in one batch. Chosen (a), (d1) to (d4), as
  the files' sizes in C3 (about 200 lines each) suit one batch each.
  Reversing costs nothing but the plan's lines. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how the induction on the line of C4's Norm part
  (n3d8g7c5b3c) ([c4-norm.md](../plans/c4-norm.md)) meets a right
  side whose head is a decoding. Read in the statements as they stand:
  `ckv`'s clauses against a decoding ask only the left side's
  components valid with themselves, while the Kan predicate against
  a decoding needs either the codes it reads (`ckan_at_el_r`'s
  hypotheses, about the codes' decodings, which no induction on the
  syntax gives) or its term related at a universe, which the
  symmetry of the predicate turns into `ckan_line_el`'s case; and
  `ckan_line_glue` already takes the case off its cofibration as a
  hypothesis. Options: (a) the clauses against a decoding also ask
  its term of a universe at every substitution of dimensions, as the
  clause at a decoding on the left does since (n3d8g7c5b3b2), and the
  case follows by symmetry; (b) the induction takes the predicate
  against decodings as a hypothesis, for the fundamental lemma to
  give. Chosen (a): the fundamental lemma gives the term's typing by
  the type's well-formedness on either side alike, and (a) keeps the
  induction's hypotheses to the clause's. Split into (b3c1) the
  clauses and the case, and (b3c2) the induction. Reversing costs the
  clauses' conjuncts in `NbeKanValid.v` and its two substitution
  files; it stops being cheap once the fundamental lemma builds
  `ckv`. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of the decodings' case of C4's Norm part
  (n3d8g7c5b3b) ([c4-norm.md](../plans/c4-norm.md)). Read in the
  statements as they stand: the case needs only the code's typing at
  `TU j` and `ukan_stages (teq j)`, while putting the typing in
  `ckv`'s clause at `TEl t` changes a fixpoint whose laws
  (`NbeKanValid.v`: monotone in `φ`, under the shifts of the path
  case, its left side valid) and users each read the clause.
  Options: (a) prove the case first as a lemma from the typing
  (`ckan_line_el`), then change `ckv`'s clause; (b) both in one
  batch. Chosen (a): (b3b1) the case (`NbeKanLineEl.v`), (b3b2) the
  clause in `ckv`, whose typing at every substitution of dimensions
  gives `ckan_line_el`'s premise. Reversing costs one file's
  placement. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the levels of the decodings' case of C4's Norm part
  (n3d8g7c5b3) ([c4-norm.md](../plans/c4-norm.md)). Read in the
  statements as they stand: the clause `ukan (teq j)` of a code at
  `TU j` gives the Kan predicate against right sides equal at `j`
  (`ckan_rel (teq j)`), while `ckan_line` at a line's level `l` asks
  it against right sides equal at `l`; `teq_cumu` raises a derivation
  but nothing lowered one, and `urel j` cannot name `teq` at higher
  levels, since `uels` is a fixpoint on the level. And `ckv`'s clause
  at `TEl t` asks nothing of `t`, while the clause needs the line's
  generic point related at `TU j`, which the semantic equality of
  `TEl t` with a type does not record. Options: (a) lower the right
  side's equality from `l` to `j`, a derivation at `l` being one at
  `j` when either closure is equal to itself at `j`, and ask `t` of
  type `TU j` in `ckv`; (b) make `ckan_at` free of levels, which the
  clause at `TU j` still cannot state. Chosen (a), splitting
  (n3d8g7c5b3) into (b3a) the lowering (`NbePerLower.v`), (b3b) the
  decodings' case with `ckv`'s clause at `TEl t`, and (b3c) the
  induction. The lowering carries its hypothesis on either side, since
  the codes' naturality at `teq_el_r` and `teq_ne` has the right
  side's codes on the left. Reversing costs (b3a)'s file and the
  clause in `ckv`; it stops being cheap once (b3c) builds on them.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how the clause `ukan` enters `urel` in C4's Norm part
  (n3d8g7c5b2b2b) ([c4-norm.md](../plans/c4-norm.md)). The plan had
  each place that builds `urel` take the clause as a hypothesis. Read
  in the statements as they stand, the codes' rules and `com_u`'s
  congruence are few (about 30 declarations in 12 files), but
  reflection and gluing at a universe (`NbeReflectU.v`'s `crefl_univ`
  and `cglue_univ`) feed `teq_stat` and through it `cper_reflect`,
  `cper_glue` and `creflect_rel_lvl`: about 200 declarations in 70
  files would take the hypothesis, by a count of the names each proof
  uses. Options: (a) as planned, a hypothesis through all of them;
  (b) the clause in `urel` only where it glues along the stages, that
  is, where it holds of every computation that at each stage reads a
  neutral code or agrees with one of which it holds (`ukan_stages`),
  which is what reflection and gluing give, as `unat_stages` and
  `unat_glue` do for `unat`. (b) asks of the fundamental lemma the
  same as (a), `ukan_stages (teq j)` at every level by induction on
  it, since a statement at level `l` needs it only below `l`, but
  keeps it out of the statements in between; `cuniv_all j` follows
  from `ukan_stages (teq j)`. Chosen (b). Untested: that `ukan_stages`
  holds, which needs the Kan predicate at the lines of neutral codes
  and its gluing along the stages; if it fails, so does (a)'s
  hypothesis at reflection. Reversing costs the conjunct's form in
  `urel` and its uses in `NbeReflectU.v` and `NbeKanCode.v`; it stops
  being cheap once (n3d8h) proves `ukan_stages`. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how the clause `ukan` (`NbeKanClause.v`) meets the laws
  of `urel` that C4's Norm part (n3d8g7c5b2b) must keep
  ([c4-norm.md](../plans/c4-norm.md)). The plan named only the laws by
  equal computations and under renamings and stages (`ukan_cext`,
  `ukan_kripke`), but `urel` has two more, read in the statements as
  they stand: it respects cofinal readings (`urel_cof`,
  `NbeCofLevels.v`, `ccof c d` being `cle c d /\ cle d c`) and
  similarity in either direction (`urel_sim`, `NbeSimLevels.v`). Each
  law is proved in its own file, beside `unat`'s, before `NbeKanCode.v`.
  Similarity is in `csame` already; cofinal readings are not, and
  nothing derives them from it. Options: (a) add a constructor to
  `csame` for computations each below the other (`cle` both ways), so
  that the clause is closed under cofinal readings as under the other
  two; (b) leave `csame` and keep the clause out of `urel_cof` by
  weakening that law at universes; (c) compare generic points by
  `ccof` only, which equal computations imply but similarity does not.
  (b) changes a law every level's relation uses, and (c) loses the
  similarity `csim_ren_cons` gives a renamed line. Chosen (a), with
  (n3d8g7c5b2b2) re-split into (b2b2a) the clause's laws at each of
  `urel`'s, beside `unat`'s (`ukan_cext` in `NbePerLaws.v`, `ukan_cof`
  in `NbeKanClause.v`, `ukan_sim` in `NbeSimLevels.v`, `ukan_shift` in
  `NbeShiftLaws.v`, `ukan_ren` in `NbeRenLaws.v`), replacing
  `NbeKanCode.v`'s `ukan_cext` and `ukan_kripke`, and (b2b2b) the
  clause in `urel`. A larger `csame` asks the fundamental lemma
  ((n3d8h)) for the Kan predicate along more lines, but those lines'
  decodings are related by `teq`'s own law at cofinal readings
  (`teq_cof`), as for similar ones. Reversing costs the constructor
  and `ukan_cof`; it stops being cheap once (n3d8h) discharges the
  clause. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the form of the clause that the decision below, on how
  C4's Norm part (n3d8g7c5b) reaches `cuniv_all`, appends to `urel`
  ([c4-norm.md](../plans/c4-norm.md), (n3d8g7c5b2)). Options: (a) as
  decided below, binary: two related codes' decodings Kan with each
  other; (b) unary: one computation, Kan along every term line whose
  generic point (the line read at the stage `dup δ`) has its meaning,
  renamed and at a later stage, against every right side. Read in the
  statements as they stand: (a) needs the clause's symmetry inside
  `NbePerLaws.v`'s induction on levels (`uels_laws`), where `urel`'s
  laws are proved, but `ckan_at_sym` (`NbeKanSelf.v`) comes long after
  and reads `cper` at every level; and a code is a point, while the
  lines that use the clause (`cuniv_lines`, `ckan_line`) are terms
  under environments, which reach the code only up to similarity
  (`csim_ren_cons`), not equal computations. (b) asks nothing of the
  laws of symmetry and transitivity, as `unat` does not, and compares
  presentations up to the equivalence generated by equal computations
  and similarity. Chosen (b), with (n3d8g7c5b2) re-split into (b2a)
  the clause and its laws, standalone, and (b2b) the clause in `urel`;
  (b2a)'s `NbeKanCode.v` proves the clause closed under equal
  computations and stable under renamings and stages, and
  `cuniv_all` from it, so these no longer wait on the fundamental
  lemma. Untested still: the fundamental lemma giving the clause at
  each code former and at neutral codes, which must show the Kan
  predicate at a line invariant under that equivalence of its generic
  point. Reversing costs (b2a)'s file, and after (b2b) the clause's
  uses in `urel`'s laws; it stops being cheap once (n3d8h) builds on
  the clause. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how C4's Norm part (n3d8g7c5b) reaches the Kan
  predicate at the decodings of codes related at a universe
  (`cuniv_all`, [c4-norm.md](../plans/c4-norm.md)), the open question
  from (n3d8g7c4b2). Options: (a) induction on the size of the line,
  as C3's; (b) induction on the derivation of the line's equality;
  (c) every use of the predicate at a universe supplies it; (d) the
  relation at a universe carries it, as a clause of `urel`. Read in
  the statements as they stand: (a) cannot reach a decoding, since a
  code's decoding (`Evaluation.v`, e.g. `TPi (TEl a) (TEl b)` for
  `cpi a b`) reads its components' codes under the code's own
  environment, where any term, an application among them, may compute
  them; (b) fails at Π, since `ckan_at_pi` asks the predicate at the
  domain line reversed by a substitution of dimensions and at renamed
  environments, which no subderivation gives (`teq_glue`'s clauses are
  not Kripke in renamings); (c) fails at a variable of a universe,
  since a context relates its values by `cper` alone, so the
  predicate at its decodings must come from the relation. (d) cannot
  name `ckan_at` inside `uels` as it stands, since `ckan_at` uses
  `cper`, which ranges over every level; stated over one level's
  derivations it can, and `cper_iff` gives the two forms equal.
  Chosen (d), re-splitting (n3d8g7c5b) into (b1) the predicate over
  one level's relations, (b2) the clause in `urel` with the relation's
  laws, and (b3) the decodings and the induction. Untested in Rocq:
  the clause's transitivity and stability, and the fundamental lemma
  giving it at `com_u` and neutral codes; if one fails, (b2) records
  it and the choice is reopened. Reversing costs only the plan until
  (b2) lands, and then the clause's uses in the laws of `urel`; it
  stops being cheap once (n3d8h) builds on the clause. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-11-05: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7c5), the Kan
  predicate at every valid line ([c4-norm.md](../plans/c4-norm.md)).
  Options: one part, or two: (n3d8g7c5a) the lines with no components,
  the circle and the universes, the latter given the predicate at the
  decodings of every tube related at the universe at every environment
  and stage (`cuniv_all`), and a right side read at its head under the
  hypotheses (C3's `ckan_line_head_r`); (n3d8g7c5b) the rest, the
  decodings and the induction on the level and the size of the line.
  Chosen two. Why: the cases of (n3d8g7c5a) need nothing the induction
  gives but `cuniv_all`, which names what the induction on the level
  must give at a universe, the open question from (n3d8g7c4b2); the
  rest waits on how the decodings' predicate is reached. Reversing
  costs only the order of the parts. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7c4b3b), two `com_u`
  codes related at `TU j` by `urel_cglue`
  ([c4-norm.md](../plans/c4-norm.md)). Options: one part, or two:
  (n3d8g7c4b3b1) the hypotheses of `ckan_at` at `TU j` as one bundle
  stable under renamings and stages, with the Kan predicate at the
  lines of the tube's decodings asked at every renaming and stage, and
  (n3d8g7c4b2)'s function at each; (n3d8g7c4b3b2) the congruence.
  Chosen two. Why: `urel_cglue` asks the Glue types equal at every
  renaming and stage, so (n3d8g7c4b2)'s clause is needed there, with
  its hypotheses moved; the Kan predicate cannot be moved along a
  renaming (`ckan_at_ext` moves it along equal closures only), so the
  bundle asks it at every renaming, and `NbeKanUFun.v`'s hypothesis
  now also asks the arguments regular, as `ckan_at_ext` needs. Reversing
  costs only the order of the parts. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7c4b3), the congruence
  clause of the Kan predicate at the universes and the predicate at
  `TU j` with its right sides ([c4-norm.md](../plans/c4-norm.md)).
  Options: one part, or three: (n3d8g7c4b3a) two Glue type closures
  equal from their facts at every stage, as computations;
  (n3d8g7c4b3b) two `com_u` codes related at `TU j` by `urel_cglue`;
  (n3d8g7c4b3c) `ckan_at` at `TU j` with its right sides. Chosen three.
  Why: `urel_cglue` asks the two Glue types equal, and the only
  derivation of that, `NbeSemGlueTy.v`'s `csem_ty_lvl_glue`, reads its
  premises at a substitution of terms, while `com_u`'s parts are
  computations; stating it for closures first lets the rule of
  formation use it, so the notion is stated once. Reversing costs only
  the order of the parts. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the content of C4's Norm part (n3d8g7c4b2)
  ([c4-norm.md](../plans/c4-norm.md)), which the entry on the split of
  (n3d8g7c4b) below planned as `com_u`'s equivalences, `coe_fun` and
  `coe_is_equiv`, related at their types. Found when planning it: the
  congruence clause (n3d8g7c4b3) reaches the Glue types of two `com_u`
  codes through `urel_cglue`, whose hypothesis is `teq` at those Glue
  types, and `teq_glue` (`NbePer.v`) asks of an equivalence only that
  its first component, applied, relate related arguments, as the
  ungluing (`vunglue_at`) reads only it. Options: relate both
  components, as planned, which asks the Kan predicate at lines of
  `is_equiv` types (Π, Σ and path types over the decodings) before
  (n3d8g7c4b3); or relate the function alone in (n3d8g7c4b2), and move
  `coe_is_equiv`'s relation to (n3d8g7c5), where a composition at the
  decoding of a `com_u` code meets it. Chosen the second. Why: it is
  what (n3d8g7c4b3) waits on, and the predicate at those lines is
  (n3d8g7c5)'s own subject. Reversing costs moving the relation of
  `coe_is_equiv` back before (n3d8g7c4b3); it stops being cheap once
  (n3d8g7c5) lands. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7c4b), the Kan
  predicate at the universes ([c4-norm.md](../plans/c4-norm.md)).
  Options: one part, or three: (n3d8g7c4b1) the boundary clauses, a
  composition in `TU j` related to its tube at the target where its
  cofibration holds and to its base along a trivial direction;
  (n3d8g7c4b2) the relation of `com_u`'s equivalences, `coe_fun` and
  `coe_is_equiv`, at their types, given the predicate at the lines of
  the level below; (n3d8g7c4b3) the congruence clause by
  `NbeGlueCodes.v`'s `urel_cglue`, and `ckan_at` at `TU j` with its
  right sides. Chosen: three. Why: the boundary clauses need only that
  `com_u`'s Glue code evaluates as its part where its cofibration
  holds, which (n3d8g7c4a2b2) gave, and the split of the part, while
  the congruence needs the equivalences related, a composition at an
  `is_equiv` type of each line; one batch for all would restate C3's
  Kan predicate at Σ and Π types inside the universe's case. Reversing
  costs only the order of the parts. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7c4a2b1c2b)
  ([c4-norm.md](../plans/c4-norm.md)). Options: one batch weakening
  `unat`'s persistence with every use, as planned; or two, the lemma
  moving a decoding between computations first. Chosen two:
  (n3d8g7c4a2b1c2b1) a decoding moved along computations related at the
  universe (`NbeElUniv.v`'s `teq_el_univ`); (n3d8g7c4a2b1c2b2) `unat`'s
  persistence with its uses. Why: the lemma stands alone, by the
  induction of `teq_el_cof`, and states the move for computations
  related at the universe, which the computations `unat_glue` glues
  stage by stage should be, by `glue_teq` (`NbeUnatStages.v`) where
  they read codes, in place of the gluing itself, so it serves
  `NbeDecode.v` as well; the rest needs the new relation of natural
  decodings, which the lemma does not touch. Reversing it costs nothing
  but merging two parts' plans. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7c4a2b1c2)
  ([c4-norm.md](../plans/c4-norm.md)). Options: one batch weakening
  the persistence of codes in `teq_ne` and `unat` together, as planned;
  or two, `teq_ne`'s first. Chosen two: (n3d8g7c4a2b1c2a) `teq_ne`'s,
  with the laws of `teq_` using (n3d8g7c4a2b1b)'s premise;
  (n3d8g7c4a2b1c2b) `unat`'s. Why: tried as one batch, the laws of
  `teq_` went through, but `unat`'s last clause, no longer vacuous,
  needs a new lemma moving a decoding between computations glued stage
  by stage (for `NbeUnatStages.v`'s `unat_glue`) and a new relation of
  natural decodings in `NbeDecode.v`; the first half is consistent
  alone, since `unat` still gives codes at every later stage where the
  decodings build `teq_ne` and `teq_el_l` from it. Reversing it costs
  nothing but merging two parts' plans; it stops being cheap once
  (n3d8g7c4a2b1c2b) lands. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7c4a2b1c)
  ([c4-norm.md](../plans/c4-norm.md)). Options: one batch weakening
  the persistence of codes in `teq_el_l`, `teq_el_r`, `teq_ne` and
  `unat` together; or two, the clauses at `TEl` first. Chosen two:
  (n3d8g7c4a2b1c1) `teq_el_l` and `teq_el_r` asking a code at the
  identity stage and a code or a neutral code at every stage, with
  the laws using (n3d8g7c4a2b1a)'s premise; (n3d8g7c4a2b1c2) the
  persistence in `teq_ne` and `unat`, with the laws using
  (n3d8g7c4a2b1b)'s. Why: the first is consistent alone, since
  `teq_ne` and `unat` still give codes at every stage where
  `NbeShiftCodes.v`'s `el_of_ne` builds `teq_el_l` from them, and each
  half touches about twenty files, near one batch. Reversing it costs
  nothing but merging two parts' plans; it stops being cheap once
  (n3d8g7c4a2b1c2) lands. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the clauses at `TEl` for codes that turn neutral, for
  C4's Norm part (n3d8g7c4a2b1) ([c4-norm.md](../plans/c4-norm.md)).
  Option (i) of the entry below lets a code read at one stage turn
  neutral at a later one. Weakening `teq_el_l` and `teq_el_r` to ask a
  code at the identity stage and a code or a neutral code at the others
  makes `teq_shift` (`NbePerShift.v`) false: `TEl (var 0)` under an
  environment reading the code of `bool` at the identity stage and a
  neutral code at a stage `τ` meets the clause against `bool`, and,
  shifted by `τ`, no constructor relates it to `bool`. Options: (a)
  keep option (i) and let the clauses also ask, at each stage where the
  term reads a neutral code, its decoding there (`TEl t` at the shifted
  closure, at its head) related to the shift of the decoding at the
  identity stage, with the like premise in `teq_ne` and clause in
  `unat` from a stage where a code is read to a later one where a
  neutral code is; (b) turn to option (ii) of the entry below. Chosen:
  (a). The case shows any model in which codes turn neutral needs that
  link, and the premise is a derivation at a closure at its head, so it
  adds no regress to the inductive; (b) still meets the obstacle
  recorded below, `univ_rel`'s transitivity through a code. Tried
  only as far as the failing case: the change of the clauses broke
  twenty-three files, of which those reading the premise at the
  identity stage only took it with one change each. Reversing (a)
  costs nothing until (n3d8g7c4a2b1a) lands, then the premise's cases
  in the laws of `teq_`; it stops being cheap once (n3d8g7c4a2b1c)
  builds on it. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how C4's completeness model takes the rule
  `E_cglue_face`, for C4's Norm parts (n3d8g7c4a2b) and (n3d8g7c4b)
  ([c4-norm.md](../plans/c4-norm.md), "Open"). A Glue code whose
  cofibration holds evaluates to a code at every stage, while its part
  may read a neutral code, and `univ_rel` relates at a stage two
  neutral codes or two codes. Options: (i) evaluate such a code as its
  part's value at the stages where its cofibration holds, as a
  composition at a Glue type evaluates, with `teq_`'s clauses at `TEl`
  (`teq_el_l`, `teq_el_r`) and `unat` asking a code at the identity
  stage and, at the other stages, a code or a neutral code; (ii) keep
  the evaluation and let `univ_rel` relate, at a stage, a code and a
  neutral code whose decodings are equal, the neutral's read as `TEl`
  of a variable valued by it. Chosen: (i). It evaluates by the paper's
  face equation, under `α` a Glue type equal to its part (Angiuli et
  al., MSCS 2021, published version, §2.11, p. 447), as the evaluation
  of compositions at Glue types already does, and it adds to the model
  the converse of what it already allows, a neutral code turning into
  a code at a later stage. Its evaluation laws took
  the change with one case each (`Fuel.v`, `LiftFuel.v`, `EvalRen.v`,
  `EvalSimilar.v`, `EvalStage.v`, `EvalStageExt.v`), tried in Norm part
  (n3d8g7c4a2a), and a probe of the clauses at `TEl` found their uses
  read the code mostly at the identity stage (`NbePerIrrel.v`'s
  `teq_creg` and `teq_rhead`). Option (ii) relates a type that reads a
  computation at every later stage inside a relation stated stage by
  stage: its transitivity through a code would need `teq_` at `TEl` to
  respect related environments, which only `urel`'s `unat` gives
  (`NbeDecode.v`), so `univ_rel`'s laws could no longer be proved on
  their own. Reversing (i) costs the evaluation's case in the six files
  above and the clauses' premise in their users, about twenty-five
  files; it stops being cheap once (n3d8g7c4b) or the fundamental lemma
  builds on it. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-11-04: owner decision, relayed by another session working for
  the owner, on the open entry of 2026-11-01 below, C4's Glue codes on
  their cofibration: option (a), a rule `E_cglue_face` equating a Glue
  code whose cofibration holds with its part, `cglue c t f b ≡ t : TU
  l` where `c` holds, as the paper has, with `readback_code` reading
  such a code as its part's and `nf_cglue_face` removed. The owner
  approved the entry's recommendation and said nothing further. C4's
  Norm, Dec and Cons, and so C5, are no longer blocked on it; the rule
  and the changes it brings to C4's syntactic and semantic files come
  first, in the plan [c4-norm.md](../plans/c4-norm.md).
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on where `LibLogRel` states the substitution of the
  eliminators of ℕ and of the empty type, which
  `LibLogRel/ValidityIntroEmpty.v` (moved from D2's and D2-W's
  `Validity/Introductions/Empty.v`) needs and the rows got by
  computation. Options: (a) two fields added to `BaseFormerLaws`, whose
  class would then take the eliminators and the variables as
  parameters, changing the `Context` line of every library file that
  names it; (b) a new class `ElimLaws` in `LibLogRel/Syntax/ElimLaws.v`,
  instantiated in the rows' `AutoSubst/Extra.v`; (c) the laws as
  hypotheses of the library's section. Chosen: (b), since it leaves the
  files that already take `BaseFormerLaws` unchanged and, like
  `SigIdLaws`, groups the laws of formers with binders. Reversing costs
  merging two fields into `BaseFormerLaws` and one `Context` line per
  file taking `ElimLaws`; it stops being cheap once many library files
  take both classes. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how `LibLogRel/ValidityInduction.v`, moved from D2's and
  D2-W's `Validity/Induction.v`, gets the uniqueness of identity proofs
  on contexts that `invValidityEmpty` and `invValiditySnoc` use, which
  the rows got from their derived `EqDec term`. Options: (a) decidable
  equality of the terms, `EqDec term`, as a section hypothesis of the
  two lemmas, found by instance resolution in the rows; (b) `UIP (list
  term)` as the hypothesis; (c) a field of a class of the terms. Chosen:
  (a), since every rung derives `EqDec term` with Equations and
  instance resolution then supplies it with no change in the rows,
  while (c) would add a field to every instance. Reversing costs
  changing one hypothesis in one library file; it stops being cheap
  once other library files take the same hypothesis. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how `LibLogRel`'s normalized witnesses of reducibility
  (`LogRelNormalRed.v`, moved from D2 and D2-W) split an equation
  between two Π, Σ or identity types, which the rows' `redSubst` did by
  `injection` on their constructors. Options: (a) three fields,
  `Prod_inj`, `Sig_inj` and `Id_inj`, added to `TermFormerLaws` beside
  `Succ_inj` and `Refl_inj`, the two rows' instances gaining a line
  each; (b) a new class of the three laws; (c) the three laws as
  hypotheses of the library's section. Chosen: (a), since the class
  already holds the injectivity of the other formers that the library
  needs and has only these two instances. Reversing costs moving three
  fields and their instance lines; it stops being cheap once a system
  whose formers are not injective instantiates `TermFormerLaws`.
  Decided under the reversible-decision rule; the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how `LibLogRel`'s reflection for the logical relation
  (`LogRelNeutral.v`, moved from D2 and D2-W) learns that ℕ and
  identity types are positive types, which D2's and D2-W's proofs got
  from the constructors of their `isPosType`. Options: (a) two fields,
  `isPosType_Nat` and `isPosType_Id`, added to `WhTypeLaws` beside
  `isPosType_U` and `isPosType_Empty`, the two rows' instances gaining
  a line; (b) a new class of the two laws; (c) the two facts as
  hypotheses of the library's section. Chosen: (a), since the class
  already holds the positivity of the other formers and has only these
  two instances. Reversing costs moving two fields and two instance
  lines; it stops being cheap once a system with no positive ℕ or
  identity type instantiates `WhTypeLaws`. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how `LibLogRel` states what the weakening of D2's and
  D2-W's logical relation needs of their terms beyond `PiLaws` and
  `SigIdLaws`: that renaming fixes the universe, ℕ, zero and the empty
  type and goes under the successor, and that weak-head normal forms,
  neutrals and (positive) types are stable under renaming. Options:
  (a) two new classes, `Syntax/BaseFormerLaws.v` and `WhRenLaws.v`,
  instantiated in D2's and D2-W's `AutoSubst/Extra.v` and
  `LogicalRelation/Definition/Prelude.v`; (b) the renaming laws as
  fields of `PiLaws` and the normal-form laws as fields of
  `WhTypeLaws`; (c) leave the weakening in the rows. Chosen: (a),
  since (b) would make D3 and D5, whose universes take levels, give a
  universe law for `PiLaws`, and would add a renaming to `WhTypeLaws`,
  which every section of the logical relation takes, while (c) leaves
  about 300 lines stated twice. Reversing costs merging the fields into
  the other classes and their instances, one batch; it stops being
  cheap once more library files take the classes.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how the ladder's deduplication states the laws of
  renaming through Σ types, pairs, the projections, identity types,
  reflexivity and J for D2 and D2-W too, which have no universe levels
  and so could not instantiate `FormerLaws`, whose fields included the
  universe's. Options: (a) split the laws through Σ and identity types
  out of `FormerLaws` into a class `SigIdLaws`, with those through
  pairs, the projections, reflexivity and J added, `FormerLaws`
  keeping the universe's, as the entry of 2026-11-04 on `PiLaws` did;
  (b) make `SigIdLaws` a superclass of `FormerLaws`; (c) leave D2's and
  D2-W's laws in the rows. Chosen: (a), since (b) changes every
  explicit use of the fields as (a) does and adds a coercion, and (c)
  leaves eight laws proved four times. Reversing costs merging the
  classes back in the three `UnivalenceAxioms*.v` files and the four
  rows' instances; it stops being cheap once more library files take
  `SigIdLaws` alone. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the map's coherence defect from the review 39116fc, that
  `LibLogRel` states three laws of renaming twice. Options: (a) as the
  defect's entry proposed, the sections of `UnivalenceAxioms*.v`,
  `SigIdGenericComp.v` and `SigIdGenericEta.v` take
  `SubstFunctionLaws` and use `shift_upRen` and `wk_up_ren_on`; (b) the
  laws are proved once at Autosubst's `up_ren`, which needs only
  `RenamingLaws`, in `Syntax/WellWeakeningLemmas.v`, and
  `Syntax/WeakeningSubstLemmas.v` derives the versions at the systems'
  lifting of renamings (`up_ren_fun`) from them by `up_ren_fun_eq`.
  Chosen: (b), since it leaves one proof of each law as (a) does, while
  (a) would add three functions and an instance to every lemma of five
  files and to every use of them in D2 to D5. Reversing costs one batch
  in `LibLogRel`; nothing outside the library builds on the choice.
  Decided under the reversible-decision rule; the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the backlog line of 2026-10-20 from the review of D4:
  D5's `DecidabilityAxioms.v` is D4's `Decidability.v` with its names
  prefixed `d5_`. Options: (a) a `LibLogRel` file generic over the terms
  whose six definitions take the context of the axioms, its
  well-formedness and the system's six decision procedures as section
  hypotheses, each row passing its own; (b) leave the two files in the
  rows. Chosen: (b), since each definition applies its row's procedure
  to the axioms in one line, so (a) would replace each application by
  an application to more arguments and add a library file, as the
  decision of 2026-11-02 on `ComGlueLaws.v` found for a like case; the
  examples, which invert the row's own typing, would stay in the rows
  either way. Each file's header says why. Reversing costs one batch
  that writes the library file; nothing builds on the choice. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how `LibLogRel` states the laws of renaming and
  substitution through abstraction that the rules of the identity
  function and of composition (`LibLogRel/SigIdGenericComp.v`) need,
  for D2 and D2-W too, which have no universe levels and so cannot
  instantiate `FormerLaws`, whose fields include the universe at each
  level. Options: (a) split `FormerLaws` into a class `PiLaws` of the
  laws through variables, Π, abstraction and application, which every
  rung instantiates, and `FormerLaws` of those through Σ, identity
  types and the universes, its users taking both; (b) a second class
  restating the laws through variables, Π and application beside
  `FormerLaws`'s; (c) give D2 and D2-W a universe at each level. Chosen:
  (a), since (b) states the same laws twice and (c) changes two
  systems' syntax. Reversing costs merging the two classes back in the
  three `UnivalenceAxioms*.v` files and D4's and D5's instances; it
  stops being cheap once more library files take `PiLaws` alone.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on part (a3) of the ladder's deduplication, D4's and D5's
  `AxiomsTyping.v` from `LibLogRel/UnivalenceAxiomsTyping.v`, whose
  proofs need the formation of the universe at each level (`wft_U`)
  and the decoding of codes (`wft_el`), fields of D3's and D5's
  `WfTypeLevelProperties`. Options: (a) split the two fields from both
  level classes into a library class, as the plan in GOAL.md said,
  which changes the two classes, their bundles, their four instances
  and every context that uses the fields; (b) take the two rules as
  hypotheses of the library's section, each row passing its own
  fields. Chosen: (b), since it touches no class or instance and only
  these eight lemmas need the rules. Reversing costs replacing two
  hypotheses by a class in one library file and the rows' three proofs
  that pass them; it stops being cheap once another library file
  takes the same two hypotheses. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-04: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how D4 (`MLTTUnivalence`) reaches the axioms stated
  once in `LibLogRel/UnivalenceAxioms.v`, part (a1) of the ladder's
  deduplication. Options: (a) D4 imports `LibLogRel` directly, its row
  of the import table in `systems-and-layers.md` and
  `check_standards.py` gaining `LibLogRel`, as D3's and D5's rows have;
  (b) D3 re-exports the library's axiom files, so that D4 keeps
  importing D3 only. Chosen: (a), since D3 does not assume the axioms
  and (b) would put files about them in a system without them.
  Reversing costs one line in each copy of the table and a re-export
  in D3; it stops being cheap once parts (a2) and (a3) import the
  library from D4's other files as well. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-02: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on part (s3d2) of the shared cubical library
  ([lib-cubical.md](../plans/lib-cubical.md)), C2's to C4's
  `ComGlueLaws.v`: eighteen laws of the three substitutions through the
  definitions of `ComGlue.v` and `Equivalences.v`, each proved by
  unfolding, computing through the row's term formers (`cbn [tm_dsubst
  ...]`) and rewriting with the row's laws. Options: (a) share them by
  the parts' technique, with each row's computation of each
  substitution through each term former it meets (Σ, Π and path types,
  variables, application, pairs, projections, path abstraction and
  application, `glue`, `unglue`, `tsplit`, `com`, and C1a's through
  `cor`, `ceq` and `call`) as a hypothesis proved by `eq_refl`: about
  110 hypotheses in three sections, so that each row keeps its
  eighteen statements and passes about 40 lines of arguments for about
  70 lines of proofs, while the library gains about 400 lines; (b)
  leave the file in the rows, as the sizing of 2026-10-22 left the
  inductions over each row's syntax, whose proofs also run over each
  row's constructors, and go on to (s4). Chosen: (b), since (a) adds
  more lines than it removes. Reversing costs one batch that writes
  the library file, and nothing builds on the choice. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-02: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the next work once part (r5) of D3's and D5's generic
  interface had landed, with no cell startable, no review due and no
  defect or experiment open. Options: (a) part (s1) of the shared
  cubical library ([lib-cubical.md](../plans/lib-cubical.md)), starting
  with the laws of `SubstLaws.v` derived from its inductions, by the
  technique its entry of 2026-11-01 checked (a `Section` over the
  operations and laws, each row taking a lemma as `Definition x := gen
  lib_x`); (b) the ladder's deduplication, whose next step needs a new
  class of laws of renaming and substitution through the term formers
  (the backlog's lines on D4's and D5's axiom files), not yet designed.
  Chosen: (a), since its parts and technique are written down and (b)
  must be designed first; both rank alike (entry of 2026-10-22).
  Reversing costs only the order of batches, and (a)'s files, if
  undone, return to the rows' own proofs. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-02: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the predicate of normal forms that makes C4-SNe's Norm
  present (entry of 2026-10-23 on its cell). Options: (a) neutral and
  normal terms indexed by shapes of types, η-long, as C1b-SNe's and
  C4's, with C4's shape `SEl` admitting any normal form at the decoding
  of a neutral code; (b) neutral and normal terms with no index:
  β-normal, with no path application at an endpoint and no `if` on a
  constant, but a neutral at a path type counts as normal. Chosen: (b).
  Under (a), a normal code of a path type takes its endpoints at the
  shape of its line at `0` and `1`, while readback reads the line at a
  fresh dimension; relating the two needs the shape of a type's
  reading stable from stage to stage, which C4-SNe's model, read stage
  by stage, does not give (the reason `Computability.v` asks for
  `stable`). Readback's outputs are η-long in fact, at path types, but
  (b) does not say so. Reversing costs restating `NormalForms.v` and
  the readback lemma with an index, and stays cheap until a Dec or Cons
  of C4-SNe builds on the predicate. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-02: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on where C2-Plain's checker takes its test of pointed
  hypotheses (`pointed`, `pointed_prime`), which C2's and C3's
  `Primes.v` stated identically with the prime faces they rest on.
  Options: (a) restate them in C2-Plain; (b) require C2's `Primes.v`,
  qualified, beyond what C2-Plain's row in `systems-and-layers.md`
  names it as taking from C2; (c) move them, with `face_entails` and
  `face_prime`, which mention no judgment, into a new
  `CartesianInterval/Pointed.v`, imported by C2's, C3's and C2-Plain's
  checkers. Chosen: (c), since a variant does not copy a sibling
  (`systems-and-layers.md`) and the statements hold unchanged for the
  interval; no statement changes, and C2's and C3's `Primes.v` stay
  identical to each other. Reversing costs moving four declarations
  back; it stays cheap, since nothing else builds on the file's place.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-02: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the next work once C3's Dec was present, with D4's and
  D5's Cons and C4's Norm, Dec and Cons blocked on the owner and no
  review, defect or experiment open. Options: (a) the cells of the
  variant rows C2-Plain and C4-SNe that are not part of their
  experiments, in map order, starting with C2-Plain's Safe; (b) part
  (s1) of the shared cubical library; (c) the ladder's deduplication.
  Chosen: (a), since its cells are items of rule 4 of the selection
  list, while (b) and (c) are taken only when no item of that list can
  be started (owner decision of 2026-10-19, entry of 2026-10-22); rule
  2 defers (a) behind experiments and work on the path to the target,
  none of which can now start. Reversing costs only the order of
  batches; it stops being cheap never, since the variants' cells and
  the libraries do not build on each other. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how part (l4c) of the plan lifting plainness in C3
  ([c3-plainness.md](../plans/c3-plainness.md)) gets the equivalence
  of a Glue line at one environment, where `com_glue` contracts fibers
  by the equivalence's second component but the clause of glued Glue
  types asked only its function glued. Options: (a) the clause asks
  the whole equivalence glued at `equiv T B`, as a term by Gluing.v's
  relation, which the rule of Glue types already has from its premise;
  (b) `glued_com_at` takes the equivalence's gluing as a hypothesis,
  which the `s1ind` case would have to supply from the motive's
  validity at each instance. Chosen: (a), since the rule's premise
  gives it at no cost and (b) moves the work into every caller; split
  as (l4c1) to (l4c3), (l4c1) the clause, landed with this entry.
  Reversing costs (l4c1)'s edits to five files, cheap until (l4c2)
  builds on the clause. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of part (l4b) of the plan lifting plainness
  in C3 by (a′) ([c3-plainness.md](../plans/c3-plainness.md)). Built,
  (l4b) found that the glued `s1ind` at a stuck composition is glued
  to a composition at its motive's line, by the gluing's Kan property
  at one environment, which C3 proves only at lines free of Glue types
  (`GluingComAtAll.v`); C2's `if`, whose part (l4b) this ports, needs
  none. Options: (a) land (l4b) for `if`, for type reification and for
  `s1ind` at normal forms, keeping plainness in the fundamental lemma,
  and add (l4c), that Kan property at Glue lines, and (l4d), plainness
  dropped from `s1ind` and the fundamental lemma; (b) hold (l4b) until
  the Kan property at Glue lines is proved. Chosen: (a), since each
  part leaves `make verify` green and no statement weakens, the
  fundamental lemma keeping its plainness premise until (l4d).
  Reversing costs only the order of parts, cheap until (l4c) lands.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the re-plan of C3's Dec parts built on plainness and of
  C4's (n4), which the decision of 2026-10-31 on C3's Dec provides once
  C2 decides without plainness, as it has since part (l6b) of C2's plan.
  Options: (a) lift plainness in C3 by (a′), porting C2's parts (l1)
  to (l6b) onto C3's files, the circle's `s1ind` motive with `if`'s;
  (b) keep C3's Dec for plain terms and record plainness as a boundary
  of C3 alone. Chosen: (a), since C3's files are C2's with the circle
  added, so each part is a port of a landed commit, and (b) would leave
  C3 deciding less than the system below it; C4's (n4) is stated for
  all terms, by (a′), when C4 is unblocked. Plan:
  [c3-plainness.md](../plans/c3-plainness.md), part (l1) landed with
  this entry. Reversing costs the parts landed, cheap until (l4b)
  drops plainness from the glued fundamental lemma. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on C2's Dec cell once part (l6b) of the plan lifting
  plainness by (a′) landed, and on what that part removes. Equality is
  decided for all terms, and typing by the bidirectional checker on its
  fragment, which also asks that `glue` and `unglue` stand under absurd
  hypotheses or pointed ones not entailing their cofibration (decision
  of 2026-10-23 on the checker's fragment). Options: (a) present, as
  C1c's Dec is with its checker's fragment; (b) partial, the fragment's
  dependence on the hypotheses counted as a restriction. Chosen: (a),
  since in both systems the fragment is where the checker's modes and
  annotations determine a type, and every judgment is decided on
  well-formed inputs in that fragment, conversion on all; the map
  check (`scripts/check_map.py`) admits LibCert's `PropDecidersOn` as a
  present cell's certificate when its conversion domains are
  unrestricted. `Plain.v` stays, though nothing in C2 uses it: its
  three laws are audited, and removing headline theorems is the
  owner's (rule 4); `PlainDec.v`, `plain_equiv` and `plain_whd`, not
  audited, are removed. Reversing (a) costs one map cell and the
  check's line; it stays cheap. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on part (l6) of [c2-plainness.md](../plans/c2-plainness.md),
  the decision without plainness. Its plan compared types by their
  normal forms; with (l4b) every term is related to its normal form, so
  the decider of terms needs no plainness, and the decision of types by
  inversion (`TypeDecision.v`) asked plainness only to pass it to that
  decider. Options for types: (a) keep inversion, dropping plainness;
  (b) compare normal types, which needs completeness of type readback
  stated for normal types and `nfty_of_unique`. Chosen: (a), since it
  needs no new lemma and leaves every statement closed; (b) stays open
  as a technique comparison, at the cost of one batch. Split: (l6a)
  the deciders of terms and types, under hypotheses face by face, and
  the certificate's conversion on all inputs, landed with this entry,
  with the checker's calls to them; (l6b) the checker's domains, the
  certificate's fragments and C2's Dec cell, since the checker's
  domains are its own statements, across seven files. Reversing costs
  the order of a batch. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how C2's gluing relates a Glue type's equivalence for
  part (l4) of [c2-plainness.md](../plans/c2-plainness.md), and on the
  part's split. Reifying a glued Glue type reads its equivalence back
  at `equiv T B` at the faces, which needs the equivalence related to
  that readback; `equiv T B` is not a subterm of the Glue type, and the
  relation of glued types recurs on the shape. Options: (a) glue the
  whole equivalence at `equiv T B`'s shape, which reification can use
  only with `equiv T B` glued at any closure, needing laws of glued
  types under renaming and shifting of the closure that C2 lacks; (b)
  ask that every readback of the closure's equivalence at `equiv T B`
  be a normal form the syntactic one is related to, as (l1) asks of
  `cteq`, which the rule of Glue types gets by reification where
  `equiv T B` is glued valid, at every glued substitution
  (`GluingEquiv.v`'s `gw_equiv`, after `NbeSemEquiv.v`). Chosen: (b),
  since its laws are those of readback and the validity of `equiv T B`
  composes the glued rules of formation as `NbeSemEquiv.v` composes
  the semantic ones. Split: (l4a) the clause, `gw_equiv`, the rule of
  Glue types and the fundamental lemma's case at Glue types, landed
  with this entry; (l4b) reification of Glue types and plainness
  dropped from the rule of `if`, the fundamental lemma and
  `norm_sound`. Reversing costs the clause's conjunct and its uses,
  cheap until (l4b)'s reification builds on it. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of [c2-plainness.md](../plans/c2-plainness.md)
  at part (l3). Adding (a′)'s normal Glue types to C2's `nfty_of` adds
  a constructor to relations that NfOfRen.v, NfOfCtx.v and NfOfUnique.v
  prove things of by one mutual induction, so each needs its case in
  the same batch for `make verify` to stay green. Options: (a) (l3)
  takes the uniqueness of normal types, the half of (l5) on types,
  with `ty_eq_faces`; (b) a second relation of normal types beside
  `nfty_of`, merged later. Chosen: (a), one relation and no merge; (l5)
  keeps the uniqueness of terms whose `if` motives have Glue types.
  Reversing costs only the order of parts. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how C2's completeness model relates the equivalences of
  two Glue closures for (a′)'s readback of Glue types, part (l1) of
  [c2-plainness.md](../plans/c2-plainness.md). `cteq` relates them now
  only by their functions; (a′) reads the whole equivalence `f : equiv
  T B` at the faces, so equal closures must agree on it, but `equiv T
  B` is not a subterm of the Glue type and `cteq` recurs on the type.
  Options: (a) `cteq` asks that the equivalences read back, from some
  fuel on, to one normal form at `equiv T B`, at every renaming and
  later stage where the cofibration holds; (b) `cper` at `equiv T B`
  written out of `T`'s and `B`'s relations; (c) a stronger relation
  beside `cteq`, with a fundamental lemma of its own for types, as
  `ckv` is for the Kan predicate. Chosen: (a): type readback is its
  only reader, its PER laws are those of equality, and the semantic
  rules get it from reification at `equiv T B`; (b) restates three
  type formers' clauses inside the Glue clause, and (c) a second set of
  laws. Reversing costs the conjunct and its uses, cheap until (l2)'s
  type readback builds on it. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the next step of lifting plainness in C2 after the
  experiment "Soundness of (a′) on C2-Plain" found (a′) sound
  (`docs/experiments/plainness-soundness.md`). Two halves stay
  untested: the clause of `com` at Glue types, and the uniqueness of
  terms related to one normal form, which the decision of equality
  needs and which (a′) makes new, since a normal Glue type relates its
  open terms in contexts extended by two partial types that are equal
  only at the faces. Options: (a) an experiment on uniqueness on
  C2-Plain, ending in C2-Plain's decision of equality, then the clause
  of `com`; (b) the clause of `com` at Glue types first, in C2 or a
  variant with Π, Σ and paths; (c) plan lifting plainness in C2 now.
  Chosen: (a), the smallest test that could change the plan (rule 1):
  a failure sends the question back to option (d) before any work on
  `com`, and it needs no new system. Budget: four batches. Reversing
  costs only the order of batches. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on C2-Plain's `T_unglue`. Functionality of substitution
  needs, at `unglue`, the open terms of its equivalence equal at two
  substitutions, which only the Glue type's formation types, and
  `T_unglue` asked only the typing of its argument; presupposition,
  which would give the formation, itself needs functionality at `if`.
  Options: (a) `T_unglue` takes the Glue type's formation as a
  premise, as C2's takes its equivalence's typing, admissible once
  presupposition holds; (b) keep the rule and prove functionality and
  presupposition in one induction, functionality stated for equations
  too. Chosen: (a), one premise against an induction over every rule
  of equality; the completeness proof needed one intro pattern
  changed. Reversing costs (b)'s induction and the premise's uses; it
  stops being cheap once (q3) to (q6) of the experiment below read the
  premise. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the next work after C4's Norm, Dec and Cons were
  blocked on the owner (entry below) with D4's and D5's Cons. Options:
  (a) the experiment "Soundness of (a′) on C2-Plain", the first step
  that the verdict of "Lifting plainness from C2's Dec" names for
  lifting plainness in C2, the open part of C2's Dec, the first
  unfinished row of section 7; (b) part (s1) of the shared cubical
  library, which ranks as the ladder's deduplication (entry of
  2026-10-22) and so only when no higher item can be started; (c) the
  cells of the variant rows C2-Plain and C4-SNe that are not part of
  their experiments, long work no decision waits on (rule 2). Chosen:
  (a), as an experiment of six batches (rule 1), since its outcome
  selects how C2's Dec goes on, by (a′) or by option (d), and (b)
  ranks below it; it decides the open question that the decision of
  2026-10-31 on C3's Dec left in the backlog as option (b). Reversing
  costs only the order of batches. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: open, for the owner (rule 4 of `selecting-work.md`'s
  "Evidence first, and decide what can be undone"): C4's Glue codes on
  their cofibration. Found planning C4's Norm part (n3d8g7c4), the
  Kan predicate at the universes ([c4-norm.md](../plans/c4-norm.md)).
  `E_com_U` and `E_com_tube` together equate, under the tube's
  cofibration, `com_u`, a code of a Glue type whose cofibration holds,
  with the tube's code at the target: `Examples.v`'s `com_u_tube`
  derives `com_u d0 d1 (ceq d0 d0) (cbool 0) (cbool 0) ≡ cbool 0 : TU
  0` in the empty context. But `readback_code` reads a Glue code whose
  cofibration holds as `cglue ctop t abort b`, a normal form
  (`nf_cglue_face`), apart from its part: at fuel 30, `vm_compute`
  reads the two sides as `cglue (ceq d0 d0) (cbool 0) abort (cbool 0)`
  and `cbool 0`. So the completeness model cannot relate them
  (`urel` asks equal readbacks, `urb_rel`), the Kan predicate at `TU
  j` fails its clause at the tube, and the fundamental lemma fails at
  `E_com_tube` in a universe; the plan's (n3d7b2) chose `urb_rel`
  believing no rule equates such a code with its part. Options: (a)
  a rule `E_cglue_face`, `cglue c t f b ≡ t : TU l` where `c` holds,
  as the paper has: it elides `El` (MSCS 2021, published version,
  §2.12, p. 449), and its `com_U` meets the boundary equation under
  `α` by the face equation of Glue types (p. 450), with
  `readback_code` reading such a code as its part's and
  `nf_cglue_face` removed; it adds a case to every induction on C4's
  judgments (about eleven syntactic files and the semantic rules at
  Glue codes) and changes the readback at the universes; (b) C4's
  Norm, Dec and Cons restricted to terms with no composition in a
  universe, a weaker target whose fundamental lemma must still avoid
  the equation through `E_trans`; (c) `E_com_U` dropped, a departure
  from the paper. Recommendation: (a), which keeps C4 the paper's
  theory and the route of its Norm; the earlier record of (n3d7b2)
  names such a rule, a change to C4's syntax and present cells, as the
  owner's. Until decided, C4's Norm, Dec and Cons are blocked, and so
  is C5, which starts after them.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on what C4's Norm part (n3d8g7c3), the Kan predicate at a
  valid Glue line ([c4-norm.md](../plans/c4-norm.md)), proves and
  what it leaves to (n3d8g7c5). C4's `ckan_at_glue_glue_valid` and
  `ic_kan_widened` ask the Glue types' parts equal at the predicate's
  level `l`, which `ckv` does not record, and the plan put the case of
  a decoding on the right off the cofibration through
  `ckan_at_el_r`, whose premises are the predicate at the abstraction
  of the decoding's code, a line the induction of (n3d8g7c5) reaches.
  Options: (a) take both as hypotheses of `ckan_line_glue`, for
  (n3d8g7c5) to give; (b) put a level into `ckv`'s clause at Glue
  types, and the decoding case into this part with the decodings'
  premises as hypotheses. Chosen (a): `ckan_line_glue` asks the parts
  equal at `l` where the right side's head is a Glue type, and the
  predicate at each stage off the cofibration where it is a decoding,
  as `ckan_line_glue_cases` states it; the decoding on the cofibration
  is discharged here, by `ckv_el_r`. Why: `ckan_at l` assumes the two
  types equal at `l` along the line, so the predicate at a level the
  types do not reach is vacuous and (n3d8g7c5) can state its induction
  with the line's equality at `l`, from which it must read the parts';
  (b) changes landed files (`NbeKanValid.v` and its laws) before the
  induction that would use the level is written. Reversing it costs
  restating `NbeKanLineGlueAll.v`'s last theorem; it stops being cheap
  once (n3d8g7c5) lands. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7c), the Kan
  predicate at every valid line ([c4-norm.md](../plans/c4-norm.md)).
  Options: one part per C3 (d3f4c) file, with the universes inside the
  last; or the universes as a part of their own before the last.
  Chosen five parts: (n3d8g7c1) a valid Glue line by its cases and two
  valid Glue lines off their cofibrations (C3's `NbeKanLineGlue.v`,
  `NbeKanLineGlueOff.v`); (n3d8g7c2) constant lines
  (`NbeKanLineConst.v`); (n3d8g7c3) the predicate at a valid Glue line
  (`NbeKanLineGlueAll.v`); (n3d8g7c4) the universes, with the predicate
  at the lines of the level below as a hypothesis; (n3d8g7c5) the
  predicate at every valid line (`NbeKanLineAll.v`), by induction on
  the level and the size. Why: the first three restate C3's files with
  C4's levels and decodings; the universes are new to C4 and large, and
  stated against a hypothesis they leave the last part an assembly.
  In (n3d8g7c1), `ckan_line_glue_cases` takes the right side's head
  that is a decoding by two hypotheses of its own, beside C3's at two
  Glue types, so C3's later proofs carry over. Reversing it costs
  re-planning parts not started; it stops being cheap once (n3d8g7c4)
  lands. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7b) and the clauses
  of its validity of a pair (`ckv`) at the universes and at `TEl`
  ([c4-norm.md](../plans/c4-norm.md)). Split: three parts after C3's
  (d3f4b) files, (n3d8g7b1) `ckv` and its laws (`NbeKanValid.v`),
  (n3d8g7b2) its closure under substitutions of dimensions
  (`NbeKanValidDsubst.v`), (n3d8g7b3) its closure under substitutions
  (`NbeValidSubst.v`). Clauses, options: (i) a decoding valid with any
  type it equals at every substitution of dimensions, with no
  components, and a type whose right head is a decoding valid when
  its own components are valid with themselves; (ii) a decoding
  valid only with a decoding, its codes' validity asked as a term
  judgment; (iii) both sides' components asked when either side is a
  decoding. Chosen (i), with two universes valid with each other with
  no components, as `bool` is. Why: the Kan predicate at a decoding
  comes from the codes it reads (`NbeKanElLeft.v`, `NbeKanElEl.v`),
  whose decoded types are read from values, not from syntactic
  components, so components of a decoding would not be used; C4's
  `cteq` relates a decoding to types of every head (`teq_el_l`,
  `teq_el_r`), so (ii) would leave valid pairs out; and (iii) is not
  structural in the left side, while (i)'s left side's components keep
  `ckv_l` true. Untested: whether the predicate at every valid line
  ((n3d8g7c)) also needs, against a left decoding, the right side's
  validity with itself, which `ckan_at_el_l` asks as the right side's
  Kan predicate; if so the clause grows by a validity of one type, as
  C3's `cvt` (`NbeValidDeep.v`). Reversing it costs restating
  `NbeKanValid.v` and the parts after it; it stops being cheap once
  (n3d8g7c) builds on these clauses. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g7a4)
  ([c4-norm.md](../plans/c4-norm.md)). Options: one batch adapting C3's
  `NbeKanIcomContr.v` and `NbeKanIcomKan.v`; or two, one per file.
  Chosen two: (n3d8g7a4a) the fibers over the compositions in the base
  and the contractions, after `NbeKanIcomContr.v`; (n3d8g7a4b) `ic_kan`
  of the widened tube, after `NbeKanIcomKan.v`. Why: C4's `fiber_ok`
  (`NbeKanFiber.v`) also asks a fiber's parts at renamings after later
  stages, which C3's does not, so the second file is not a restatement
  of C3's and needs its own plan; the first is. Reversing it costs
  nothing but merging two parts' plans; it stops being cheap once
  (n3d8g7a4b) lands. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on C4's Norm part (n3d8g6e) and the split of (n3d8g7)
  ([c4-norm.md](../plans/c4-norm.md)). (n3d8g6e), composition at the
  universes, reads `com_u`, a Glue code whose equivalence is
  `coe_is_equiv`, a coercion along a line of `is_equiv` types built
  from the tube's decodings; relating two such values asks the Kan
  predicate at lines of decodings at the level below, which the plan
  gives only in (n3d8g7). Options: (n3d8g6e) first, with the predicate
  at those lines as a hypothesis; or (n3d8g6e) moved into (n3d8g7)'s
  predicate at every valid line, by induction on the level. Chosen the
  second, as the plan's own condition for (n3d8g6e) directs. (n3d8g7)
  splits after C3's (d3f4): (n3d8g7a) fibers, contractions and the
  incoherent composition's premises for the widened tube, in four
  parts after C3's files; (n3d8g7b) validity at every substitution of
  dimensions; (n3d8g7c) the predicate at every valid line, with the
  universes; (n3d8g7d) the semantic rules of composition. Why: C3's
  order built its predicate at every valid line from these files, and
  C4's differ from them only in its relations. Reversing it costs
  re-ordering parts not started; it stops being cheap once (n3d8g7c)
  is built on the level induction. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on C4's Norm parts (n3d8g6d4b) and (n3d8g6d5b)
  ([c4-norm.md](../plans/c4-norm.md)), reached after (n3d8g6d5a) as the
  decision of this date on their order asked. Options: (n3d8g6d4b), a
  right side related to `TEl c` along the line read as the reflection
  of the neutral composition, by induction on the line's derivation,
  with (n3d8g6d5b) after it; or neither, with `ckan_at_el_l`'s neutral
  hypothesis discharged by inversion on the line's derivation at its
  generic point, which `ckan_prem` holds. Chosen the second, as
  (n3d8g6d5b), landed (`NbeKanElEl.v`): against a decoding the
  derivation is `teq_el_l` or `teq_el_r`, where `ckan_at_el_l` or
  `ckan_at_el_r` asks nothing at neutral codes, or `teq_ne`, which
  gives `ckan_at_el_ne`'s hypothesis (`ckan_at_el_el`); against a right
  side at its head that is not a decoding, only `teq_el_l` applies
  (`ckan_at_el_head`). Left is a right side that is a Glue type whose
  cofibration holds, related by `teq_glue_r`, which goes to the
  predicate at every valid line ((n3d8g7)) through the predicate at
  Glue types. Why: it needs no reading of the right side's composition
  at neutral codes, and Rocq checked it. Reversing it costs
  (n3d8g6d4b) as first planned, if (n3d8g7) meets a Glue right side
  that its predicate at Glue types does not reduce; it stops being
  cheap once (n3d8g7) builds on these two theorems. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the order of C4's Norm parts (n3d8g6d4b) and (n3d8g6d5)
  ([c4-norm.md](../plans/c4-norm.md)). (n3d8g6d4b), the right sides
  other than a decoding at a neutral code, waits on the plan's "Open"
  question, which only the predicate at every valid line ((n3d8g7))
  tests; (n3d8g6d5), `ckan_at_el_l`'s hypothesis discharged, needs for
  a right side `TEl c'` at neutral codes only (n3d8g6d4a). Options:
  (n3d8g6d4b) next, deciding the "Open" question first; or split
  (n3d8g6d5) into (n3d8g6d5a), the right side `TEl c'` whose code line
  reads a neutral code with the same `unlift` wherever the left one
  does, and (n3d8g6d5b), the other right sides with (n3d8g6d4b), and
  land (n3d8g6d5a) first. Chosen the second: it completes the case
  that `teq_ne` relates, which either answer to the "Open" question
  needs, and leaves that question to (n3d8g7)'s evidence. Reversing
  costs only the order; it stops being cheap once (n3d8g6d5b) lands.
  Decided under the reversible-decision rule; the owner may overturn
  it.

- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g6d4)
  ([c4-norm.md](../plans/c4-norm.md)), a right side related along the
  line to `TEl c` reading, where `c`'s code line reads a neutral code,
  the reflection of the same neutral composition. The plan's "Open"
  note, untested, finds that the predicate at every valid line
  ((n3d8g7)) may reach this case only for a right side `TEl c'` whose
  code line reads a neutral code with the same `unlift` (`teq_ne`).
  Options: one part, by induction on the line's derivation; or
  (n3d8g6d4a) the case of such a right side `TEl c'`, which either
  route needs (the base of the induction, or all of it), and
  (n3d8g6d4b) the other right sides or none, decided when reached.
  Chosen the second: it lands what both routes share first and leaves
  the open question to evidence. Reversing costs merging the parts; it
  stops being cheap once (n3d8g6d4b) lands. Decided under the
  reversible-decision rule; the owner may overturn it.

- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on `vcom_el`'s case at a neutral code (`Evaluation.v`), and
  the parts of C4's Norm part (n3d8g6d) not yet landed
  ([c4-norm.md](../plans/c4-norm.md)). Found when planning (n3d8g6d3):
  the code line is read at the generic point of the direction, but at
  the target `r'` it can read a code (a neutral path of codes reads its
  endpoint there, `vpapp`), and `vcom_el` returns the neutral
  composition as a bare `RNf` whatever the target decodes to. At the
  decoding of a code of Π types, readback then gives `lam abort`
  (`vapp` of a bare normal form is `RNf abort`), not a normal form of
  the composition, so gluing (n4) could not hold there; `vif` and
  `vs1ind` reflect their neutrals at their motives' instances.
  Options: keep the bare normal form, which the completeness model's
  relations accept but gluing would not; or reflect the neutral
  composition at `TEl c` at the target (`reflect n (TEl c) rho
  (dscons r' d) (com ...)`), as `vif` does. Chosen the second: it is
  what soundness needs, and it fits `cagree`'s neutral disjunct
  (`cneu`), which compares reflections at the closures. The parts not
  yet landed are re-split: (n3d8g6d3) the reflection in `vcom_el`, the
  evaluator's laws re-proved (statements unchanged) and `NbeComElNe.v`
  restated; (n3d8g6d4) a right side related along the line to `TEl c`
  reads, at such a stage, the reflection of the same neutral
  composition at its own target, by induction on the line's derivation,
  split when reached; (n3d8g6d5) `ckan_at_el_l`'s hypothesis discharged
  through `cneu`. Reversing costs restoring the bare normal form and
  the proofs of (n3d8g6d3); it stops being cheap once (n3d8g6d4) lands.
  Decided under the reversible-decision rule; the owner may overturn
  it.

- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g6d), the stages where
  the code line of a composition at `TEl c` reads a neutral code
  ([c4-norm.md](../plans/c4-norm.md)), which `ckan_at_el_l`
  (`NbeKanElLeft.v`) takes as a hypothesis. Found when reached: there
  the composition reads `vcom_el`'s neutral composition, a normal form
  `com (TEl (unlift e)) r r' (disj (faces a)) Ts b` of the readbacks
  of its tube at the faces and of its base; the relation at a neutral
  decoding asks equal normal forms, so the right side's composition
  must read the same one, and `FacesCanon.v`'s `faces_iff` makes the
  faces of the two sides' agreeing cofibrations equal. Options: one
  part; or (n3d8g6d1) the reading of the composition at such a stage,
  up to the fuel, as `vcom_el` at the neutral, (n3d8g6d2) its tube's
  and base's readbacks defined there, so that it reads a normal form,
  (n3d8g6d3) a right side related along the line to `TEl c` reading
  the same normal form there, by induction on the line's derivation,
  and (n3d8g6d4) the hypothesis discharged, with the right side's
  composition, related to itself by `rr_kan`, as the computation it
  agrees with. Chosen the second: each part is of one kind (fuel,
  readback, inversion, assembly), and (n3d8g6d3) is the one whose
  failure would change the route, so it is split further when
  reached. Reversing costs re-splitting parts not yet landed; it stops
  being cheap once (n3d8g6d2) lands. Decided under the
  reversible-decision rule; the owner may overturn it.

- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g6c4d), the Kan
  predicate with a decoding of a code on the left
  ([c4-norm.md](../plans/c4-norm.md)). Found when reached: assembling
  the predicate stage by stage (`cper_glue`) needs, besides the code
  stages, the base and tube stages and the right side's composition
  related to itself, which ask the right side's Kan predicate with
  itself at later stages and its premises read off those against
  `TEl c`; and stages where the code line is neutral, which
  (n3d8g6d) gives, enter as a hypothesis. Options: one part; or
  (n3d8g6c4d1) the code stages, where the composition at `TEl c` is
  related to the right side's through the Kan predicate at the
  abstraction, and (n3d8g6c4d2) the base and tube stages, the right
  side's premises with itself, and the assembly. Chosen the second:
  the code stage is the one that uses the parts (n3d8g6c4a) to
  (n3d8g6c4c) and would show a gap in them, and it fits one batch.
  Reversing costs re-splitting a part not yet landed; it stops being
  cheap once (n3d8g6c4d2) lands. Decided under the reversible-decision
  rule; the owner may overturn it.

- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g6c4), the Kan
  predicate with a decoding of a code on either side
  ([c4-norm.md](../plans/c4-norm.md)). Found when reached: off its
  cofibration and along a direction not trivial at a stage, a
  composition at `TEl c` reads there the composition at the
  abstraction of the decoding of the code that the line reads at the
  identity stage, under another environment and at the identity
  stage, while the line's derivations read, at each point, the
  decoding of the code the line reads there; so the predicate is
  assembled stage by stage (`cper_glue`, as `cper_split` is), and at
  the code branch the line's relation moves from `TEl c` to the
  abstraction, through the coherence premise of `teq_el_l`, which
  relates the decodings at the points to the shifted one. Options:
  one part; or (n3d8g6c4a) a derivation at a point of the line moved
  to the shifted decoding at the identity stage, (n3d8g6c4b) moved on
  to the abstraction under the composition's environment
  (`cteq_ty_dsubst`, `teq_abs` with `cabs_com_el`), with the
  relations at `TEl c` and at the abstraction identified, (n3d8g6c4c)
  the premises of the composition at the abstraction (its line, base
  and tube) and the right side's composition read at the identity
  stage, (n3d8g6c4d) the predicate with a decoding on the left,
  stage by stage, (n3d8g6c4e) on the right. Chosen the second: each
  step uses landed laws of its own kind, and (n3d8g6c4a) is the one
  whose failure would change the route (if the coherence premise
  cannot be read off a derivation, the line's points need their own
  codes). Reversing costs re-splitting parts not yet landed; it stops
  being cheap once (n3d8g6c4b) lands. Decided under the
  reversible-decision rule; the owner may overturn it.

- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g6c), the Kan
  predicate with a decoding of a code on either side
  ([c4-norm.md](../plans/c4-norm.md)). Found when reached: after the
  decision of 2026-11-01 on the route of (n3d8g6b), a composition at a
  code is the composition at the decoding's abstraction, so the
  predicate needs the model's derivations moved from a decoding to its
  abstraction, which is not a move of environments: the relations of
  some clauses read the left side's syntax (reflection at the family
  of a Σ type, the endpoints of a path type). Options: one part; or
  (n3d8g6c1) the move at a decoding along cofinal code computations,
  (n3d8g6c2) the move to an abstraction by induction on `teq_`, each
  clause rebuilt at the abstraction and its relation identified with
  the original's by `teq_irrel_l` (the right side is the same),
  (n3d8g6c3) the slots of `vcom_el`'s composition, (n3d8g6c4) the
  predicate. Chosen the second: (n3d8g6c1) is the case of
  (n3d8g6c2) at decodings and depends on nothing else new, and the
  irrelevance route avoids a relation between reflected neutrals at a
  type and at its abstraction. Reversing costs re-splitting parts not
  yet landed; it stops being cheap once (n3d8g6c2) lands. Decided
  under the reversible-decision rule; the owner may overturn it.

- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the route of C4's Norm part (n3d8g6b)
  ([c4-norm.md](../plans/c4-norm.md)), which the decision of
  2026-11-01 on the split of (n3d8g6) left between the law of
  evaluation under the substitution of term variables by paths and
  `vcom_el` restated without it. Found when reached: the law, proved
  by induction on the fuel for all the evaluator's functions at once
  as `EvalSimilar.v` is, meets codes whose decodings are already
  substituted, and composing their substitution with the paths'
  does not give one of the same form (a variable applied to dimensions
  becomes a path applied to the line's variable first), so the
  similarity would have to relate closures through the values of
  their substituted entries, at a fuel offset that grows with the
  nesting of compositions at codes; and moving the completeness
  model's relations along it would restate `NbePerSim.v` and the
  `NbeSim*.v` files for a new relation. Options: build that law and
  similarity; or restate `vcom_el` (the split's fallback). Chosen the
  second: at a code, `vcom_el` composes at the abstraction of the
  decoding (`Abstraction.v`'s `ty_abs`), each term part of the decoding,
  closed over the binders above it, evaluated under the code's
  environment and valued as a path along the line in a variable of
  the composition's environment, so the composition evaluates no term
  of the decoding under a changed environment. The decoding's terms
  then read as the slots' values at one fuel more or less, which is
  cofinality, which the model's relations already respect for
  environments (`NbePerCof.v`); (n3d8g6c) moves them from the
  decoding to its abstraction. The evaluator's laws at a code
  (`EvalRen.v`, `EvalSimilar.v`, `EvalStageExt.v`, `Fuel.v`,
  `LiftFuel.v`) and `NbeComEl.v`'s `rcof_com_el_code` are restated.
  Reversing costs restoring the substitution in `vcom_el` and those
  cases, and then building the law; it stops being cheap once
  (n3d8g6c) lands. Decided under the reversible-decision rule; the
  owner may overturn it.

- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g6), the Kan predicate
  at the universes and at `TEl` ([c4-norm.md](../plans/c4-norm.md)).
  Found when reached: at a code, composition at `TEl c` is the
  composition at the code's decoding with each term variable
  substituted by `papp (var k) (dvar 0)`, under an environment of the
  code's values read as paths (`vcom_el`, Evaluation.v). Relating it
  to the decoding under the code's own environment needs a law of
  evaluation under that substitution, which no C4 file states:
  `EvalRen.v` and `EvalSimilar.v` cover renamings and substitutions of
  dimensions, and similarity relates closures only up to those. And
  composition at `TU j` evaluates `com_u`, a code of a Glue type whose
  equivalence is `coe_is_equiv`, so relating two of them relates two
  values of that term. Options: one part per head, `TEl` then `TU`;
  or (n3d8g6a) composition at a decoding read stage by stage (base,
  tube, and the composition at a code's decoding), (n3d8g6b) the law
  of evaluation under the substitution of term variables by paths
  applied to a dimension, up to the fuel and a similarity of closures
  extended by that substitution, (n3d8g6c) the predicate with a
  decoding of a code on either side, reduced to its decoding's,
  (n3d8g6d) neutral codes along the line, (n3d8g6e) the universes.
  Chosen the second: (n3d8g6a) is needed by any route that keeps
  `vcom_el`, and (n3d8g6b) is the part whose outcome could change the
  plan (if the law does not hold up to an extended similarity,
  `vcom_el` is restated as a composition at a type closure, without
  the substitution), so it comes before the parts that restate C3.
  When (n3d8g6e) is reached, it is checked whether relating the values
  of `coe_is_equiv` needs the semantic rules of (n3d8g7) first, in
  which case (n3d8g6e) moves after them. Reversing costs reordering
  parts not yet landed; it stops being cheap once (n3d8g6c) lands.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g5f), the aligned
  composition and the predicate at Glue types
  ([c4-norm.md](../plans/c4-norm.md)). Options: one part for C3's
  five files (943 lines), or three parts in the order of their
  imports: (n3d8g5f1) the aligned composition's premises and tube
  (`NbeKanIcomAlign.v`, `NbeKanAlignTube.v`), (n3d8g5f2) the aligned
  composition and the extension of a Glue line's premises
  (`NbeKanAlign.v`, `NbeKanExt.v`) and (n3d8g5f3) the predicate at Glue
  types (`NbeKanGlue.v`). Chosen the three, since the parts of
  (n3d8g5) landed so far took two or three of C3's files each, and C4's
  equal Glue types are read from derivations, so `NbeKanIcomAlign.v`'s
  lines of `T` need restating. Reversing costs merging parts not yet
  landed; it stops being cheap once (n3d8g5f2) lands. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g5e), the incoherent
  composition ([c4-norm.md](../plans/c4-norm.md)). Options: one part
  for C3's four files, or (n3d8g5e1) a fiber's elements from their
  parts, `glue_to_fiber` and the premises of weak glue
  (`NbeKanIcomFib.v`, `NbeKanIcomW.v`) and (n3d8g5e2) the extension's
  premises and the incoherent composition (`NbeKanIcomX.v`,
  `NbeKanIcom.v`). Chosen the two, since C4's introduction at Σ asks
  the type equal to itself and the clause on second projections,
  which C3's `cper_sigma_intro` does not, so `NbeKanIcomFib.v` is
  restated rather than renamed. Reversing costs merging parts not yet
  landed; it stops being cheap once (n3d8g5e2) lands. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g5d), the premises of
  the incoherent composition ([c4-norm.md](../plans/c4-norm.md)).
  Options: one part for C3's five files, or (n3d8g5d1) the [unglue]s
  at two Glue lines, the premises at every later stage and the moves
  at a line's instance (`NbeKanGlueUng.v`, `NbeKanIcomPrem.v`,
  `NbeLineInstance.v`) and (n3d8g5d2) the composition in `B` and the
  tube (`NbeKanIcomB.v`, `NbeKanIcomTube.v`). Chosen the two, since
  C4's relation between two Glue types is read by inverting
  `teq_glue`, whose interchange clauses replace C3's `cteq_glue_off`,
  so `NbeKanGlueUng.v` is restated rather than renamed. Reversing
  costs merging parts not yet landed; it stops being cheap once
  (n3d8g5d2) lands. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g5b), weak glue and
  contractions ([c4-norm.md](../plans/c4-norm.md)). Options: one part
  for C3's three files, or (n3d8g5b1) weak glue (`NbeKanWglue.v`) and
  (n3d8g5b2) contractions (`NbeKanContr.v`, `NbeLineStage.v`). Chosen
  the two, since C4's relation at a Glue type is read from a
  derivation of the type (`cper_glue_off_iff`), not by computation as
  C3's is, so each of C3's lemmas at a Glue type is restated rather
  than renamed. Reversing costs merging parts not yet landed. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g5), the Kan
  predicate at Glue types ([c4-norm.md](../plans/c4-norm.md)). C3's
  (d3f3) took three parts over twenty-two files, about four thousand
  lines. Options: C3's three parts, or six parts of two to five files
  each in C3's order. Chosen the six, (n3d8g5a) a Glue type on its
  cofibration and fiber types, (n3d8g5b) weak glue and contractions,
  (n3d8g5c) the weak composition, (n3d8g5d) the premises of the
  incoherent composition, (n3d8g5e) the incoherent composition and
  (n3d8g5f) the aligned composition and the predicate, since C4's
  relations carry levels and clauses under renamings that lengthen
  C3's files, as (n3d8g3a) grew C3's Σ files by half. Reversing costs
  merging parts not yet landed. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the level of the families in C4's `ckan_line`, part
  (n3d8g3d) of C4's Norm ([c4-norm.md](../plans/c4-norm.md)). C4's
  `ckan_at` has a level `l`, and its cases at Σ and Π ask the
  family's instances equal at `l`; C3's `ckan_line_sigma` and
  `ckan_line_pi` take the family's validity `csem_wf_ty`, whose level
  C4 chooses inside it. Options: the cases take the family valid at
  `l` (`csem_ty_lvl`) and the context valid (`csem_ctx`); or they take
  `csem_wf_ty` and ask `ckan_line` at every level above the family's,
  by cumulativity. Chosen the first, which states each case at one
  level, as `ckan_at` is, and leaves the choice of level to the
  induction over lines in (n3d8g7), where a typing derivation gives
  each family a level. Reversing costs restating the two cases in
  `NbeKanLine.v` and `NbeKanLinePi.v`; it stays cheap until (n3d8g7)
  builds on them. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g3b), the Kan
  predicate at Π ([c4-norm.md](../plans/c4-norm.md)). Options: one
  part, or one part per C3 file. Chosen one per C3 file, (n3d8g3b1)
  the laws (`NbeKanPiLaws.v`), (n3d8g3b2) the body of `com_pi`
  (`NbeKanPiBody.v`) and (n3d8g3b3) the case at Π (`NbeKanPi.v`),
  since C3's three files hold about a thousand lines, which C4's
  relations lengthen, as (n3d8g3a) grew C3's Σ files by half. Reversing
  costs merging parts not yet landed. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g3), the Kan
  predicate at Σ, Π, paths and lines ([c4-norm.md](../plans/c4-norm.md)).
  Options: one part for all four, or one part per type former in C3's
  order. Chosen one per type former, (n3d8g3a) Σ, (n3d8g3b) Π,
  (n3d8g3c) paths, (n3d8g3d) lines, since C4's relations at Σ and Π
  carry clauses under renamings that C3's lack, so each case is a
  batch of its own. Reversing costs merging parts not yet landed.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the Kan predicate's level and right sides in C4's Norm
  part (n3d8g2) ([c4-norm.md](../plans/c4-norm.md)). C4's `cteq` has
  a level, and its right sides unfold not only Glue types on their
  cofibration, as C3's, but decodings of codes, whose composition is
  the composition at the decoding of transported tube and base
  (`vcom_el`). Options for the level: a parameter of `ckan_at`, at
  which the lines are equal, with `ckan` asking every level; or a
  level chosen at each point of the line. Chosen the parameter, as
  `csem_ty_eq` chooses its level before the stages. Options for the
  right sides: each case finds its right side by induction, as C3's
  `ckan_bool`, which at `TEl` needs the composition at a decoding
  before any case lands; or the cases at each type former take right
  sides at the same head, and the right sides that unfold, at `TEl`
  and at Glue types on their cofibration, are reduced to those once,
  with the predicate at `TEl` in (n3d8g6). Chosen the second, which
  lands the cases in C3's order and keeps the new content in one
  part. Reversing costs restating the cases landed by then with a
  right-side induction; it stays cheap until (n3d8g3) lands.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8g), composition and
  the Kan predicate ([c4-norm.md](../plans/c4-norm.md)). Options:
  C3's split of its (d3f), with C4's compositions at the universes
  and at `TEl` folded into the part at every line; or C3's split with
  those compositions as a part of their own. Chosen the second:
  (n3d8g1) composition at `bool` on computations, its premises and
  the rules at `true` and `false`; (n3d8g2) the Kan predicate and its
  cases at `bool` and fillers; (n3d8g3) Σ, Π, paths and lines;
  (n3d8g4) the circle; (n3d8g5) Glue types; (n3d8g6) the universes
  and `TEl`, new; (n3d8g7) every valid line and the semantic rules.
  Why: the first part reads computations only and does not wait on
  how the predicate reads C4's levels, which (n3d8g2) decides; the
  compositions at `TU` and `TEl` have no C3 counterpart, so they get
  their own part rather than widening one that restates C3. Reversing
  costs reordering parts not yet landed; it stays cheap until
  (n3d8g2) lands. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8f), the rules of Glue
  types ([c4-norm.md](../plans/c4-norm.md)). Options: one part per C3
  file of C3's (d3e3); or the relation at a Glue type and the
  interchange of `unglue`s first, then formation, then `glue` and
  `unglue`, then the code. Chosen the second: (n3d8f1) the relation
  at a Glue type read from any derivation, the function of related
  equivalences and the interchange of `unglue`s, in the two forms
  `teq_glue` asks; (n3d8f2) formation, its congruence and the face
  rule; (n3d8f3) `glue` and `unglue`, split when reached; (n3d8f4)
  the code of Glue types, its decoding and its lift (`E_cglue`,
  `TE_El_glue`, `E_lift_glue`), which no part of (n3d8e) gave. Why:
  formation builds a `teq_glue`, whose premises at the base are the
  interchange, and the rules of terms read the relation from any
  derivation, so these come first and alone. Reversing costs
  reordering parts not yet landed; it stays cheap until (n3d8f2)
  lands. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the route of C4's Norm part (n3d8e6b2), `E_clift`
  ([c4-norm.md](../plans/c4-norm.md)). Its readback half asks that a
  lifted code read back at the universe above as a function of the
  code's readback. Three obstacles were found: (1) the variables a Π
  code's readback reflects at a lifted domain record lifted types, so
  the two readbacks run in environments that differ there; (2)
  evaluating `clift c` costs one step more than `c`, at each lifted
  code reached, so no fixed difference of fuel relates the two runs;
  (3) a neutral code may be a code former (a variable of type `TU 0`
  may be read as `RNf (cbool 0)`), whose lift `clift (cbool 0)` reads
  back apart from the `cbool 1` of a lifted code of `bool`, and
  `rlift` read any other reading as the neutral `abort`. Options for
  (2): change evaluation so that a lift costs no step, which reopens
  every fuel induction over evaluation; or compare the run at the fuel
  `n` with the lifted run at any fuel from `2n`, since each extra step
  goes with a step of the unlifted run. For (3): restrict the neutral
  codes of the relation at a universe, which changes `urel` and its
  laws; or push a neutral code's lifts into its code formers at
  readback (`pushlift`), which changes one clause of readback and one
  lemma, and keep other readings under `rlift`. Chosen: the fuel `2n`
  and `pushlift`, which change the least landed work. Split:
  (n3d8e6b2a) the two changes; (n3d8e6b2b) an order on readings whose
  reflected neutrals' types may be lifted on the right; (n3d8e6b2c)
  monotonicity from `n` to `2n` in it; (n3d8e6b2d) the readback of a
  lifted code; (n3d8e6b2e) `E_clift`. Reversing costs the clause of
  readback, `rlift`'s last clause and their laws; it stops being cheap
  once (n3d8e6b2d) builds on them. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8e6b), the lift at a
  universe and the decoding of a lift
  ([c4-norm.md](../plans/c4-norm.md)). Both need the lift of a
  decoding (`ty_lift`) equal to it, which holds by induction on `teq_`
  with the same relation: the clauses at `TEl` move along the cofinal
  environment of a lifted code's readings, and Σ's reflection at the
  lifted family is related to reflection at the family. Options: one
  part for both rules, or the decoding first, which needs only that
  equality, and the lift at a universe second, which also needs the
  readback of lifted codes at the level above. Chosen: the second, the
  smaller first part. Split: (n3d8e6b1) the equality, stated for a lift
  on either side or both, and `TE_El_lift`; (n3d8e6b2) `E_clift`.
  Reversing costs reordering parts not yet landed; it stays cheap until
  (n3d8e6b2) lands. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8e6), the lifts
  ([c4-norm.md](../plans/c4-norm.md)). From fuel 2, the lift of a code
  that evaluates to the code of a type `A` reads the code of
  `ty_lift A`, so it is cofinal with any code that evaluates to that,
  and `cper` respects cofinality. Split: (n3d8e6a) the lifts of the
  codes of `bool`, the circle and the universes (`E_lift_bool`,
  `E_lift_s1`, `E_lift_U`), by that cofinality alone; (n3d8e6b) the
  lift at a universe (`E_clift`) and the decoding of a lift
  (`TE_El_lift`), from the relation and readback of lifted codes,
  split when reached; (n3d8e6c) the lifts of the codes of Π, Σ and
  paths (`E_lift_pi`, `E_lift_sigma`, `E_lift_path`), by the same
  cofinality with the codes of the lifted parts, whose rules need
  (n3d8e6b) and context conversion. Reversing costs reordering parts
  not yet landed; it stays cheap until (n3d8e6b) lands. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), revising the split of C4's Norm part (n3d8e5) of the same
  date ([c4-norm.md](../plans/c4-norm.md)) after (n3d8e5a) landed. The
  decodings of the codes of Π, Σ and paths (`TE_El_pi`, `TE_El_sigma`,
  `TE_El_path`) follow from the relation at a universe of the code
  alone, by one lemma over codes that evaluate to the code of a type
  under their environment, so they go together and first: (n3d8e5b)
  those decodings; (n3d8e5c) the rules of the codes of Π and Σ
  (`E_cpi`, `E_csigma`); (n3d8e5d) the codes of paths (`E_cpath`),
  split when reached. Reversing costs reordering parts not yet landed;
  it stays cheap until (n3d8e5c) lands. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8e5), the codes of Π, Σ
  and paths ([c4-norm.md](../plans/c4-norm.md)). Options: one part for
  the three; one per type former; or the readback at a universe first,
  then the rules. Chosen: (n3d8e5a) the readback at a universe of the
  codes of Π and Σ from their parts' readback, which `urel` asks and
  no file yet gives (readback at a universe reads a code's parts at
  the domain's reflected variable); (n3d8e5b) the rules of the codes
  of Π and Σ and their decodings (`E_cpi`, `E_csigma`, `TE_El_pi`,
  `TE_El_sigma`); (n3d8e5c) the codes of paths and their decodings,
  split when reached. Why: Π and Σ codes read back alike but for the
  head, and the readback is the part with no model in C4's files, so
  it comes first and alone. Reversing costs merging or reordering
  parts not yet landed; it stays cheap until (n3d8e5b) lands. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on C4's Norm part (n3d8e3) ([c4-norm.md](../plans/c4-norm.md)):
  the formation of the universes (`W_U`), which the split of (n3d8e)
  put with the codes of `bool`, the circle and the universes, moves to
  (n3d8e3) with `TEl`, since the example of `TEl` at a variable needs a
  context with a universe, and the rule is one line of `teq_univ`.
  Reversing costs moving one lemma; it stays cheap. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8e), the rules of the
  universes, codes, lifts and `TEl` ([c4-norm.md](../plans/c4-norm.md)),
  and on the plan's open question whether the fundamental lemma at
  `TEl t` needs `univ_rel` to ask that codes be natural in the stage.
  It does: `univ_rel` relates the codes two computations read at one
  stage, but `teq_el_l` and `teq_ne` ask that the codes one side reads
  persist to later stages, equal to the shifts of earlier ones, and a
  computation related to itself at a universe (an environment's entry
  at a variable of type `TU l`) may read a code at the identity stage
  and a neutral later. Options: (a) `urel` asks of each side that its
  codes persist and be natural under every renaming (`unat`), with its
  laws; (b) weaken the clauses at `TEl`, which the decision of
  2026-10-31 on them made ask naturality so that `teq_` holds under
  stages. Chosen: (a), split as (n3d8e1) the decoding lemma with `unat`
  as hypotheses on both sides (`NbeDecode.v`), which tests that `unat`
  suffices before `urel` changes; (n3d8e2) `urel` asks `unat`, with its
  laws (PER, extensionality, stages, renamings, similarity, cofinality,
  reflection and gluing at the universes); (n3d8e3) to (n3d8e6) the
  rules: `TEl` and its congruence, the universes and the codes of
  `bool`, the circle and the universes with their decodings, the codes
  of Π, Σ and paths with theirs, and the lifts, each split when reached;
  the rules of codes of Glue types go with (n3d8f). Under every
  renaming, since `urel` is closed under renamings (the decision of
  2026-10-31 on the law under renamings) and a derivation at renamed
  closures is not built from one at the closures. Reversing costs
  `unat` and its laws in (n3d8e2); it stops being cheap once the rules
  of (n3d8e3) on build on it. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8d4b), the rules of
  `s1ind` ([c4-norm.md](../plans/c4-norm.md)), which the decision on
  its order splits when reached, saying which rules wait on (n3d8g).
  C3's counterpart: the readings of `s1ind` (`S1indReadings.v`,
  `NbeNeS1ind.v`); the rule at one stage (`NbeSemS1indStage.v`,
  `NbeSemS1indNe.v`, `NbeSemS1indLoop.v`), which needs no Kan
  predicate; the computation rules at `base` and `loop`
  (`NbeSemS1ind.v`), whose premises are the typing of the `s1ind` and
  those of `T_s1ind`; and the congruence (`NbeSemS1indCong.v`) and
  `E_s1ind_com` (`NbeSemS1indComRule.v`), which rest on the stuck
  compositions of the circle (`NbeS1indVarRule.v` and the files
  beside it) and so on the Kan predicate. Options: one part before
  (n3d8g) and one after; or four, (n3d8d4b1) the readings,
  (n3d8d4b2) the rule at one stage, (n3d8d4b3) the computation rules,
  and (n3d8d4b4) the congruence and `E_s1ind_com` after (n3d8g).
  Chosen: four, since the first three are each a batch's worth of
  C3's files and the last waits on (n3d8g); the reading at a stuck
  composition goes with (n3d8d4b4), its only user. Reversing costs
  merging parts; it stays cheap. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the order of C4's Norm parts (n3d8d4b), the rules of
  `s1ind`, and (n3d8d5), the rules of `if` and splits, and on the
  split of (n3d8d5) ([c4-norm.md](../plans/c4-norm.md)). C3's rules of
  `s1ind` restate its rules of `if` (`NbeSemS1indStage.v` after
  `NbeSemIfStage.v`), and its congruence of `s1ind` takes motives Kan
  at every substitution of dimensions (`NbeSemS1indCong.v`), resting
  on the stuck compositions of the circle (`NbeS1indVarRule.v` and
  some twenty files beside it). Options: (n3d8d4b) first, as planned;
  or (n3d8d5) first. Chosen: (n3d8d5) first, since it needs no Kan
  predicate and gives the files that (n3d8d4b) restates; (n3d8d4b)
  follows it, split when reached, and its split then says which of its
  rules wait on (n3d8g). (n3d8d5) is split in two, as C3's files are:
  (n3d8d5a) the rules of `if`, after C3's `NbeNeIf.v`,
  `NbeSemIfStage.v` and `NbeSemIf.v`; (n3d8d5b) the rules of splits,
  after C3's `NbeSplit.v` and `NbeSemSplit.v`. Reversing costs the
  order of batches; it stays cheap. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8d4), the rules of the
  circle and its eliminator ([c4-norm.md](../plans/c4-norm.md)), which
  the plan splits when reached. C3's counterpart is `NbeSemS1.v`, with
  no dependence on `s1ind`, and eight `NbeSemS1ind` files, which rest
  on C3's readings of `s1ind` (`NbeNeS1ind.v` and its neighbours),
  none yet in C4. Options: one part; or two, (n3d8d4a) formation,
  `base` and `loop` (`NbeSemS1.v`), and (n3d8d4b) the rules of
  `s1ind`, split again when reached. Chosen: two, since the first is
  one file and the second needs files that C4 lacks. Reversing costs
  merging parts; it stays cheap. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8d3), the rules of path
  types and their terms ([c4-norm.md](../plans/c4-norm.md)). C3's
  counterpart is `NbeSemPath.v`, `NbePlam.v` and `NbeSemPathLam.v`.
  Options: one part; or two, (n3d8d3a) the rules that need no path
  abstraction (`NbeSemPath.v`, its first sections in their own file), and (n3d8d3b) path abstraction, its
  congruence, β and η (`NbePlam.v`, `NbeSemPathLam.v`). Chosen: two,
  since C4 lacks C3's laws of `cper` at equal environments and stages
  and at a type substituted in its dimensions, and reads the relation
  at a path type from `teq_path`, so the first part grows beyond C3's
  file. Reversing costs merging parts; it stays cheap. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8d2), the rules of Π
  and Σ terms ([c4-norm.md](../plans/c4-norm.md)). C3's counterpart
  is `NbeSemPi.v` and `NbeSemSigma.v`, which import `NbeBeta.v` and
  `NbeSemMotive.v`, none of them yet in C4. Options: one part; or
  three, (n3d8d2a) evaluated applications and β (`NbeBeta.v`) with
  the family at a term (`NbeSemMotive.v`'s motive lemmas), (n3d8d2b)
  Π terms, (n3d8d2c) Σ terms. Chosen: three, since the rules at Π and
  Σ need the relation at a Π or Σ type read from any derivation of it,
  which C4 states through `teq_pi` and `teq_sigma` rather than as
  C3's clauses of `cper`, and each part is then one file or two. The
  rest of C3's `NbeSemMotive.v` (constants of `bool`, a shifted
  stage) waits for (n3d8d5), which uses it. Reversing costs merging
  parts; it stays cheap. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8d), the rules of
  formation, `bool`, the circle, Π, Σ, paths, `if` and splits
  ([c4-norm.md](../plans/c4-norm.md)). C3's counterpart spans about
  twenty files (`NbeSemForm.v` to `NbeSemSplit.v`). Options: one part
  per C3 file; or five parts by type former, in C3's order of
  dependence. Chosen: five, (n3d8d1) formation, `bool`, context
  conversion and hypotheses; (n3d8d2) Π and Σ terms; (n3d8d3) paths;
  (n3d8d4) the circle, split when reached; (n3d8d5) `if` and splits,
  since each type former's rules share its relation's premises. The
  rules choose the relations at a Π or Σ type's parts as the relations
  at their left closures (`cteq_cper` in `NbePerLeft.v`), so no choice
  of relations is needed. Reversing costs reordering later parts; it
  stays cheap. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on where C4's semantic judgments choose their level, in
  C4's Norm part (n3d8c) ([c4-norm.md](../plans/c4-norm.md)). The plan
  asks a level chosen before the related substitutions, as McTT's
  `rel_exp_under_ctx`; C4's judgments also quantify over the stages
  that satisfy their hypotheses. Options: a level at each stage, after
  it, as validity for related substitutions (`csctx`, NbeSubst.v)
  chooses its levels; or one level before the stages. Chosen: one
  level before the stages (`csem_ty_eq` in `NbeSemJudg.v`), since
  `teq_pi` asks one level for the domain at every shifted stage, which
  levels chosen stage by stage need not bound; a first draft at each
  stage was dropped for this reason before it landed. So a valid
  context (`csem_ctx`) is a fixpoint choosing each type's level before
  the stages, as McTT's `per_ctx_env`, and gives `csctx` at each stage
  that satisfies its hypotheses (`csem_ctx_csctx`). Terms are related
  by `cper`, at no level, and cumulativity is the choice of a larger
  level (`cteq_cumu`), with no rule of its own. Reversing costs
  restating the judgments' proofs; it stops being cheap once (n3d8d)'s
  rules build on the judgments. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8b), related
  substitutions ([c4-norm.md](../plans/c4-norm.md)). C3's `NbeSubst.v`
  has two halves: the relation, validity and their laws, which need
  only `NbeCtx.v` and the Kripke laws of derivations; and weakening,
  `up` and renamings as substitutions, which need `cper` at a renamed
  type and at a variable, through similarity and cofinality of
  closures. Options: one batch, or the two halves in turn. Chosen: the
  two halves, (n3d8b1) and (n3d8b2), since the first lands green on its
  own and the second is where C4's relations differ from C3's. C4's
  Kripke law takes the context valid at the shifted stage, since a
  derivation at a renamed closure comes from validity, not from one at
  the closure (decision of 2026-10-31 on the law under renamings).
  Reversing costs merging two files; it stays cheap. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d8), the semantic
  judgments and the fundamental lemma ([c4-norm.md](../plans/c4-norm.md)),
  and on where their levels are chosen. Options for the levels: as
  C3's universe-free judgments, a derivation of `teq` at some level
  for each pair of related environments; or, as McTT's `per_ctx_env`
  and `rel_exp_under_ctx` (at `2643df3`), one level for a context's
  type or a judgment, chosen before the environments it relates.
  Chosen: the second, since `teq_pi`'s and `teq_sigma`'s premises
  relate the family at one level at every argument, and levels chosen
  per pair of arguments have no bound to lift them to. The relation at
  a closure (`cper`) still takes some level, since every derivation
  from a closure has its relation (`teq_irrel_lvl`). Split:
  (n3d8a) the relations by name and valid contexts (`NbeCtx.v`);
  (n3d8b) related substitutions; (n3d8c) the judgments and their
  structural and variable rules; (n3d8d) formation, `bool`, the
  circle, Π, Σ, paths, `if` and splits; (n3d8e) the universes, codes,
  lifts and `TEl`; (n3d8f) Glue types; (n3d8g) composition and the
  Kan predicate, split when reached; (n3d8h) the fundamental lemma,
  each after C3's files where C4's relations allow. Reversing the
  levels costs restating `NbeCtx.v`'s `cctx` and the judgments; it
  stops being cheap once (n3d8d) states Π's rules on them. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3d3), the statements
  at every derivation ([c4-norm.md](../plans/c4-norm.md)). The
  statements are mutual (reflection at Π reads back at its domain,
  readback at Π reflects there), so they cannot be split by statement.
  Options: one batch, the induction on `teq_` with every case inline;
  or the statements as one motive (`cstat`), each case of the
  induction a lemma from the motive at the premises to the motive at
  the conclusion, and the induction last, dispatching to them. Chosen:
  the second, since each case lemma lands green on its own and the
  cases at Π, Σ, path types and Glue types each meet readback at a
  second derivation, inverted at its right closure's head
  (`teq_rhead_rb`). Split: (n3d7b3d3a) the motive, `teq_rhead_rb`,
  and the cases at `bool`, the circle, the universes and a left
  closure that unfolds; (n3d7b3d3b) Π and Σ; (n3d7b3d3c) path types,
  Glue types and neutral codes; (n3d7b3d3d) the induction. A case
  whose right closure unfolds (`teq_glue_r`, `teq_el_r`) needs no
  lemma: its left closure and relation are its premise's. Reversing
  costs moving the case lemmas' proofs into the induction; it stops
  being cheap once (n3d7b3d3d) lands. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3c4c2b2), `cagree` at
  one stage with the gluing cases, and `cglue_sigma` over the relation
  with the `csnd_at` conjunct ([c4-norm.md](../plans/c4-norm.md)).
  Options: one batch; or two, `cagree` first. Chosen: two,
  (c2b2a) `cagree` at one stage (`rcof`, as C3's), with the gluing
  cases at bool, the circle, the universes, Π (C3's `rcof_app`) and Σ
  (the second projection of the glued computation agreeing with the
  witness's at the glued first projection, related to the witness's
  own by the conjunct, `teq_sigma_snd_at_self`), landed with this
  entry, and (c2b2b) `cglue_sigma` restated over the relation with the
  conjunct, proving the glued computation's conjunct, which needs
  gluing at the family under every renaming and stage, since (c2b2a)
  leaves every gluing case green at the new `cagree` and unblocks
  (n3d7b3d2c), while (c2b2b) adds a hypothesis to `cglue_sigma`.
  Reversing costs the order of two batches. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3c4c2b), reflection
  and gluing at Σ over the relation with the `csnd_at` conjunct, and
  `cagree` back to one-stage agreement
  ([c4-norm.md](../plans/c4-norm.md)). Options: one batch; or two,
  reflection first. Chosen: two, (c2b1) `crefl_sigma` over the new
  relation, which proves the conjunct (`snd_at_cneu`, `snd_at_rel` in
  `NbeSigmaClause.v`), landed with this entry, and (c2b2) `cagree` at
  one stage with the gluing cases restated, `cglue_sigma` among them,
  since (c2b1) tests the half of the decision of 2026-11-01 on what
  `cagree` asks that reflection carries, on no change to `cagree`,
  while (c2b2) touches every gluing case. Reversing costs the order of
  two batches. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the question under the "Open" of
  [c4-norm.md](../plans/c4-norm.md), what `cagree` asks; it revises
  the decision of 2026-11-01 on gluing at Σ, option (b). Analysis, on
  paper, of the options: uniform cofinality (b) fails at `cend`, since
  a neutral path's closure at later stages is related to the shifted
  one by a derivation, not cofinally, so the endpoint glued at a stage
  is not cofinal with it from that stage on; C3's agreement at one
  stage serves `cend` (C3's `end_at`) and every former but Σ, where a
  related computation that reads a neutral pair has a second
  projection read at its own first projection, which C4's clause
  relates to nothing; agreement through two related computations, or
  through reflections related to the type's own, fails at Σ's second
  projections, since the witnesses' first projections need not be
  related to the glued one's. Options for Σ: (d) the relation at Σ
  asks, of each side, under every renaming and stage, its second
  projection at any first projection related to its own (`csnd_at`)
  to be related to its own second projection; (e) restrict `cagree`'s
  disjunct by the reading's former; (f) change `snd`'s evaluation.
  Chosen: (d), with `cagree` back to C3's agreement at one stage,
  since under (d) gluing at Σ needs no case on neutral pairs (the
  second projection of `c` at a stage reads as `csnd_at x a` at the
  identity stage, which (d) relates to `x`'s), and the conjunct is
  carried by the laws as the clause is; (e) needs a lemma that related
  reflections share a former, and (f) restates C4's evaluation. Split:
  (c2a) the conjunct, with its laws (irrelevance, extensionality,
  symmetry and transitivity, cofinality, similarity, stages,
  renamings), landed with this entry; (c2b) `crefl_sigma` and
  `cglue_sigma` restated over it, and `cagree` at one stage, the
  gluing cases restated; (c2c) the endpoints, `crefl_at` and gluing at
  path types. Not tried in Rocq: that `crefl_sigma` gives the conjunct
  (by reflection at the family, as for the second projections) and
  that the fundamental lemma does. Reversing costs the conjunct's
  cases in eight law files, about a batch; it stops being cheap once
  (c2b) builds gluing on it. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3d2b), reflection at
  Glue types off their cofibration and at neutral codes
  ([c4-norm.md](../plans/c4-norm.md)). Options: one batch; or two,
  neutral codes first. Chosen: two, (b1) reflection at neutral codes
  (`NbeReflectNe.v`), landed with this entry, and (b2) reflection at
  Glue types off their cofibration, since (b2) restates C3's
  `NbeNeUnglue.v` and `NbeGlueGlueRefl.v` over C4's relations, while
  (b1) needs only the inversion of a derivation from a neutral code
  and the derivations of `NbeReflectUnfold.v`. Reversing costs the
  order of two batches. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3d2), reflection and
  gluing at Glue types, decodings and neutral codes
  ([c4-norm.md](../plans/c4-norm.md)). Options: one part after the
  question under the plan's "Open" on what `cagree` asks; or land
  first what every answer keeps. Chosen: three parts, (d2a) reflection
  and gluing at a left closure that unfolds (`teq_glue_l`,
  `teq_el_l`), moved along derivations between closures at every
  later stage (`NbeReflectUnfold.v`), (d2b) reflection at Glue types
  off their cofibration and at neutral codes, (d2c) gluing there.
  Moving gluing along a derivation reads `cagree` only through the
  closures of its neutral disjunct (`cagree_conv`), which any answer
  to the question restates in a few lines. Part (d2a) lands with this
  entry; the cases at `teq_glue_r` and `teq_el_r` need no move, since
  the statements are at the left closure. Reversing costs one file.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3d), the cases at
  Glue types, decodings and neutral codes and the statements at every
  derivation ([c4-norm.md](../plans/c4-norm.md)). Options: one batch
  after the question under the plan's "Open" on what `cagree` asks is
  settled; or land first what reads neither `cagree` nor gluing.
  Chosen: three parts, (d1) readback, definedness and type readback at
  Glue types, decodings and neutral codes (`NbeRbGlue.v`,
  `NbeRbEl.v`), (d2) reflection and gluing there, (d3) the statements
  at every derivation, since readback reads only the relations'
  conjuncts and the derivations' premises, and every answer to the
  question keeps it. Part (d1) lands with this entry, and with it the
  three laws of faces at later stages that C2, C2-Plain and C3 each
  proved (`sat_dvar_csubst`, `decide_stage_sat`, `faces_agree`) move
  to `CartesianInterval/Faces.v`, so that C4 does not copy them a
  fourth time. Reversing costs two files. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3c4c), the endpoints
  and reflection and gluing at path types
  ([c4-norm.md](../plans/c4-norm.md)). Options: wait with the whole
  part until the question under the plan's "Open" on what `cagree`
  asks is settled; or land first what holds under every answer.
  Chosen: two parts, (c1) reflection at path types from the
  endpoints, taken as premises (`crefl_path_line`,
  `crefl_path_ends`, in `NbeReflectPath.v`), and (c2) the endpoints,
  `crefl_at` at path types and gluing at path types, after the
  question. The lines read the endpoints only where a stage sends the
  dimension to an end, and otherwise the neutral or the related
  computation at that stage, so (c1) reads neither `cagree` nor
  gluing, and every answer to the question keeps it. Reversing costs
  one file. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3c4), path
  applications of neutral readings and the cases at path types
  ([c4-norm.md](../plans/c4-norm.md)). Options: two parts, as
  C3's `NbeNePath.v` and `NbeGluePath.v`; or three, as Π's were.
  Chosen: three, (a) readback, definedness and type readback at path
  types, (b) path applications of neutral readings, (c) the endpoints
  and reflection and gluing at path types, since (c) glues an
  endpoint and so waits on the question, recorded in the plan's
  "Open", of what `cagree` asks, while (a) reads the line at a fresh
  dimension and needs neither reflection nor gluing. Part (a) lands
  with this entry (`NbeRbPath.v`). Reversing costs the order of the
  parts. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on gluing at Σ in C4's Norm part (n3d7b3c3c2b)
  ([c4-norm.md](../plans/c4-norm.md)): the question the plan's "Open"
  left from the decision on the split of (n3d7b3c3c2), how gluing
  relates the second projections when the related computation reads a
  neutral pair, whose family C4's clause at Σ holds no derivation to.
  Options: (a) let `cagree`'s neutral disjunct drop the derivation to
  the type; (b) ask `cagree`'s cofinal disjunct from its stage on;
  (c) ask gluing's premise at Σ for the family's derivation. Chosen:
  (b), as uniform cofinality of `c` shifted by the stage with `x`
  (`ccof`), since `csnd` reads the first projection at every later
  stage at one fuel, so a stage-by-stage version would not give it,
  while `ccof_snd` makes the second projections cofinal outright and
  gluing at Σ needs no case on neutral pairs. (a) would make two
  neutral readings at cofinal closures cofinal readings, the first
  disjunct again, and (c) asks of every related computation a
  derivation nothing in (n3d7b3d)'s induction supplies. Tried in this
  batch: the cases at bool, the circle and the universes read the old
  disjunct back by `cagree_rcof`, and the case at Π builds the new one
  by `ccof_app`. The cost falls on the users of gluing, which must
  give uniform cofinality where C3 gives it at one stage. The batch
  found one such user that (b) may not serve: C3's `cend`, reflection
  at path types, glues a path's endpoint at a stage where the path
  reads a neutral, and that endpoint is the type's endpoint at the
  neutral's closure, which `crefl_at`'s premise fixes at that stage
  only; so (b) may need `cneu` to be uniform from its stage on as
  well. Part (n3d7b3c4) tests this first (plan, "Open"). Reversing
  costs the five gluing cases' cofinal branches, about a batch; it
  stops being cheap once (n3d7b3c4) builds on it.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3c3c2), gluing at Σ
  ([c4-norm.md](../plans/c4-norm.md)). Planning it found that C3's
  case where the related computation reads a neutral pair needs a
  derivation to the neutral's family, which C4's clause at Σ cannot
  hold (the plan's "Open" has the analysis and three options).
  Options: one batch, choosing among those options now, untried; or
  two, landing first what holds under every option: the neutral-pair
  clause for a computation cofinal with a related one
  (`clause_rcof`), the first projections of a glued computation
  (`cglue_sigma_fst`) and the second projections of readings other
  than neutral pairs (`rcof_snd_nsig`), in `NbeSigmaGlue.v`, and
  leaving `cglue_sigma` to a part (n3d7b3c3c2b) after the question is
  settled. Chosen: two, since the options change `NbeReflect.v`'s
  statements, on which four landed files build, and a choice deserves
  a batch that tries it. Reversing costs little: each option uses the
  three lemmas, though (a) or (b) would restate the last step of
  `cglue_sigma_fst`, which reads `cagree`. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3c3c), reflection and
  gluing at Σ ([c4-norm.md](../plans/c4-norm.md)). Options: one
  batch, as Π's were in `NbeReflectPi.v`; or two, reflection first.
  Chosen: two, since reflection alone reads `teq_sigma`'s
  neutral-pair clause two ways, from a derivation to a neutral's
  closure and from a related computation's clause, which took three
  files of moderate size, and gluing adds C3's case analysis on the
  readings at a fuel where the first projection is defined. The
  clause asks reflection at the family under every renaming and stage,
  and moves a neutral's environment to a cofinal one by `teq_cof`, so
  `crefl_sigma` takes those premises and the relation at the
  universes is asked to respect cofinality (`U_cof`), as `teq_cof`
  asks. Reversing costs the order of one batch. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3c3), projections of
  neutral readings and the cases at Σ
  ([c4-norm.md](../plans/c4-norm.md)). Options: one batch; or three,
  as Π's were split between `NbeNeApp.v`, `NbeRbPi.v` and
  `NbeReflectPi.v`. Chosen: three, since the projections of neutral
  readings serve both readback and reflection, and reflection and
  gluing at Σ read `teq_sigma`'s neutral-pair clause from a neutral's
  closure, which readback does not. Split: (n3d7b3c3a) projections of
  neutral readings and the readings that are neutral pairs
  (`NbeNePair.v`), landed with this entry; (n3d7b3c3b) readback,
  definedness and type readback at Σ; (n3d7b3c3c) reflection and
  gluing at Σ. The second projection's closure takes its first
  projection related to the expected one by every derivation from the
  domain's closure (`cneu_snd`), as an argument is in `cneu_pi_app`.
  Reversing costs the order of two batches. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-11-01: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on readback at a neutral's domain in C4's Norm part
  (n3d7b3c2b), reflection and gluing at Π
  ([c4-norm.md](../plans/c4-norm.md)). A computation reading a
  neutral function reads it at a closure equal to the Π type by
  another derivation than the one at hand, so reflecting its
  application reads an argument back at that closure's domain, which
  readback at the premise's two closures does not reach. Options:
  readback at every derivation from the domain's closures, as
  `teq_irrel` is stated; or readback at one closure, with a lemma that
  readback agrees at closures equal by any derivation. Chosen: the
  first, since (n3d7b3d)'s induction on `teq_` can carry it by
  inverting the second derivation, as `teq_irrel` does, and C3's
  readback at a type already quantifies over its equal closures; the
  cases at Π take it as a hypothesis (`crefl_pi`, `cglue_pi` in
  `NbeReflectPi.v`), and (n3d7b3d) states readback so. Also, the move
  of a neutral reading to its closure's head now keeps a regular
  environment (`teq_rhead_reflect`, `cneu_head` in `NbeReflect.v`).
  Reversing costs the two cases' hypotheses; it stops being cheap once
  (n3d7b3d) states its induction. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3c2), the cases at Π
  ([c4-norm.md](../plans/c4-norm.md)). Options: one batch; or two,
  readback first, as the circle's cases were split between
  `NbeRbS1.v` and `NbeReflectS1.v`. Chosen: two, since reflection and
  gluing at Π meet a neutral's closure, whose domain is equal to the
  left one by another derivation than the premise's, and move an
  argument to a later stage (`teq_shift`), which readback does not.
  The cases take the premises of `teq_pi` and the statements at them
  (reflection at the domain, readback or definedness at the family),
  so that the induction of (n3d7b3d) supplies them. Split:
  (n3d7b3c2a) the fresh variable's relation (`cvar_rel`), and
  readback, definedness and type readback at Π (`NbeRbPi.v`), landed
  with this entry; (n3d7b3c2b) reflection and gluing at Π. Reversing
  costs the order of one batch. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3c), the cases at Π,
  Σ and path types ([c4-norm.md](../plans/c4-norm.md)). Options: one
  batch for the three; one for each type, each with its neutral
  eliminations; or the readings of applications first, then one for
  each type. Chosen: the last, since C4 has no file on eliminations
  of neutral readings, which C3 keeps apart from its cases
  (`NbeNeApp.v`, `NbeNePair.v`, `NbeNePath.v`), and the Π case, the
  first to need them, is already as long as one batch in C3. Split:
  (n3d7b3c1) applications of neutral readings and a derivation at Π
  read at the identity stage (`NbeNeApp.v`), landed with this entry;
  (n3d7b3c2) the cases at Π; (n3d7b3c3) projections and the cases at
  Σ; (n3d7b3c4) path applications and the cases at path types.
  Reversing costs the order of three batches. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b3b), the cases at
  `bool`, the circle and the universes
  ([c4-norm.md](../plans/c4-norm.md)). Options: one batch for the
  three; or one for each, `bool` first. Chosen: one for each, since
  the circle restates C3's `NbeGlueS1.v` over C4's `s1_rel`, and the
  universes have no case in C3 to follow, so each may need its own
  helpers. The cases are stated at a relation equivalent to the
  type's (`releq R bool_rel`), as the constructor of `teq_` at the
  type gives it, and readback at the two closures of the constructor;
  the right unfoldings of `teq_` are left to (n3d7b3d), which lifts
  readback by `crb_glue_on` and `crb_el`, so no move of readback to a
  closure's head is stated. Split: (n3d7b3b1) `bool`, with readback at
  an unfolded closure (`NbeReflectBool.v`), landed with this entry;
  (n3d7b3b2) the circle; (n3d7b3b3) the universes. Reversing costs
  the order of two batches. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the statements of C4's Norm part (n3d7b3), reflection
  and readback at a derivation of `teq_`
  ([c4-norm.md](../plans/c4-norm.md)). Options: state them at a
  derivation, as McTT's realizability is stated of `per_univ_elem`;
  or at a closure and a relation, proved at every derivation's left
  closure, the right following by symmetry (`teq_sym`). Chosen: the
  second, since a closure and its relation are what the hypotheses of
  reflection and gluing name at later stages (a derivation at the
  shifted closure with its relation, standing for C3's `cper` there),
  and what C3's statements at one type become. Neutral readings are at
  any closure equal to the expected one, as C3's, moved to one at its
  head by `teq_rhead`'s unfolding, with reflection agreeing up to the
  fuel (`teq_rhead_reflect`). Split: (n3d7b3a) these definitions and
  the move, landed with this entry; (n3d7b3b) the cases at `bool`,
  the circle and the universes; (n3d7b3c) at Π, Σ and path types;
  (n3d7b3d) at Glue types, decodings and neutral codes, and the
  statements at every derivation. Reversing costs `NbeReflect.v`'s
  statements; it stops being cheap once (n3d7b3b) proves cases of
  them. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the relation at the universes, C4's Norm part (n3d7b2)
  ([c4-norm.md](../plans/c4-norm.md)). `univ_rel` relates a Glue code
  whose cofibration holds with its part's code, which read back apart.
  Options: (i) the relation also asks related codes to read back alike
  at the universe's level, at every stage and renaming, as McTT's
  realizability asks of types, but inside the relation; (ii) a relation
  of codes apart from `teq_`, comparing a Glue code's base and part
  wherever its cofibration holds, an inductive as large as `teq_`;
  (iii) a rule equating such a code with its part, which changes C4's
  syntax and present cells and is the owner's. Chosen: (i), the
  smallest: readback at a universe then holds by the relation, and its
  laws follow from readback's monotonicity, uniqueness and similarity;
  the cost moves to the fundamental lemma at codes, which must show
  that equal codes read back alike. Reversing costs `urel` and its
  laws in six files; it stops being cheap once the fundamental lemma
  at codes builds on it. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7b), the statements of
  reflection and readback ([c4-norm.md](../plans/c4-norm.md)).
  Choosing the statements found that readback at a universe, which
  they include, fails for the landed definitions: (1) the lift of a
  code kept its decoding, so `norm` read `clift (cpi x (cbool 0))` in
  `[TU 0]` as `cpi x (cbool 1)`, ill-typed and apart from the
  `cpi (clift x) (cbool 1)` of the other side of `E_lift_pi`; (2)
  `univ_rel` relates a Glue code whose cofibration holds with its
  part's code, and two with different bases, which `readback_code`
  reads apart. Options for (1): the lift of a code lifts the codes of
  its decoding's parts (`ty_lift`), which matches `E_lift_pi` to
  `E_lift_glue` exactly; or neutral codes read with their level, so
  that readback lifts them to the universe's, a new reading and every
  law over readings. Chosen: the first, a change to `rlift` and four
  reading laws. Split: (n3d7b1) that change, landed with this entry;
  (n3d7b2) a relation at the universes under which related codes read
  back alike, its option chosen in that part; (n3d7b3) the statements
  at a derivation of `teq_` and their proof. Reversing (1) costs the
  change to `Domain.v` and its four laws; it stops being cheap once
  the fundamental lemma at `TE_El_lift` builds on `ty_lift`. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d7), reflection and
  readback ([c4-norm.md](../plans/c4-norm.md)). Options: plan the
  whole part, after C3's `NbeGlue.v` and its fourteen neighbours
  (about 2800 lines), before landing any of it; or land first (n3d7a),
  the agreement of readings, the shape of neutral and code readings
  and the readback of a computation, which C3's statements use and
  which do not depend on how C4 states them, and split (n3d7b), the
  statements at a derivation of `teq_` and their proof, when its
  statements are chosen. Chosen: the second, since C4's statements are
  by induction on `teq_`, not on the type as C3's, and their form,
  which first tests the clause at Σ, is the open question of the part.
  Reversing costs only the order of the parts. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of C4's Norm part (n3d6b), similarity
  ([c4-norm.md](../plans/c4-norm.md)). Options: restate C3's
  `NbeSim.v` with its neighbours (about 860 lines) as one part; or
  split it as (n3d6a) was split, into (n3d6b1) similarity of
  computations and closures, with codes and neutral readings, and the
  relations at `bool` and the circle under it, and (n3d6b2) `teq_`
  and its relations under similarity, by induction on `teq_` as
  `teq_cof`. Chosen: the split, since each half then fits one batch
  and the second follows the shape of (n3d6a2). Also considered:
  taking reflection (n3d7) first, as it first tests the clause at Σ;
  not chosen, since the plan's order was decided with that in view
  (decision of 2026-10-31 on the split of (n3d6)). Reversing costs
  only the order of the parts. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split and technique of C4's Norm part (n3d6),
  similarity and the cofinal order ([c4-norm.md](../plans/c4-norm.md)).
  Options: restate C3's `NbeCofinal.v` and `NbeSim.v` with their
  neighbours (about 1270 lines) as one part; or split it into (n3d6a1)
  the laws of computations, readings and the relations at `bool` and
  the circle under cofinal equivalence, (n3d6a2) `teq_` and its
  relations under it, by induction on `teq_` as `teq_ext`
  (`NbePerExt.v`), and (n3d6b) similarity. Chosen: the split, as
  (n3d5b) was split: the cofinal order is what reflection (n3d7) needs
  first, and C4's extensionality already stands without similarity
  (decision of 2026-10-31 on the technique of (n3d5b)), so similarity
  is kept for the later parts that use it. Reversing costs only the
  order of the parts. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the form of C4's law under renamings, part (n3d5c3) of
  [c4-norm.md](../plans/c4-norm.md), found while planning it. The law
  under stages (`NbePerShift.v`) builds a derivation at the shifted
  closures; under renamings that form fails at Glue types, whose
  clauses in `teq_glue` on the equivalence and on ungluing quantify
  over stages and over arbitrary computations but not over renamings,
  so they do not follow at renamed closures. Options: (i) make those
  clauses Kripke in renamings too and build the derivation, as under
  stages; (ii) take the derivation at the renamed closures as given
  and show that the first's relation carries renamed pairs into its
  relation, by induction on the first and inversion of the second, as
  irrelevance does and as C3's `cper_ren` is used; at a universe this
  needs the relation of `TU j` closed under renaming, so `univ_rel`
  asks its decodings related under every renaming of their
  environments, as it already asks them at every stage. Chosen: (ii).
  Why: (i) restates `teq_glue` and its case in every law file
  (`NbePerIrrel.v` to `NbePerShift.v`, about ten files), and C3's uses
  of `cper_ren` (`NbeReach.v`, `NbeContrEq.v`, `NbeSubst.v`) all hold
  the type at the renamed environment already; (ii) changes
  `univ_rel` and its three laws by a quantifier. Its cost: the
  fundamental lemma at a universe must relate decodings under every
  renaming, and the users of the law take the renamed derivation from
  the semantic judgments (recorded as open in the plan). Reversing it
  costs `NbePerRen.v` and the quantifier in `NbePer.v`,
  `NbePerLaws.v`, `NbeShiftLaws.v` and `NbeRenLaws.v`; it stops being
  cheap once the fundamental lemma (n3d8) builds on it. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on C4's clause `teq_ne` at two neutral codes (`NbePer.v`),
  found while proving part (n3d5c2b) of
  [c4-norm.md](../plans/c4-norm.md), `teq_` under stages. A term that
  reads a neutral code at the identity stage may read a code at a
  later stage `τ`, so the derivation of the closures shifted by `τ`
  goes through `teq_el_l` or `teq_el_r` at `τ`, whose premises (the
  decision of 2026-10-31 on the clauses at `TEl`) ask for codes at
  every stage after `τ`, natural from `τ`; `teq_ne` gave neither.
  Options: (i) ask in `teq_ne`, of each term, that from every stage at
  which it reads a code it reads one at every later stage, related to
  the shift of the first; (ii) ask that a neutral code stay neutral
  under every stage, against the clause's own premise that a later
  stage may make the neutral codes codes; (iii) let the clauses at `TEl` ask their codes
  only from the identity stage, which is the law's counterexample of
  that earlier decision. Chosen: (i): it asks nothing of the other
  side, so the laws of `teq_` carry its four premises as they carry
  the clauses at `TEl`. Its cost: the fundamental lemma at neutral
  codes must give their naturality from every stage, as at `TEl`
  (recorded as open in the plan). Reversing it costs the clause's case
  in `NbePer.v`, `NbePerIrrel.v`, `NbePerSym.v`,
  `NbePerTransitivity.v` and `NbePerExt.v`, a few lines each, and the
  neutral case of `teq_shift` (`NbePerShift.v`). Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the clauses of C4's `teq_` at `TEl` (`NbePer.v`), found
  while planning part (n3d5c2) of [c4-norm.md](../plans/c4-norm.md),
  `teq_` under stages. As they stood, `teq_el_l` and `teq_el_r` asked
  only for the codes read at the identity stage, and a computation
  reads each stage on its own: a regular computation may read the code
  of `bool` at the identity stage and the circle's at a later stage
  `τ`, so `teq_el_l` relates `TEl x` to `TBool` while no derivation
  relates the closures shifted by `τ`, and (n3d5c2) is false. Options:
  (i) ask, at every stage, for codes related to the other side's
  closure shifted there; (ii) ask for a derivation of the whole clause
  at every later stage; (iii) ask that the term read a code at every
  stage, related to the shift of the code it reads at the identity
  stage, so that its codes are natural in the stage. Chosen: (iii). (ii) is
  not well founded: at a code read at every stage it asks for an
  infinite descent of derivations, and none exists. (i) ties the codes
  of one term at two stages only through the other side, so
  `teq_el_r_any` (`NbePerUnfold.v`) between two such terms would need
  the shift law it serves. (iii) asks nothing of the other side, so
  symmetry, transitivity, irrelevance and unfolding carry the new
  premise unchanged, and the shift law composes it with the shifted
  derivation of the codes by transitivity. Its cost: the fundamental
  lemma at `TEl` must show that the codes a term reads are natural,
  which `univ_rel` does not yet ask (recorded as open in the plan).
  Reversing it costs the clauses' cases in `NbePer.v`,
  `NbePerIrrel.v`, `NbePerUnfold.v`, `NbePerSym.v`, `NbePerTrans.v`,
  `NbePerTransitivity.v` and `NbePerExt.v`, a few lines each; it
  stops being cheap once (n3d5c2b) lands. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split and technique of C4's Norm part (n3d5c), the
  laws under stages and renamings ([c4-norm.md](../plans/c4-norm.md)).
  Options: restate C3's `NbePerShift.v` and `NbePerRen.v`, which
  prove the laws of `cper` and `cteq` by induction on the type; or
  prove `teq_` under a stage by induction on `teq_`, taking a
  clause's Kripke premises at the composite stage and moving them to
  the shifted closures by `teq_ext` (NbePerExt.v), with the induction
  hypotheses only for the premises at the stage itself. Chosen: the
  second, split into (n3d5c1) the laws of computations and of the
  relations at `bool`, the circle and the universes under stages,
  (n3d5c2) `teq_` under stages and (n3d5c3) the same under renamings,
  since C4's relations are an inductive family (decision of 2026-10-31
  on C4's relations) and most premises are already Kripke. Reversing
  costs (n3d5c1)'s file at most, whose laws either route needs; it
  stops being cheap once (n3d5c2) lands. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the technique of part (n3d5b) of
  [c4-norm.md](../plans/c4-norm.md), the extensionality of `teq_` and
  its relations in environments equal pointwise and pointwise equal
  stages. Options: (a) directly, by induction on `teq_` along
  `comp_eq`, with the laws of the readings and of the relations at
  `bool` and the circle stated for `comp_eq` first; (b) as C3's
  `NbePerExt.v`, from invariance under similarity (C3's `NbeSim*.v`,
  about 860 lines), which (n3d6) would share. Chosen: (a). Why:
  pointwise equality is symmetric, so each law is one implication,
  where similarity's are equivalences proved in both directions, and
  (n3d4e) waits only on extensionality; similarity stays with (n3d6),
  as the plan had it. Reversing costs the files of (n3d5b), about two;
  it stops being cheap once (n3d5c) builds on them.
  Decided under the reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the order of parts (n3d4e) and (n3d5) of
  [c4-norm.md](../plans/c4-norm.md), found sizing (n3d4e) after
  (n3d4d2) landed. The PER laws of `univ_rel` at a level need the
  decodings that the middle computation reads at two fuels related
  alike, and those codes are equal only up to pointwise equal stages
  (`rle` at `RCode`, FuelOrder.v), so (n3d4e) needs `teq_` and its
  relations to respect pointwise equal stages: (n3d5)'s
  extensionality. Options: (a) land (n3d5)'s regularity and
  extensionality first, in parts after C3's `NbeRegular.v` and
  `NbePerExt.v`, then (n3d4e); (b) restate `univ_rel` to relate
  every pair of codes read, which moves the same need to the
  fundamental lemma, where one code is shown related and the others
  must follow; (c) (n3d4e) for the levels whose relations are not
  asked transitivity at a universe, leaving the rest. Chosen: (a). Why:
  it is the plan's own route, with its parts reordered; (b) changes a
  landed definition and only moves the need; (c) splits a law that is
  used whole. Reversing costs only the order of the plan's parts; it
  stops being cheap once (n3d4e) builds on the extensionality.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on symmetry at Σ in C4's equality of type closures, found
  planning part (n3d4b) of [c4-norm.md](../plans/c4-norm.md). The
  clause at Σ chosen by the entry below on the clause at Σ is anchored
  at the left closure's family `B`: the reflection at a neutral
  reading's family is related to the reflection at `B`'s instance.
  Swapping the closures anchors it at `B'`, so symmetry needs the
  reflections at `B`'s and `B'`'s instances related, which only
  reflection, part (n3d7), would give, and reflection needs the PER
  laws. Options: (a) add to `teq_sigma` a premise that, at every
  renaming, stage and related first projections `a` and `a'`, the
  reflections of a neutral term other than `true`, `false`, `base` and
  `loop` at `B`'s instance at `a` and at `B'`'s at `a'` are related by
  the family's relation; it names only the indices and reflection, is
  symmetric itself, and with the PER laws of the family's relation,
  proved in the same induction as symmetry, carries the clause to the
  swapped closures; reflection at Σ then has the premise at hand;
  (b) prove symmetry, the PER laws, reflection and readback in one
  induction; (c) the entry below's option (b), reflection at Σ as a
  pair of reflections, which reopens five landed files. Chosen: (a).
  Why: it is confined to `NbePer.v` and the Σ case of
  `NbePerIrrel.v`'s irrelevance, and keeps the parts of the plan in
  their order; (b) merges three parts into one. Untested: that the
  fundamental lemma can give the premise, by reflection at the family,
  at every Σ type it relates. Reversing costs `NbePer.v` and the laws
  on it; it stops being cheap once reflection, part (n3d7), builds on
  it. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on C4's clause at Σ in the inductive relation chosen by
  the entry below on C4's relations, found planning part (n3d2) of
  [c4-norm.md](../plans/c4-norm.md). C3's `cper` at `Σ A B` asks that
  a neutral reading of either side reflect at a family equal (`cteq`)
  to `B`'s instance at related first projections (C1c's clause of
  2026-10-21, kept by C2 and C3). In an inductive relation indexed by
  the relation of its elements, the element relation is given by an
  equivalence, so a type equality inside it is a non-strictly-positive
  occurrence of the inductive, which Rocq rejects; the entry below did
  not foresee it. Options: (a) keep that entry's choice and state the
  clause through the relation indices: for a neutral reading of either
  side, at every renaming and stage, and related first projections `a`
  and `a'`, the reflection of any neutral term other than `true`,
  `false`, `base` and `loop` at the neutral's family at `a'` is related
  by the family's relation at `a` and `a'` to its reflection at `B`'s
  instance at `a`; it names only the indices and Evaluation.v's
  reflection, and holds unchanged under equivalent relations, so it
  moves between equal closures without the type equality's
  transitivity; (b) reflection at Σ as a pair of reflections, which
  leaves no neutral pairs and so no clause, but changes Evaluation.v's
  reflection and second projection and the laws on them in
  `EvalRen.v`, `EvalStage.v`, `EvalStageExt.v`, `Similarity.v` and
  `EvalSimilar.v`, and readback at Σ; (c) the entry below's option
  (ii), a step index, rejected there. Chosen: (a). Why: it is confined
  to `NbePer.v`, while (b) reopens five landed files; and the clause's
  use in C3, reflection's gluing at Σ (`NbeGlueSigma.v`), needs of the
  neutral's family only that reflections there be related as at `B`.
  Untested: whether the laws after the PER laws (the neutral readings
  of C3's `cneu`, and reflection's gluing) go through with it; if one
  needs the type equality itself, (b) is next. Reversing costs
  `NbePer.v` and the laws on it; it stops being cheap once reflection's
  gluing at Σ builds on it. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the relations of C4's completeness model, part (n3d)
  of [c4-norm.md](../plans/c4-norm.md), found planning it. C3's
  `cper` and `cteq` (`CartesianCircle/NbePer.v`) are fixpoints on the
  syntax of the type. C4's `TEl c` is read through the decoding that
  `c`'s value closes over (`RCode A ρ δ`), which is no subterm of
  `TEl c`, and whose codes are read again from that closure's
  environment, so neither the syntax nor the reading gives a
  structural recursion. Options: (i) McTT's model, on the route of the
  decision of 2026-10-22 on (n3b): the equality of type closures as an
  inductive relation that carries the relation of its elements as an
  index, as McTT's `per_univ_elem` does and as LogRel-Coq's logical
  relation, which D1 to D5 adapt, carries its packs, with the
  universe at level `l` by recursion on the level; (ii) C3's fixpoints
  with a step index bounding the decodings read, two closures related
  when some index relates them, every law then taking the index and
  its monotonicity. Chosen: (i). It is the route already decided, it
  needs no bound on decodings, and the ladder has its pattern; under
  (ii) the relation at `TU l` would need an index for the decodings of
  each related code, which nothing bounds. Cost: (n3d) no longer
  restates C3's (d3) and (d4) file by file. C3's cubical clauses
  (Kripke over renamings and stages, Glue types through `ty_head`, the
  circle's `cs1`) become the inductive's constructors, and its laws,
  by recursion on the type there, become inductions on the relation.
  (n3d1), the computations, stays under either option. Reversing costs
  nothing until (n3d2) lands, and C4's model after. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the form of the law of option (a) of the entry below on
  C3's Dec part (d6d4b3), which relates evaluation under a
  substitution to evaluation under the environment of the
  substitution's values "up to gluing and a fuel offset". No single
  offset holds: the value of `lam t` under a substitution is a closure
  holding `t` under it, whose body evaluates the substitution's terms
  at every fuel the closure is applied at, while the environment
  holds their values at one fuel. Options: (i) an order of readings
  graded by a fuel `g`, a closure's substitution below its
  environment at every fuel up to `g`, with gluing passed from the
  readings of a family of environments evaluated at growing fuels,
  each at its own grade; (ii) an order against the limit of a family
  of readings, a relation on a reading and a sequence, whose clause at
  the circle would need a composition's parts chosen alike across the
  family, which the gluing relation's existential parts do not give.
  Chosen: (i). Why: it is a relation on two readings, as
  `Similarity.v`'s is, so `EvalSimilar.v`'s and `GluingSim.v`'s proofs
  serve as templates, and at the circle one grade fixes one reading of
  the family. Reversing it costs `SubstOrder.v` and
  `SubstOrderLaws.v`, and the parts (d6d4b3b2) and (d6d4b3b3) once
  they build on them; it stops being cheap once (d6d4b3c) does.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the route of C3's Dec part (d6d4b3), the glued `s1ind`
  at a stuck composition ([c3-dec.md](../plans/c3-dec.md)). The plan's
  route, "through `E_s1ind_com` and the glued composition at that
  line", applies `GluingCom.v`'s `glued_com_rule_all`, which takes the
  tube and base glued at every glued environment of a context that
  types them. But `s1ind` on `RHcom` evaluates `s1ind_comt` under an
  environment holding the reading's tube as a path, glued only where
  the cofibration holds, and no type of C3 is partial (as the entry of
  2026-10-24 found for the completeness model); nor does the tube
  variable meet `kan_ok`'s agreement with the base in any context of
  variables. And the composition's line is the motive at the filler
  term, which the glued judgments, not closed under substitution of
  terms (`GluingSubst.v`), do not relate to the motive glued at the
  filler's value (`GluingS1indFill.v`'s `glued_ty_motive_fill`).
  Options: (a) at the level of values: a law relating the evaluation
  of a term under a substitution to its evaluation under the
  environment of the substitution's values, up to gluing and a fuel
  offset, and the Kan property of glued lines at one environment, its
  tube and base glued as values, for lines free of Glue types, by
  induction on the line as `GluingCom.v`'s; (b) restate the glued
  judgments and rules over pairs of a substitution and an
  environment, as the completeness model's `csub_per` does, some
  twenty landed files; (c) change `Evaluation.v`'s `s1ind_comt` to
  hold the filler as a variable, which reopens the completeness
  model's parts at `s1ind`, some twenty-five files. Chosen: (a). Why:
  it adds files and changes none landed, where (b) restates landed
  rules and (c) reopens landed proofs. (d6d4b2) as landed serves every
  option. If the law of (a)'s first part fails at the fuel, the
  question comes back here. Reversing it costs the parts built on (a);
  it stops being cheap once (d6d4b3c) builds on them. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how C3's Dec continues after the experiment "Lifting
  plainness from C2's Dec" (`docs/experiments/lifting-plainness.md`),
  which ended within its budget with (a′) complete on C2-Plain and its
  soundness, decision and Kan composition untested, so that lifting
  plainness in C2 is not planned. Options: (a) C3's (d6d4) to (d8)
  proceed for plain terms, as C2's did, plainness extended to an
  `s1ind`'s motive; (b) a further experiment, soundness of (a′) on
  C2-Plain, before C3's (d6d4); (c) record plainness now as a boundary
  of the cubical branch. Chosen: (a), since (b) would decide only half
  of what the lift needs (Kan composition at Glue types stays), and
  the experiment's request accepts re-planning C3's parts built on
  plainness once if the lift comes; (c) waits on the experiment that
  the verdict proposes, which stays open in the backlog. Cost of
  reversing: C3's (d6d4) to (d8) restated for all terms, as C2's would
  be; it grows with each of those parts, and stops being cheap once
  C3's Dec is present and C4's Norm builds on it. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of the experiment "Lifting plainness from
  C2's Dec" after (p4), found planning (p5): C2's route from its model
  to completeness passes through reflection and reification (about
  1,200 lines in C2), its similarity of readings and related
  substitutions (about 1,500), and the fundamental lemma, more than
  one batch. Options: (a) (p5) reflection, reification and type
  readback, where (a′) could fail since it reads `T`, `f` and `g` at
  the faces; (p6) the note, with the fundamental lemma and completeness
  only if they fit, else recorded as untested with what C2's restated
  proof would need; (b) (p5) the fundamental lemma first; (c) exceed
  the budget, which rule 1 forbids. Chosen: (a), since type readback is
  the step that (a′) adds and C2's fundamental lemma is otherwise
  restated. Cost of reversing: none in code; the parts after (p4)
  would be re-split. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the split of the experiment "Lifting plainness from
  C2's Dec" (`docs/experiments/lifting-plainness.md`), found building
  (p3): the completeness model is stated over laws of evaluation (fuel,
  equivalent readings, stages), about 600 lines in C2-Plain, which the
  plan of the same day left out. Options: (a) spend (p3) on the laws
  and fold the fundamental lemma into (p5), so that (p6) holds the
  note and soundness only if it fits; (b) keep the plan and exceed the
  budget of six batches, which rule 1 forbids; (c) stop the experiment
  now as inconclusive. Chosen: (a), since completeness is where (a′)
  could fail and soundness follows C2's (d6), whose obstacle was the
  readback's loss. Cost of reversing: none in code; the parts after
  (p3) would be re-split. Decided under the reversible-decision rule;
  the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how the experiment "Lifting plainness from C2's Dec"
  starts (`docs/experiments/lifting-plainness.md`). Option (a) cannot
  write a Glue type's `T`, read at the faces of a cofibration of
  several faces, as one type of C2's syntax, which has no systems in
  types. Options: (a′) read back into normal forms of the experiment's
  own whose Glue types carry systems of their parts, as Sterling and
  Angiuli's normal Glue types take a partial normal type (arXiv
  2101.11479v2, Fig. 7, p. 9); (d) compare `if` motives by the
  decision of type equality; (a) only for cofibrations of one face.
  Chosen: (a′) first, since it keeps C2's syntax and its decision
  needs no normal forms that are terms, and the small system C2-Plain,
  over C2's syntax, with equivalences `qeqv f g` whose part `g` only
  equality reads, without Π, Σ, paths or Kan composition. Cost of
  reversing: the experiment's parts after (p1); it stops being cheap
  once (p3) builds the model on (a′)'s normal forms. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the clause at the circle of C3's gluing relation for
  soundness ([c3-dec.md](../plans/c3-dec.md), part (d6c1)). Options:
  (a) an inductive relation `gs1` (`GluingS1.v`): a term is glued to the
  reading out of fuel, to a normal form other than a composition that
  `nf_of` relates it to, and to a stuck composition `RHcom` when it
  equals a composition whose tube is glued to the reading's tube at
  the stages where the cofibration holds and whose base is glued to
  the reading's base at every stage; (b) the clause of `bool`: every
  normal form that readback gives of the reading is one `nf_of`
  relates the term to. Chosen: (a). Why: (b) suffices for
  reification but not for `s1ind`, which on a stuck composition
  evaluates `s1ind_com` with the reading's tube and base
  (`Evaluation.v`), so its case needs the term's own tube and base
  glued to them; (a) also gives (b)'s conclusion, by induction on
  `gs1`. Reversing it costs `GluingS1.v` and the circle's
  cases of the files after it; it stops being cheap once C3's gluing
  at `s1ind` (after C2's (d6c5)) builds on it. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-31: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how C3's fundamental lemma reads the premises of
  `T_s1ind` at the rules `E_s1ind_loop` and `E_s1ind_com`, which
  premise only the typing of the `s1ind`
  ([c3-dec.md](../plans/c3-dec.md), part (d4c4a)). Options: (a) add a
  clause to the motive of a typing (`cs1ind_coh` in
  `NbeFundMotive.v`) holding those premises valid, with those of the
  scrutinee's composition, as `ccom_coh` does for `T_com`; (b) add
  the premises to the rules in `Typing.v`; (c) recover them by
  inverting the typing and a separate induction. Chosen: (a). Why:
  (b) changes C3's judgments, on which its landed theorems rest; (c)
  gives the premises' derivations but not their motives, which the
  semantic rules need; (a) is the form the motive already takes for
  compositions and splits. Reversing it costs `NbeFundMotive.v`'s
  clause and the cases of `NbeFundS1.v`; it stops being cheap once
  C3's `NbeFundamental.v` (part (d4c4b)) builds on it. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-10-24: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the route of C3's Dec part (d4c3e4), the rule
  `E_s1ind_com` in the completeness model
  ([c3-dec.md](../plans/c3-dec.md)). At a stuck scrutinee the `s1ind`
  reads the evaluation of `s1ind_comt` in `cs1env`, whose variables
  stand for the composition's parts, and the rule's right side is the
  term `s1ind_com` of the parts themselves. Options: (a) glue the
  `s1ind` by `cper_s1ind_hcom` to the term `s1ind_com` on the same
  side, and relate the two compositions at each stuck stage by the
  line's `ckan_at`, the term side's line and parts against the
  environment's; (b) type `s1ind_comt` semantically in a context of
  its variables and move between the environment and the substitution
  by `csub_per`; (c) relate the two evaluations by similarity and
  cofinality. Chosen: (a). Why: (b) needs a type for the tube's
  variable, which is a path only where the cofibration holds, and no
  type of C3 is partial; (c) fails at a motive whose composition
  evaluates to a closure (Π), which holds the parts as terms in one
  evaluation and as variables in the other, and similarity relates
  closures only up to renaming and substitution of dimensions. Reversing
  it costs the parts (d4c3e4a) to (d4c3e4c) built on it; it stops being
  cheap once (d4c3e4d) lands. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on the
  third premise of C3's `s1v_com_stuck` (`NbeS1indStuck.v`), part
  (d4c3d3b4b2d2a) of [c3-dec.md](../plans/c3-dec.md). Part
  (d4c3d3b4b2c) stated it (`NbeS1indStuckInst.v`'s `s1v_stuck_src`)
  from `s1vrel` at the tube at the source against the base of the
  composition read at the stuck stage, which the case `cs1_hcom`'s
  inductive hypotheses do not give: no pair of `s1coh` relates them,
  and `s1vrel` is neither symmetric nor transitive, so the pairs of
  `s1coh_htube` and `s1coh_hbase` and the scrutinee's own clause do
  not compose into it. Options: (a) compose the relation in the model,
  where `cper` is a PER: through the other side at the line's end
  (`s1v_com_tube`, `s1v_com_base`) to the instances under the shifted
  parts, and there by `s1v_inst_src` at the scrutinee, shifted to the
  stage (`NbeS1indStuckSrc.v`); (b) prove `s1vrel` symmetric and
  transitive, which mixes its neutral disjunct with the relation and
  swaps the motives and substitutions; (c) add the missing clause to
  `cs1_hcom`, which reopens `cs1`'s laws (d3b) to (d3d). Chosen: (a),
  one file and no change to a definition. Cost of reversing: that file
  and the premise of `NbeS1indStuckInst.v` it replaced; dearer once
  (d4c3d3b4b2d2b) glues a side on it. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, revising
  the entry below on how the scrutinees of C3's `s1vrel`
  (`NbeS1indRule.v`) are tied to the computations it relates, for part
  (d4c3d3b4b2d) of [c3-dec.md](../plans/c3-dec.md). The assembly of the
  case `cs1_hcom` must move the inductive hypotheses, stated at the
  tubes, bases and pairs of `s1coh` of the computation `cs1` relates,
  to those of the scrutinee, which is only similar to a computation
  cofinal to it; one step of `c1sim` does not compose with another, so
  `s1vrel` did not move along it. Options: (a) make `c1sim` the chains
  of such steps, an inductive relation with a step and a transitivity
  constructor, so that `s1vrel`, `cs1`, `chcom`, `s1stuck`, shifts,
  tubes and bases move along it (`NbeS1indMove.v`); (b) prove that
  cofinality and similarity commute, so one step absorbs another, which
  needs laws of `rsim` against `rle` the collection does not have; (c)
  restate the parts (d4c3d3b4a) to (d4c3d3b4b2c) at the computation
  `cs1` relates rather than at the scrutinee. Chosen: (a). It changes
  one definition, its two laws and the base case, and every statement
  already landed keeps its form, while (b) is new metatheory and (c)
  restates six landed parts. Cost of reversing: the same three lemmas
  and `NbeS1indMove.v`; dearer once (d4c3d3b4b2d2) assembles the case
  on it. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-10-23: decision under the reversible-decision rule, on how
  the scrutinees of C3's `s1vrel` (`NbeS1indRule.v`) are tied to the
  computations it relates, part (d4c3d3b4b2b) of
  [c3-dec.md](../plans/c3-dec.md). At the trivial stages of a stuck
  composition the `s1ind` must be read as an instance of `s1var` in
  the larger context of `s1ind_comt`'s environment, where its
  scrutinee, a renamed term, evaluates to a computation similar
  (`csim`) to the scrutinee, not cofinal to it, and similarity has no
  converse. Options: (a) ask the scrutinees to be cofinal to the
  computations up to similarity (`c1sim`), since `crnf`, `cs1stab`,
  `chcom`, `s1stuck` and `cs1` are all invariant under `csim`
  (`NbeSimS1.v`); (b) keep cofinality and prove a converse of
  `csim_eval` for renamings past the environment's entries; (c) add
  the scrutinee to `cs1envp` as a fifth entry, so the instance reads
  it as a variable. Chosen: (a). It changes one definition and the
  base case, while (b) needs evaluation laws the collection does not
  have, and (c) changes `s1ind_comt`'s environment, on which the
  parts (d4c3d1) to (d4c3d3b4a) are stated. Cost of reversing: the
  base case `s1vrel_nf` and the users of `s1vrel`'s scrutinee
  premise; dearer once (d4c3d3b4b2d) assembles the case `cs1_hcom` on
  it. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-10-23: decision under the reversible-decision rule, on how
  C3's `s1ind` at a stuck composition is related, at a later stage
  where its scrutinee is stuck again, to the composition it was glued
  to, part (d4c3d3b3c) of [c3-dec.md](../plans/c3-dec.md). There the
  `s1ind` reads `s1ind_comt` under the shifted scrutinee's own tube
  and base, which `cs1` relates to the shifted tube and base of the
  scrutinee only as elements of the circle (`s1coh_htube`,
  `s1coh_hbase`), not as equal computations. Options: (a) state the
  relation of two evaluations of `s1ind_comt` (`NbeFillS1.v`,
  `NbeS1indLine.v`, `NbeS1indCom.v`) with the other side's scrutinee
  given by its tube, base and cofibration and the clauses of `cs1`
  between them (`s1parts`), the present statements its instance by
  `cs1_hcom_inv2`; (b) state them with the other side's environment
  shifted by a stage, the clauses of `cs1` at stages composed with it;
  (c) build from the shifted tube and base a stuck composition related
  to the shifted scrutinee by `cs1`, and keep the statements. Chosen:
  (a). Under (c) the built computation needs its regularity and the
  coherence clauses of `cs1_hcom`, which (a) never asks; (b) carries a
  stage through every lemma and still needs the scrutinee's
  evaluation moved between stages, which (a) needs once, in the stuck
  case. Cost of reversing: the parts (c1) to (c3) of (d4c3d3b3c);
  dearer once (d4c3d3b4)'s induction builds on them. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on how
  C3's rule of `s1ind` at a stuck composition reaches the cases at
  `base`, `loop` and neutrals, part (d4c3c2) of
  [c3-dec.md](../plans/c3-dec.md). Options: (a) relate the `s1ind`s of
  the base and the tube inside `s1ind_comt` to the `s1ind` of a
  variable consed to the environment, with the branches as weakened
  terms, as the plan said; (b) state them as instances of the `s1ind`
  of a variable whose branches are variables too (`NbeS1indVar.v`'s
  `s1var` and `s1sub`), in a context holding the circle, the branch at
  `loop` as a path and the branch at `base` (`NbeS1indCtx.v`). Chosen:
  (b). Under (a) neither side is similar to its target: the tube's
  scrutinee is read through `papp`, two fuels after a variable bound
  to the tube, and the branch at `loop` of `s1ind_comt` is the
  eta-expansion `papp (var 3) (dvar 0)`; under (b) the terms are
  equal, and the cost moves to the premises in the larger context.
  Cost of reversing: `NbeS1indVar.v` and `NbeS1indCtx.v`; dearer once
  (d4c3d3)'s induction builds on them. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on C3's
  completeness model at the circle, before part (d4c) of
  [c3-dec.md](../plans/c3-dec.md). `cs1` (`NbePer.v`) relates
  computations stage by stage and asks nothing between stages, so a
  computation may read `base` at one stage and a neutral at a later
  one; `s1ind` into `bool` on it reads `true` and then a neutral,
  against `cstable`, so the semantic rule of `s1ind` fails at a
  variable of the circle. Options: (a) stability and coherence inside
  `cs1`: `cs1_nf` asks that a reading of `base` or `loop` reads its
  instance at every later stage, as `cstable` asks at `bool`, and
  `cs1_hcom` asks of each side, as sub-derivations, that at every later
  stage it is related to its base along a trivial direction, to its
  tube at the target where the cofibration holds, and is elsewhere a
  stuck composition whose tube and base are related to the shifted
  ones; reflection then excludes `base` and `loop` from its neutrals;
  (b) the same asked up to cofinality rather than by `cs1`, which the
  gluing law at the circle cannot prove, since it agrees with related
  computations one stage at a time; (c) a coherence theorem for every
  value evaluation produces, at every type, which the neutrals defeat.
  Chosen: (a). The sub-derivations make the cases of `s1ind` at later
  stages instances of the induction on `cs1`, and the gluing law
  builds them from the coherence of the computation it glues to. With
  it, (d4c) splits into (d4c1) to (d4c4). Cost of reversing: the
  circle's laws in `NbeS1Laws.v`, `NbeS1Order.v`, `NbeSimS1.v`,
  `NbeGlueS1.v`, `NbeSemS1.v` and `NbeKanS1.v`, and the exclusion in
  `crefl_at`; dearer once (d4c2)'s `s1ind` builds on it. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on C3's
  completeness model at the circle, part (d3a) of
  [c3-dec.md](../plans/c3-dec.md). Options for the stuck composition's
  clause of `cs1` (`NbePer.v`): (a) tubes related at every stage, as
  similarity relates them; (b) only where the cofibration holds, where
  they are typed, as C3's `s1v` asks; and for the agreement of tube and
  base, (c) none, (d) each side's tube at the source related to its own
  base, (e) one side's tube to the other's base. Chosen: (b) and (d):
  evaluation gives no relation of a tube off its cofibration, and (d)
  keeps symmetry and transitivity free of the PER laws they prove,
  while (e) follows from (d) by them; `ckan_at`'s premises then hold of
  the tubes and bases that `s1ind` composes. With it, (d3) split into
  (d3a) to (d3f) after C2's parts. Cost of reversing: `NbePer.v`'s
  clause and `NbeS1Laws.v`; dearer once (d3d)'s readback and (d4)'s
  `s1ind` case build on it. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on the
  order of the work after C2's Dec, whose last part landed. Options:
  (a) C4's Norm, part (n3b) of [c4-norm.md](../plans/c4-norm.md),
  first, since C5 waits on it; (b) C3's Dec first, C3 being the first
  unfinished row in map order (rule 4 of `selecting-work.md`), whose
  Cons by route (ii) waits on it. Chosen: (b). C4's domain has the
  circle, and evaluating `s1ind` on a stuck composition in the circle
  is new: no row has decided the circle's equality yet. C3's part (d1)
  meets it without the universes, and C4's (n3b) then restates C3's
  domain with codes, as each part of C4's Norm restates C2's. So (b)
  is not only restatement deferred by rule 2: C4's Norm needs its
  first part. Cost of reversing: none until (d1) lands; afterwards the
  order of batches only, since C4's (n3b) would restate C3's (d1)
  either way. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on the
  certificate of C2's checker, found building (d8c) of
  [c2-dec.md](../plans/c2-dec.md). LibCert's `PropDeciders` decides
  conversion on all its inputs and takes a fragment of types and terms
  that does not see the context; C2 decides conversion for plain
  inputs and typing on a fragment that depends on the hypotheses.
  Options: (a) a new part (d8d), a LibCert bundle with given domains,
  conversion's included and the fragment's over the context, of which
  `PropDeciders` is a case; (b) change `PropDeciders` itself, which
  restates the certificates of C1b, C1b-SNe and C1c; (c) no
  certificate while the cell is partial. Chosen: (a), which leaves the
  present certificates as they are; (d8c) lands the checker without
  it. Cost of reversing: one part of the plan. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on the
  fragment of C2's checker, planning part (d8) of
  [c2-dec.md](../plans/c2-dec.md). C1c's checker reads the head of a
  type syntactically, valid under any hypotheses since C1c's equal
  types share a head unless the hypotheses are absurd. In C2 a Glue
  type equals its partial type where its cofibration holds, so under
  hypotheses that are not prime equal types may have different heads
  on different faces, and two equal Glue types need not have
  equivalent cofibrations: with `φ = [i=0 ∨ i=1]`,
  `TGlue (i=0) (TGlue ⊥ T' f' B') f B` equals `TGlue ⊥ T' f' B'` when
  `B ≡ B'` on `i=1`. Then `glue a t u` checked at a type fixes the base
  `B` of its Glue type only on the faces where `a` fails, and where `a`
  holds its typing asks for an equivalence `f` with `f t ≡ u` into some
  `B`, an inhabitation question. Options: (i) read heads by `whd` under
  the hypotheses, with injectivity of Π, Σ and paths glued from prime
  faces, and admit `glue` and `unglue` only where the hypotheses are
  absurd, or pointed (`Primes.v`, so prime) and do not entail their
  cofibration, the fragment then depending on the hypotheses at each
  subterm; (ii) decide typing face by face, unsound since typing, unlike
  equality, does not glue along a cover (`glue`'s base must be one type
  on every face); (iii) annotate `glue` with its Glue type, which
  changes C2's syntax and every present cell, the owner's under rule 4.
  Chosen: (i). The excluded positions are those where `glue` and
  `unglue` reduce away (`E_glue_face`, `E_unglue_face`) or where the
  hypotheses split. Split of (d8): (d8a) the inversion under any
  hypotheses (`Primes.v`, `HypInversion.v`); (d8b) the checker's cases;
  (d8c) its recursion over the fragment, the decision of typing and its
  certificate. Cost of reversing: the checker's fragment and cases,
  cheap until (d8c) states the certificate. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on how
  C2's glued validity of a line, `gkv` (`GluingValid.v`, part (d6c6c)
  of [c2-dec.md](../plans/c2-dec.md)), is indexed, part (d6c7d4b). The
  rule of `com` at a Glue line composes in `T` where `∀z.α` holds, so
  it asks for `T`'s validity under `∀z.α`, while the Glue clause gives
  it under `α`; C1c's `gkv`, indexed by the cofibrations and context of
  the type, is not closed under stronger cofibrations, since its Π and
  Σ clauses quantify over glued terms under the given ones. Options:
  (i) index `gkv` by the cofibrations its instance lives under, with
  the Π and Σ clauses Kripke in them, so that `gkv_kripke` also gives
  stronger cofibrations; (ii) add to the Glue clause `T`'s validity
  under every stronger cofibration, which `gkv_inst` does not preserve;
  (iii) give the rule at a Glue line's `T` from outside `gkv`, in the
  fundamental lemma, which cannot reach a Glue line inside a Π or Σ
  family. Chosen: (i), since it changes one definition and simplifies
  its theorems (no context argument, no equation of instance lists in
  `gkv_inst`). Its cost for (d6c8): the fundamental lemma's motive at a
  type quantifies over cofibrations stronger than the substitution's
  instance, as the Π clause now does. Reversing costs `GluingValid.v`
  and the lemmas on lines in `GluingComPath.v`, `GluingComSigma.v` and
  `GluingComPi.v`; it stays cheap until (d6c8) builds on it. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on how
  part (d6c7d) of [c2-dec.md](../plans/c2-dec.md), the rule of `com`
  at a Glue line in C2's glued judgments, is built. Options: (i) glue
  each step of `com_glue` (`ComGlue.v`) as `ComGlueTyping.v` types it,
  with the rule of `com` at the lines it composes in (`B`, the
  constant lines of `B⟨r'/z⟩` and of each fiber of `f⟨r'/z⟩`, and
  `T`'s filler) taken as hypotheses, discharged at a Glue line in a
  later part; (ii) prove the rule at a Glue line in one file, inside
  the induction on the line's size. Chosen: (i), since the steps then
  read as their typing lemmas do and the induction (C1c's
  `GluingCom.v`) only supplies the hypotheses; the parts landed as
  `GluingFiber.v` and `GluingComGlue.v`. Also: (d6c7c), Σ lines,
  landed with (d6c7b), Π lines, since C1c's Π file imports its Σ
  file. Reversing costs those two files' hypotheses; it stays cheap
  until (d6c7d4) discharges them. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on the
  clause at Glue types of C2's glued validity of a line ([gkv],
  `GluingValid.v`, part (d6c6c) of [c2-dec.md](../plans/c2-dec.md)),
  which C1c's validity lacks. Options: (i) ask that `T` be valid under
  the cofibration, `B` valid, and the equivalence's instances glued
  under the cofibration; (ii) ask only that `T` and `B` be valid,
  leaving the equivalence to the rule of `com` at a Glue line;
  (iii) split by whether the cofibration holds at the stage, as C2's
  `ckv` (`NbeKanValid.v`) does. Chosen: (i), since `com_glue`, which
  `E_com_glue` unfolds to, applies the equivalence and composes at `T`
  and `B`, and the clause keeps the shape of the endpoints' clause, whose
  proofs serve for it; (iii) is not needed here, since the gluing
  relation itself splits a Glue type by whether its cofibration holds
  at the stage (`Gluing.v`).
  Reversing costs `GluingValid.v`'s Glue cases and what (d6c7) and
  (d6c8) build on it; it stays cheap until (d6c7) proves the rule at a
  Glue line. Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-10-23: decision under the reversible-decision rule, "normal
  forms as a relation", on how C2's soundness (part (d6c3c) of
  [c2-dec.md](../plans/c2-dec.md)) states reification. Planning
  (d6c3c) found that reification at a Glue type cannot give a
  representative of (d6b2) (`Representatives.v`): its system's
  entries must be fixed by their faces' unifiers, and a glued value's
  reading at a face's stage is not known to be fixed there, since
  values carry no naturality. Options: (i) keep the typed
  representatives and add an invariant that readings at a face's
  stage are fixed by its unifier; (ii) have readback apply the face's
  unifier to each entry; (iii) replace the representatives by a
  relation between a term and a normal form, whose system entries are
  normal forms of the term's instances at the faces (`NfOf.v`), with
  uniqueness up to judgmental equality (`NfOfUnique.v`). Chosen: (iii),
  as part (d6b4), since it asks nothing of values and the instances
  are what gluing at the faces' stages gives; (i) would change the
  domain's laws, and (ii) the readback whose completeness (d4) proved.
  Its cost: (d6b5) restates the gluing's clause at `bool` by the
  relation; `Representatives.v` and `Uniqueness.v` stay, audited but
  unused by the route, since removing headline theorems is the
  owner's (rule 4). Reversing costs (d6b4) and (d6b5); it
  stays cheap until (d6c3c) builds on the relation. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on how the
  gluing for C2's soundness (part (d6c1), `Gluing.v`) treats Glue
  types. Options: (i) a clause by the type at the stage, as its `T`
  where its cofibration holds and by its `unglue` at `B` elsewhere,
  the parts left to the later stages where the cofibration holds, by
  recursion on shapes whose cofibrations are ignored; (ii) a clause
  that also glues the parts at every later stage on the cofibration,
  as `cper` in `NbePer.v` asks of them; (iii) recursion on a depth
  instead of shapes, matching on the type's head. Chosen: (i), since a
  value glued at every stage already carries the parts at those
  stages, which reification reads, and it keeps C1c's shapes and
  proofs. Its cost: the relation's shape and the type's may differ by
  Glue types whose cofibrations hold, so (d6c2)'s conversion takes a
  shape on each side, matching its type's skeleton, by induction on
  their sizes. Reversing costs (d6c1) and what builds on it; it stays
  cheap until (d6c3)'s reification builds on the clause. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on the open
  question the backlog left to a review of section 7: whether C2's
  `Model*.v` (route (i) of C2's Cons, parts (c1) to (c3c)), audited but
  named by no cell since C2's Cons came by route (ii), are kept as a
  start on canonicity or removed. Options: keep them; remove them.
  Chosen: keep. Removing them would remove audited headline theorems,
  which rule 4 leaves to the owner, and the Dec route already builds
  on one of them (`NbeKanGlue.v` imports `ModelComPath.v` for its
  `csubst_cshift`), so removal would also move that law. Reversing
  costs one batch that moves `csubst_cshift` and deletes the rest, with the owner's consent; it
  stays cheap while nothing else builds on them. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-23: owner decision, relayed by another session, on the size
  of the backlog. Decisions made under rule 3, and relayed owner
  decisions and requests that stand as rules, go in this file,
  append-only, newest first, one entry per decision; a decision still
  waiting on the owner leaves one backlog line pointing to its entry.
  A plan with more than a few parts lives in its own file under
  `docs/plans/`, or, for an experiment, in that experiment's file under
  `docs/experiments/`; the backlog points to it in one line, and the
  plan file is deleted in the batch that lands its last part. The
  backlog holds only open work: blocked work, open questions and
  pending checks; no "landed" lines, since `git log` records those, and
  no pitfalls, which go in `pitfalls.md`. Pruning is part of finishing
  a batch: before the STOP line, the final message lists the backlog
  lines the batch removed, next to its rule-3 decisions, or writes
  "Backlog lines removed: none." (rule 6 of "Evidence first, and decide
  what can be undone" in `selecting-work.md`, and
  `review-checklist.md`). The decision changes neither the map, nor the
  theorems, nor what a batch selects.
- 2026-10-23: decision under the reversible-decision rule, on the
  finding above. Options: (a) strengthen `cteq`'s Glue clause and read
  a motive's Glue parts at the faces, reworking the laws of (d3) and
  (d4); (b) systems in types, the owner's under rule 4 (it changes C2's
  syntax and every present cell); (c) state the decision of term
  equality for plain terms, types and contexts, whose `if` motives have
  no Glue type in their type structure (`Plain.v`), the Dec cell then
  partial; (d) compare `if` motives by the decision of type equality
  instead of syntactically, reworking readback and completeness.
  Chosen: (c), which leaves (d1) to (d5) as they are, and which (a)
  can lift later by removing the hypothesis. Kan composition writes no
  `if`, so plain terms evaluate to plain neutrals. New split of (d6):
  (d6a) plainness and its laws (`Plain.v`, landed 2026-10-23); (d6b)
  the representatives of readings, terms whose placeholders erased are
  the readback, and the uniqueness of plain normal and neutral
  representatives up to judgmental equality (a neutral `unglue`'s
  equivalence fixed by its argument's type, `glue_eq_inv`); (d6c) on,
  the gluing after C1c's `Gluing*.v`, relating a term to a
  representative of its reading. (d7) then decides equality of plain
  terms, and `TypeDecision.v` takes a decider restricted to plain
  terms. Cost of reversing: the hypotheses of plainness in (d6) and
  (d7), cheap until (d7) states the cell. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on the
  finding above. Options: (a) readback fills `glue`'s part with the
  system (`tsplit`s over the faces of the cofibration, `abort` for
  none) of its readbacks at the stages of those faces, so that term
  normal forms lose nothing but `unglue`'s equivalence and the parts
  of Glue types in `if` motives; (b) neutral readings that keep values,
  reworking Domain.v and the 22k lines of (d1) to (d4); (c) systems in
  types, which changes C2's syntax and every present cell's statement,
  the owner's under rule 4; (d) the comparison of (d5) as planned,
  unsound by the finding. Chosen: (a), local to readback's Glue case,
  `Fuel.v` and `NbeGlueGlue.v`. New split of what remains: (d5a) the
  filled readback, with its fuel laws and completeness; (d5b) the
  decision of type equality by `Injectivity.v`'s inversion, Glue types
  face by face, delegating terms; (d6) gluing for soundness, neutrals
  carrying their types; (d7) the decision of equality; (d8) the checker
  and its certificate. Open, for (d6): whether a Glue type's part in a
  frozen `if` motive matters for soundness, or the certificate's domain
  must exclude Glue types from `if` motives. Cost of reversing: the
  Glue case of readback and its laws, cheap until (d6) builds on the
  filled readback. Decided under the reversible-decision rule; the
  owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, on the
  motive of an equality of terms in C2's fundamental lemma, found
  building (d4f2). (d4f1) dropped the type's validity from `cv_eq`,
  saying no rule reads it, but `E_app` and `E_snd` do: `csem_app` and
  `csem_snd` ask the family `B` semantically well formed under `A`,
  and the semantic judgment at `TPi A B` or `TSigma A B` does not give
  it. Options: (a) a motive `cv_tmeq`, `cv_eq` with its type's
  `cv_ty`, as C1c's motive is, leaving `cv_eq` for the premises of
  splits and compositions; (b) a semantic inversion of Π and Σ types
  in the completeness model, reading the model's values. Chosen: (a),
  since every rule's type is valid from its premises' motives and (b)
  reaches into `cteq`. Cost of reversing: `cv_tmeq` in
  `NbeFundMotive.v` and the cases of `NbeFundGlue.v` and
  `NbeFundamental.v`; it stops being cheap once (d4g), completeness,
  builds on it. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-10-23: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the motive of a well-formed type in C2's fundamental
  lemma, found planning (d4f). `csem_unglue` asks `B` semantically
  valid under `φ`, and at `T_unglue` no premise's motive gives it where
  `φ` entails the cofibration: `ckv` reads the Glue type there as its
  `T`, and `f`'s motive gives `B` only under the cofibration, inside
  `equiv T B`. Options: (a) a deep motive, `cvt`, asking every Glue
  type in a type, at every depth, for its parts, carried by a typing's
  type and both sides of an equality of types, as C2's
  `OpenFundamental.v` carries a type's computability; (b) a semantic
  lemma giving `B`'s validity from the Glue type's and `f`'s, by
  strengthening `B` under `T`'s reflected variables, stage by stage.
  Chosen: (a), since its laws follow `ckv`'s and (b) reads the model's
  values. `cv_eq` then drops C1c's validity of its type, which no rule
  reads. Cost of reversing: `NbeValidDeep.v`, the motives in
  `NbeFundMotive.v` and the right sides in `NbeFundTyEq.v`; it stops
  being cheap once (d4f2), the fundamental lemma, builds on it. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-10-23: decision under the reversible-decision rule, revising
  the decision of the same day on the motive of an equality of types
  in C2's fundamental lemma, found building (d4b). Option (a), the
  closure of `ckv` under absurd hypotheses and splits, fails at
  `TE_glue`: its `T` parts are equal under `a :: φ`, where the closure
  may hold only by a split, and `ckv`'s clause at two Glue types asks
  `ckv` itself of them under `a :: φ`, which a split there does not
  give. `TE_path` asks the same of its line under a shifted context.
  Chosen now: option (b), the semantic equality at every substitution
  of dimensions with the Kan predicate of the pair at every
  substitution (`ckanv`, `NbeKanLineEq.v`), whose transitivity across
  semantically equal types, symmetry, splits by the line's generic
  point and absurd case are proved there. Glue congruence reads the
  predicate from the parts' semantic equalities and their Kan
  predicates (`NbeKanLineGlueOff.v`'s case off the cofibration), and
  `ckv` stays the motive of a well-formed type. Revised plan of (d4):
  (d4c) the Kan predicate of a pair at each type former, from its
  parts' predicates, and at `TE_glue_face`; (d4d) `E_com` and
  `E_com_glue` from the pair's predicate; (d4e) the motives; (d4f)
  the fundamental lemma; (d4g) completeness. Cost of reversing: the
  motive of `ty_eq`; it stops being cheap once (d4f) builds on it.
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-10-23: decision under the reversible-decision rule, on the
  scope of the experiment "Swan's identity type in Cartesian cubical
  type theory", following an owner request relayed by another session
  that the related literature be cited (`docs/literature.md`). Angiuli
  et al. (MSCS 2021, §2.16, pp. 453–454) already adapt Swan's
  construction to Cartesian cubes. That section adds three cofibration
  rules: interprovable cofibrations are equal, and two that close
  cofibrations under conjunction. C1a's cofibrations have equality,
  disjunction and ∀ but no conjunction. Options: (a) keep the question
  as written; (b) start from §2.16 and ask whether C1a's cofibrations
  can take those three rules, and at what cost to C1a's decision of
  entailment. Chosen: (b), since the construction is known to apply
  given the rules, so the open part is the rules. The suggestion came
  from the relaying session. Reversing it costs one line of the map;
  it stops being cheap once the experiment starts. Decided under the
  reversible-decision rule; the owner may overturn it. Correction of
  2026-11-07: p. 454 gives four rules, not three: the third that closes
  cofibrations under conjunction is its formation, `Ψ ⊢ α ∧ β cofib`.
  The choice is unchanged.
- 2026-10-23: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the motive of an equality of types in C2's fundamental
  lemma, found planning (d4). C1c's motive, valid or absurd (`ckva`),
  fails at `TE_split` in C2: under `φ = [i=0 ∨ i=1]`, a Glue type
  along `i=0` over a Glue type along `i=1` equals, by `TE_split` and
  `TE_glue_face`, one with the two cofibrations nested the other way,
  but `ckv` reads the left Glue type's cofibration against the right
  side's head under `φ`, and neither entails the other under `φ`.
  Options: (a) the motive is the closure of `ckv` under absurd
  hypotheses and splits (an inductive predicate), with both sides'
  validity, and the rules that read a pair of types, `E_com` alone,
  take the Kan predicate from the closure, splitting a line's stage at
  its generic point; (b) the motive is the semantic equality at every
  substitution of dimensions with the Kan predicate of the pair at
  every substitution, closed under transitivity by the predicate's own
  transitivity, which is not proved; (c) revisit `ckv` (option (b) of
  the design question of 2026-10-22), reopening `NbeKanValid.v` and the
  parts built on it. Chosen: (a), since it keeps `ckv` and the Kan
  predicate as they are and its laws are structural. Cost of
  reversing: the motive of `ty_eq` and the parts (d4b) to (d4f) that
  read it; it stops being cheap once (d4f), the fundamental lemma,
  builds on it. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-10-23: decision, C4-SNe's Norm cell, under the
  reversible-decision rule. Options: (i) `present`, since every
  well-typed term and type equals the output of normalization by
  evaluation, which equal ones share; (ii) `partial`, since, unlike
  C1b-SNe's and STLC-NbE's, those outputs are not shown normal by a
  predicate of normal forms; (iii) `absent`. Chosen: (ii), the claim
  the proofs support; a predicate of normal forms and a proof that
  readback lands in it would make the cell present. Reversing it costs
  a cell, a cells.txt line and a note, and stays cheap unless a later
  batch builds on the cell. Decided under the reversible-decision
  rule; the owner may overturn it.
- 2026-10-23: decision, C4-SNe, under the reversible-decision rule.
  Options: (i) keep C4-SNe's rules and prove the injectivity of path
  types and of `cpath` before soundness, which needs soundness; (ii)
  restate `E_path_beta` with the typing of the body, as C4's
  `Typing.v` does (a premise added), and `TE_El_path` with the
  premises of `T_cpath` (an equivalent rule, by `cpath_inv`); (iii)
  restate the predicates at the syntactic type, losing closure under
  equal types without inversion. Chose (ii): it matches C4, whose
  `E_path_beta` was restated for the same reason (entry of
  2026-10-22), changes no landed theorem's statement, and costs two
  rules. Reversing costs restoring the two rules and their uses in
  `Fundamental.v`, `Presupposition.v` and `Examples.v`; it stops being
  cheap once (u4d1b2) builds its induction on them. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-23: owner decision, relayed by another session. Rule 1 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone" now allows an experiment at most six batches, for future
  experiments. The experiment "Injectivity under a cubical universe"
  is revived, overturning the decision of 2026-10-22 that stopped it,
  with six batches counted from its revival on 2026-10-23, enough for
  (u4b) to (u4d) and an updated note; it is taken under
  selecting-work item 2.
- 2026-10-23: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the design question of 2026-10-23 for C2's Dec part
  (d3f4d2b2b). Options: (a) prove the premises of `cper_contr_extend`
  at the fiber of `f⟨r'/z⟩` over `b'` in `NbeKanIcom.v`, from a
  two-sided `cteq` of fibers and of `contractible`; (b) take them as
  hypotheses of `cper_icom`. Chosen: (b), with the fiber's lines and
  contraction at every stage after one where `α⟨r'/z⟩` holds, in the
  nested form `cper_contr_extend` reads, and also the Kan predicate of
  the constant line at `B⟨r'/z⟩` (`cper_wglue`'s `K0` and `K`), all for
  (d3f5) to read from the semantic rules of Σ, Π and path types and
  from `ckan_line`. Why: (a) restates at one pair of environments what
  the semantic rules give. Reversing it costs proving those premises
  in `NbeKanIcom.v` and dropping them from `cper_icom`'s callers; it
  stops being cheap once (d3f4d3) and (d3f5) build on `cper_icom`'s
  hypotheses. Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-10-23: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the design question above, found building C2's Dec part
  (d3f5d). Chosen: (a), as `NbeKanValid.v`'s `ckv`: the right side read
  by `ty_head_at φ`, a left Glue type that `φ` puts on its cofibration
  valid as its `T`, two off it valid by their cofibrations
  interderivable under `φ`, `T` under `a :: φ`, `B` under `φ` and the
  equivalences equal under `a :: φ` at every substitution of
  dimensions. Why: (b) would get the family of Π or Σ valid in the
  context extended by its domain from the semantic equality of the Π
  or Σ types, which relates `B[u/x]` under `ρ` to `B` under `u` consed
  to `ρ`, the substitution lemma of evaluation that the semantic
  judgments avoid (NbeSubst.v); (a) keeps the components structural,
  and its laws in `φ` came at C1c's size, the validity of a pair
  depending on its right side only through its head and its semantic
  equality. Its known costs are later: `TE_split` in the fundamental
  lemma, where the head under `a :: φ` may differ from that under `φ`,
  and closure under substitutions of dimensions, where an off pair
  becomes an on pair (`ckv_le`, `ckv_glue_on_r`). Reversing it costs
  `NbeKanValid.v` and the parts built on it; it stops being cheap once
  (d3f5f), the predicate at every valid line, builds on it. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-10-22: decision for C2's Dec part (d3f4d1). Where a Glue line's
  cofibration holds at a point, `cteq` reads the right side by its
  head, so a right Glue type off its cofibration there could be
  related to the left `T`, and the two `unglue`s are then not read by
  the same clause. Options: (a) take the agreement of the two
  cofibrations at each point of the line as a hypothesis, beside the
  equivalences' relation at `equiv T B` (finding above), for (d3f5) to
  supply with it; (b) derive it from `cteq` by cases on the right
  side's head. Chosen: (a), since (d3f5) must supply the equivalences'
  relation at the same points and (b) needs a case analysis that (a)
  defers. Reversing it costs the hypothesis's uses in
  `NbeKanGlueUng.v` and the parts after it; cheap until (d4) builds on
  (d3f5). Decided under the reversible-decision rule; the owner may
  overturn it.
- 2026-10-22: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on how C2's readback writes a Glue type's cofibration,
  found planning part (d3d3) of C2's Dec: `cteq` relates Glue closures
  whose cofibrations hold at the same later stages, which `TE_glue`
  needs since it relates cofibrations that entail each other, so
  readback writing `csubst δ a` as it is makes `crb_at` false at Glue
  types, and the neutral `unglue` would differ between related sides.
  Options: (i) write the cofibration by its faces, `disj (faces a)`
  (`Abstraction.v`'s `ccanon`), CartesianInterval's canonical form up to
  entailment, in readback of `glue` and of Glue types and in the
  neutral `unglue`, as C1c's stuck composition writes its cofibration;
  (ii) keep the cofibrations and compare readbacks by a relation up to
  entailment, which changes the statements of reflection and readback
  (`NbeGlue.v`) to neutrals and normal forms up to that relation.
  Chosen: (i), C1c's precedent, which changed two lines of `Domain.v`
  and `Evaluation.v`, two examples, and no proof. Soundness (d6) then
  relates `glue a` to `glue (ccanon a)` by `faces_sound` and
  `faces_cover`. Reversing costs `NbeGlueGlue.v`'s `ccanon_agree` and
  the parts that rest on readback at Glue types, cheaply until (d4).
  Decided under the reversible-decision rule; the owner may overturn
  it.
- 2026-10-22: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the design question for C4's Norm part (n3b), found
  planning it: C3's computability recurs on the syntax of the type, and
  C4's `TEl a` has none to recur on, since its terms are those of the
  type the code `a` decodes to, which judgmental equality alone fixes;
  a relation in D3's shape needs each type to have one head. Options:
  (i) heads of `TEl a` by weak-head reduction of codes, which needs
  typed endpoint steps for a neutral line of codes, unique only up to
  equality, or Sterling and Angiuli's stabilized neutrals (arXiv
  2101.11479v2), changing (n3a)'s neutral forms; (ii) heads by
  judgmental equality, with the no-confusion and injectivity of type
  formers from a model; (iii) McTT's route, normalization by
  evaluation into a domain where a code's reading is its decoding, with
  soundness by gluing. Chosen: (iii). The experiment "Injectivity under
  a cubical universe" (`docs/experiments/cubical-universe-injectivity.md`)
  built that domain and its completeness model for C4-SNe with no
  argument over codes, and found it favours (ii) and (iii) over (i);
  (ii) needs the injectivity that only the soundness half of such a
  model would give, and then open computability besides, while (iii)
  gets normalization from that half directly, and C4's Dec with it;
  C2's Dec is building the same model with Glue types, which C4 has,
  so C4's parts restate C2's. Untested: that gluing needs no inversion
  of type equality at `TEl`, the experiment's open half. Reversing
  costs nothing until (n3b) lands, as (n3a)'s files stay under every
  option; once (n3d) builds on the domain, it costs C4's model. Decided
  under the reversible-decision rule; the owner may overturn it.
- 2026-10-22: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the clauses of Glue types in C2's completeness model
  (`CartesianGlue/NbePer.v`, part (d3a) of C2's Dec). Options for the
  equality of closures `cteq`, whose recursion is on the left type
  while a Glue type whose cofibration holds is its `T`: (i) compare
  the left type with the head of the right one (`ty_head`, which strips
  such Glue types), keeping C1c's structural recursion; (ii) recursion
  on the sum of the types' sizes, with Equations. Chosen: (i), the
  smaller change to C1c's definitions; the laws then go through the
  lemmas `cper_head`, `cteq_head_l` and `cteq_head_r`. Off its
  cofibration a Glue type relates two computations by their `unglue`s
  at `B` and at `T` from the later stages where the cofibration holds.
  Two such closures are equal when the cofibrations hold at the same
  later stages, `B` and `T` are equal, the equivalences' functions send
  related arguments to related results, and the two `unglue`s
  interchange on related computations; the last is asked as a
  hypothesis, at the closure and at its shifts, since the gluing law
  that would give it (C1c's `NbeReify.v`) comes after the laws, and the
  fundamental lemma of `TE_glue` will prove it by that gluing. Tested by
  the PER laws (d3b), the first proofs over these clauses: their Glue
  case proves each interchange conjunct of the new closure from the
  given ones by lemmas over any partial equivalences (`NbeClaws.v`'s
  `ich`), at the closure and at its shifts. Reversing costs
  `NbePer.v`'s Glue clauses and what (d3b) builds on them, cheaply
  until (d3c). Decided under the reversible-decision rule; the owner
  may overturn it.
- 2026-10-22: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on Kan composition at Glue types in C2's evaluation, found
  planning part (d3f2) of C2's Dec. The Kan predicate, after C1c's
  `NbeKan.v`, relates a composition in a line `A` to one in any line
  `A'` that `cteq` relates to it, and C2's `cteq` reads `A'` by its
  head (`ty_head`), so `A'` may be a Glue type whose cofibration holds
  along the whole line. Evaluated as `com_glue`, its composition is
  related to the composition in its `T` only through Kan composition at
  the fiber types of `T` and `B` (C2's `OpenFiber.v`), and `B` may be
  larger than `A`, so the predicate at `bool` would rest on the
  predicate at every type. Options: (a) evaluate composition at a Glue
  type as composition at its `T` at the stages where its cofibration
  holds along the line (`call c`), as `tsplit` is evaluated stage by
  stage, and as `com_glue` elsewhere, which `E_com` with `TE_glue_face`
  justifies in the soundness half, so that the Kan predicate keeps
  C1c's statements and the comparison of `com_glue` with `T`'s
  composition is needed only in the rule `E_com_glue`, once the
  predicate holds at every type; (b) keep evaluation, and prove the
  predicate by induction on the larger of the sizes of the two lines,
  restating every case of C1c's `NbeKan*.v` over pairs of lines.
  Chosen: (a), since it keeps C1c's files and their statements, and
  in Sterling and Angiuli's signature a Glue type is its `T` under its
  cofibration and the Kan operations are operations on types, so a
  line of Glue types whose cofibration holds all along composes as its
  line of `T`s (arXiv 2101.11479v2, Fig. 2, p. 4). Cost of reversing:
  the composition case of C2's `Evaluation.v` and of its laws
  (`Fuel.v`, `EvalRen.v`, `EvalStage.v`, `EvalStageExt.v`,
  `EvalSimilar.v`, one case each), `NbeKan.v`'s `ckan_at_glue_r` and
  `NbeKanBool.v`'s induction, and the statements of (d3f2c) to (d3f5);
  cheap until (d4), the fundamental lemma, builds on it. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-22: decision under the same rule, on the design question for
  C2's Cons part (c3d) (entry of that date above). Options: (i)
  Huber's computability, every clause Kripke; (ii) consistency from
  the completeness model of C2's Dec, as the experiment "Consistency
  from Dec, on C1c" did in three lines. Chosen: (ii), the route with
  evidence on a system where both proofs exist; (i) has none here.
  So C2's Cons waits on the completeness half of C2's Dec, and gives
  consistency, not canonicity. Reversing costs nothing until Cons is
  proved by (ii); C3's Cons would follow the same route. Decided under
  the reversible-decision rule; the owner may overturn it.
- 2026-10-22: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"), on the design question for C2's Dec (entry of that date
  above). Options: (a) compare Glue types by their cofibration and
  base and, at each face of the cofibration that C1a's unification
  solves, by the instances of `T` and `f`, and `glue a t b` by its
  base and the instances of `t`, with readback sound only up to those
  parts; (b) systems in types. Chosen: (a). Option (b) changes C2's
  syntax and the statement of every present cell of C2, which rule 4
  leaves to the owner; (a) follows Sterling and Angiuli, whose normal
  forms of Glue types are partial, defined on the cofibration (arXiv
  2101.11479v2, Fig. 7, p. 9, as C2's NormalForms.v cites), and C1c's
  FaceDecision.v already decides equality under a cofibration by the
  instances at its faces, each under no hypotheses; a face's instance
  of `T` is smaller than the Glue type in `ty_size`, so the comparison
  can recur on it. Reversing costs the Glue cases of C2's Dec, cheaply
  until its soundness half builds on the comparison. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-22: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"). Rule 1's budget of three batches came after the experiment
  "Injectivity under a cubical universe" had landed four, (u1) to
  (u4a). Options: count those batches and stop it now, or count from
  the rule and allow three more. Chosen: count them, and stop it as
  inconclusive (`docs/experiments/cubical-universe-injectivity.md`),
  since the rule reads plainly and the remaining parts are long work.
  Reversing costs nothing but selecting (u4b) to (u4d) again, whose
  design is in the note and in `Fuel.v`'s header, until other work
  builds on the note's verdict. Decided under the reversible-decision
  rule; the owner may overturn it. Overturned by the owner 2026-10-23
  (entry of that date below).
- 2026-10-22: decision under the reversible-decision rule (rule 3 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone"): where the parts (s1) to (s4) above rank. Options: before
  the startable cells of section 7 (C2's Dec, by the decision below),
  or as the ladder's deduplication ranks (owner decision of
  2026-10-19: when no higher item of `selecting-work.md` can be
  started). Chosen: as the ladder's deduplication, since they fill no
  cell and the owner ranked that work so; a review of section 7 may
  still record a copy as a coherence defect, which ranks first.
  Reversing costs only the order of batches. Decided under the
  reversible-decision rule; the owner may overturn it.
- 2026-10-22: owner request (passed on by another session working
  for the owner): typed certificates for the system map's columns,
  starting with Dec. The owner's words, in order: "In loquat I am
  wondering if there should be some sort of a certificate showing that
  a particular theory is decidable, like a record type or type class.
  Can you help me think about this?"; "Before we do that, can you
  consider how this applies to the other columns in the table as
  well? What should the bundle look like? Will it be useful even when
  all columns of the table aren't filled in?"; "Can you please
  investigate and try to pin down the scope before we hand off". The
  scope that session proposed, not the owner's words: Dec first,
  recorded as a coherence defect in the map, with its `check_map.py`
  rule; later, Cons as two parameterized definitions (consistency,
  canonicity) and Norm as "closed terms halt" and "equal to a normal
  form", with named variants, D3 and D5 instantiating `LibLogRel`'s
  normalisation classes; out of scope: Safe, Stab and Bound (their
  cells fit no common shape: Stab about 7 of 24, Safe about 7 of 23,
  Bound none of 7), a signature record per system, an all-columns
  bundle with optional fields (an absent field certifies nothing),
  and type classes for the new certificates. The Dec defect was fixed
  on 2026-10-22, with its `check_map.py` rule. Left: the Cons and Norm
  certificates.
- 2026-10-20: D4's Cons is blocked on an owner decision. D3's
  consistency is about the empty context, and D4's judgments hold in a
  context of univalence and resizing, so consistency there needs a
  model in which both hold (cubical or simplicial sets, or a
  translation into the cubical branch once C2 has univalence as a
  theorem); none is formalized here, and choosing the route is the
  owner's. Owner decision of 2026-10-20 (relayed by another session):
  D4's Cons waits, with no model route chosen, and D5's Cons waits for
  the same reason once D5's other cells are done. Neither is selected,
  and no batch builds toward a model of univalence or resizing until
  the owner chooses one.
- 2026-10-20: owner request (passed on by another session working
  for the owner): D4 and D5 come before the cubical branch, in map
  order. Section 7 starts only when every started row before it, D4
  and D5 included, is finished or blocked (`selecting-work.md`, items
  4 and 5). A D4 or D5 cell that needs a decision that rule 4 of
  "Evidence first, and decide what can be undone"
  (`selecting-work.md`, owner decision of 2026-10-22) reserves to the
  owner, and that the owner has not made, is blocked, and gets a dated
  line here rather than a choice made for the owner.
- 2026-10-19: owner decision (passed on by another session working
  for the owner): Loquat supports homotopy type theory, with univalence
  that computes and higher inductive types, through a cubical branch,
  section 7 of the map (rows C1 to C4, Cartesian cubical type theory),
  beside the axiomatic route of D4 and D5, which stays. The branch does
  not depend on D3. The owner set no priority for it: a clause placing
  it after D3's startable cells came from the relaying session, not
  the owner, and on 2026-10-20 the owner placed D4 and D5 before the
  branch (line of that date).
- 2026-10-19: owner decision (passed on in the same way): deduplicating
  `MLTT`, `MLTTSigmaId` and `MLTTSigmaId_WeakJ` is startable work,
  though it fills no cell of the map. Planning takes it when no higher
  item in `selecting-work.md` can be started, and does not stop with
  "no gap" while it remains. It goes in batches, each moving one group
  of files whose statements hold unchanged in each system into a
  library (a directory under `theories/` prefixed `Lib`) and switching the systems to import
  them. Each batch keeps `make verify` green and every audit theorem
  closed, and changes no headline statement.
- 2026-10-19: owner decision (passed on by another session working
  for the owner), settling the decision on D3's relation of the same
  day and the experiment's open choice: D3 takes the McTT route. The
  requirement "predicative, with an unbounded hierarchy" is about D3,
  the object theory, which has a universe `U j` for every `j` and no
  impredicative sort. The Rocq proof may use `Prop`'s impredicativity,
  as McTT's PER model does (`per_univ_elem` by well-founded recursion
  on the level, quantifying over relations inside `Prop`). D3's Stab
  under substitution, Safe, Norm, Cons and Dec are startable, and rank
  above the deduplication below, which stays the work planning takes
  when nothing higher can start. McTT is MIT (licensing table); its
  files are adapted from commit `2643df3`.
