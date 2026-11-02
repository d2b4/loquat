# Backlog

Dated lines for open work: work that is blocked, open questions, and
checks still to make, including work that fills no cell of the map
(the deduplication, and copies a review recorded here). A line says
what is blocked or left to do, not what has been done; remove it when
the work it names lands or its question is answered. Not here:

- landed work, which `git log` records (owner request of 2026-10-20);
- decisions, made under rule 3 of `selecting-work.md`'s "Evidence
  first, and decide what can be undone" or relayed from the owner,
  which go in [decisions.md](decisions.md); a decision still waiting
  on the owner leaves one line here, pointing to its entry (owner
  decision of 2026-10-23);
- plans with more than a few parts, which live in their own files
  under [`../plans/`](../plans/) or, for an experiment, in its file
  under [`../experiments/`](../experiments/), with one line here
  pointing to each; a plan's file is deleted in the batch that lands
  its last part (owner decision of 2026-10-23);
- pitfalls met in proofs or tools, which go in
  [pitfalls.md](pitfalls.md) (owner decision of 2026-10-21).

- 2026-10-20: D4's Cons, and D5's once D5's other cells are done, are
  blocked on the owner's choice of a model in which univalence and
  resizing hold (owner decision of 2026-10-20, in
  [decisions.md](decisions.md)).
- 2026-10-19: check the venue of Kellison and Hsu, "Numerical Fuzz: a
  type system for rounding error analysis" (arXiv 2405.04612), which
  NumFuzz follows: PLDI 2024 is as relayed by the owner and not yet
  checked here.
- 2026-10-19: deduplication of the ladder into `LibLogRel` (owner
  decision of 2026-10-19, in [decisions.md](decisions.md)). The groups
  already moved are in `git log -- theories/LibLogRel`, whose commits
  say what each moved and how. What remains: what is left of
  `AutoSubst/Extra.v`, `Syntax/WeakeningLemmas.v` and
  `WeakeningSimpl.v` mentions term constructors or AutoSubst tactics,
  and the files after them need the typing judgments made generic over
  the terms. The copies left to
  remove are the groups of `scripts/duplicate-exceptions.txt` that the
  merge line of 2026-10-20 names.
- 2026-10-19: candidate work from the owner's theorem-prover research
  (2026-08-14 to 2026-10-18), not ordered. Its recommended goal is to
  machine-check UniMath's foundations against an explicitly stated,
  consistent type theory: (1) state the theory; (2) make UniMath check
  in Rocq with universe checking on; (3) export the kernel terms and
  check them with an independent checker for the stated theory; (4)
  optionally verify that checker. D1 to D5 are stage 1 and the
  metatheory behind stage 4. The lines below cover what the map does
  not yet hold; D3's cells and the deduplication come first.
  - Global definitions that unfold: a variant of D2 with a signature of
    global constants and δ-unfolding, with its Stab, Norm and Dec. A
    checker for UniMath-style developments needs them; McTT's upstream
    has Σ and identity types but no unfolding definitions.
  - Russell surface over a Tarski core: a variant of D3 with cumulative
    Russell universes, and a translation into D3 that inserts `El` and
    lifts, with a conservativity statement, as a `<Source>_to_<Target>`
    directory. Rocq, and so UniMath, uses Russell universes with
    cumulativity. Read first the admissibility results of Sterbac and
    Sterling, "Fuss-free cumulative universes: theory and practice"
    (arXiv 2607.11329, 2026), and its predecessor by Bezem and others,
    which reduce cumulativity to lifts with naturality laws. It bears
    on D3's predicative, unbounded hierarchy.
  - Type-in-type is inconsistent: a variant with `U : U` and a
    mechanized Hurkens or Girard paradox proving the empty type, as a
    negative result beside D3's Cons; a checker must reject UniMath's
    `GirardsParadox.v`.
  - An extracted checker: extract D2's decision procedures, and later
    D5's, with Rocq extraction, run them on example terms, large ones
    included, and record running times, to tell whether the
    logical-relation route scales to UniMath-size terms.
  - Universe polymorphism and level inference, later: a variant with
    level variables and constraints, and a checked constraint solver.
    References: Felicissimo and Blanqui, Predicativize (LMCS 20(3),
    2024), and the loop-checking proofs of MetaRocq pull request #704,
    to read, not to build.
  - Resizing as rules, open research only: Voevodsky's resizing rules
    have no known model or normalization proof, so this is a
    long-horizon line naming an open problem, not ordinary work. D4
    keeps resizing as context variables.
  - Bean (Kellison, Zielinski, Bindel and Hsu, PACMPL 9(PLDI), 2025), a
    graded type system for backward error with no mechanized soundness
    proof found: a candidate row beside NumFuzz, after the license gate.
- 2026-10-20: the review of D3 found that D3's generic interface
  (`MLTTUniverses/GenericTypingProperties.v`, `GenericTypingBundle.v`,
  `GenericConsequences.v`, `GenericDeterminism.v` and
  `GenericDerived.v`), and D5's copy of it, restates what D2 now takes
  from `LibLogRel`. Left: its classes of type formation and type
  conversion are not split onto the library's `WfTypeBaseProperties`
  and `ConvTypeBaseProperties`, which name Russell's `U`, and
  `GenericDerived.v` restates eight lemmas of `SigIdGenericDerived.v`.
  D3's cells being done, it is startable, in
  parts that each leave `make verify` green: (r4b) the library's two
  classes lose the fields that name `U` (`wft_U`, `wft_term`,
  `convty_term`, `convty_uni`) to classes of their own, as (r1) did
  for `RedTypeProperties`, and D3 and D5 take the rest; (r5) D3's and
  D5's `GenericConsequences.v` and `GenericDerived.v` reduced to what
  the library lacks.
- 2026-10-20: the review of D4 found that D5's `Axioms.v`,
  `AxiomsTyping.v` and `AxiomsWeakening.v` are D4's `Axioms.v`,
  `AxiomsTyping.v` and `Weakening.v` with only their headers, imports
  and the names `D4Context` and `D5Context` changed, as D5's
  `DecidabilityAxioms.v` is D4's `Decidability.v` with its names
  prefixed `d5_` rather than `d4_`. A shared copy, in
  `LibLogRel` generic over the terms, needs term formers for levelled
  universes and codes, which `LibLogRel/TermFormers.v` lacks, laws
  for renaming and substitution through each former, and, for the
  typing half, D3's and D5's generic interfaces split into the
  library's classes (the line above on D3's interface). It takes
  several batches and ranks below the startable cells, so the review
  records it here rather than as a coherence defect.
- 2026-10-20: the review of D5 found that, beside its generic
  interface and its axiom files (the lines above),
  `MLTTTarget/TypingProperties/WeakeningCases.v`,
  `WeakeningCasesUniv.v`, `DeclarativeBoundaries.v`,
  `Syntax/Weakening.v` and `Syntax/WeakeningSimpl.v` are D3's but for
  their headers. Their statements name D5's declarative judgments or
  term constructors, so a shared copy needs declarative typing generic
  over the terms, which no library has; the review records it here
  rather than as a coherence defect.
- 2026-10-20: check the locators that the `Source:` lines of `Cost/`
  and `AARA/` cite from memory, against the works themselves: Pierce,
  Types and Programming Languages (2002), lemma 9.3.4, theorems 9.3.5
  and 9.3.9, chapters 9, 10, 12 and 16; and add the locator read for
  Hofmann and Jost (POPL 2003), Wright and Felleisen (I&C 1994), Tait
  (JSL 1967) and Abadi, Cardelli, Curien and Lévy (JFP 1991), none of
  which could be downloaded on that date.
- 2026-10-20, owner request (relayed by another session working for the
  owner): merge the groups of `scripts/duplicate-exceptions.txt`
  restated over different terms, by making each file generic over the
  terms, as `LibLogRel`'s are, or record in the file why it cannot be.
  None fits one batch, since each needs the modules its lines name
  generic first. The groups, by pair and subdirectory: D1 with D2 and
  with D2-W (top level, `Algorithmic/`, `Checker/`, `Fundamental/`,
  `LogicalRelation/`, `LogicalRelation/Introductions/`,
  `TypingProperties/`, `Validity/`, `Validity/Introductions/`); D1
  with D3 and with D5 (top level, `TypingProperties/`); D2 with D2-W
  (top level, `Algorithmic/`, `Checker/`, `Fundamental/`,
  `LogicalRelation/` and its `Definition/` and `Introductions/`,
  `TypingProperties/`, `Validity/Introductions/`); D3 with D5 (top
  level, `Algorithmic/`, `Checker/`, `Fundamental/`,
  `LogicalRelation/` and its `Definition/` and `Introductions/`,
  `TypingProperties/`, `Validity/` and its `Introductions/`); D4 with
  D5 (`AxiomsTyping.v`). The groups of `Syntax/` and `AutoSubst/` left,
  which came first, stay, each file's header saying why (2026-10-22);
  every group left reaches the terms through `Syntax/All`.
- 2026-10-22: open question from C2's Norm: the parts of a normal Glue
  type and of a normal `glue` under the cofibration are left as given,
  since C2's types have no systems (`NormalForms.v`'s header); whether
  Norm's normal forms should show them normal is open. C2's Dec does
  not wait on it: it relates a `glue` to a normal form whose part is a
  system of normal forms of the term's instances at the faces of its
  cofibration (`NfOf.v`, since part (d6b4)), unique up to judgmental
  equality (`NfOfUnique.v`).
- 2026-10-22: the Cons and Norm certificates of the owner request of
  2026-10-22 on typed certificates for the map's columns (in
  [decisions.md](decisions.md), with the scope proposed) are left: Cons
  as two parameterized definitions (consistency, canonicity), and Norm
  as "closed terms halt" and "equal to a normal form", with named
  variants.
- 2026-10-22: C4's Norm, parts (n3d8d4b4) and (n3d8g) to (n4)
  left: plan in
  [`../plans/c4-norm.md`](../plans/c4-norm.md).
- 2026-11-01: C4's Norm, Dec and Cons, and so C5, are blocked on the
  owner's choice for Glue codes on their cofibration, which `E_com_U`
  and `E_com_tube` equate with their part's code where the readback
  reads them apart (open entry of that date in
  [decisions.md](decisions.md); recommendation: a rule
  `E_cglue_face`).
- 2026-10-22: a shared cubical library, `LibCubical` (owner request of
  that date), sized, with parts (s1) to (s4) not started: plan in
  [`../plans/lib-cubical.md`](../plans/lib-cubical.md).
- 2026-10-23: check the published version of the C6 candidate's
  reference. arXiv 1801.01568v3 has now been read at the locators the
  map and `docs/literature.md` give. Cavallo's thesis (CMU-CS-21-100)
  lists "Higher inductive types in cubical computational type theory",
  PACMPL 3, POPL 2019, 1:1–1:27, doi:10.1145/3290314, as the
  publication of its Part II. That published version is not in the
  library and is unread.
- 2026-11-01: lifting plainness in C2 by variant (a′), found sound
  ([`../experiments/plainness-soundness.md`](../experiments/plainness-soundness.md)).
  The experiment "Uniqueness of (a′)'s normal forms on C2-Plain" runs
  first (decisions.md, 2026-11-01): plan in
  [`../experiments/plainness-uniqueness.md`](../experiments/plainness-uniqueness.md).
  The clause of `com` at Glue types, the other untested half, waits on
  its outcome.
- 2026-11-01: `eqc_disj` and `face_mgu_inst` are stated in C2's
  `Representatives.v` and C3's `SysLaws.v` and now once in
  `CartesianInterval/FaceSystems.v`, which C2-Plain uses; C2's and C3's
  copies could import it instead (ranks as deduplication).
