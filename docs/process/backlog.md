# Backlog

Dated lines for work that is blocked or stuck, and for decisions the
map leaves open. Remove a line when the work it names lands. A line
says what is blocked or left to do, not what has been done: `git log`
records progress, so a batch does not restate it here (owner request
of 2026-10-20).

- 2026-10-20: owner request (passed on by another session working
  for the owner): D4 and D5 come before the cubical branch, in map
  order. Section 7 starts only when every started row before it, D4
  and D5 included, is finished or blocked (`selecting-work.md`, items
  4 and 5). A D4 or D5 cell that needs a decision the owner has not
  made is blocked, and gets a dated line here rather than a choice made
  for the owner.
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
- 2026-10-21: owner decision (passed on by another session working
  for the owner), settling the NumFuzz line of 2026-10-20: NumFuzz's
  Dec annotates injections and binders, as `lam` already is, and
  decides with strict lower bounds, for a checker sound and complete
  for the annotated typing. Why: without annotations a complete checker
  for `NumFuzz/Typing.v` needs each injection's other summand and the
  types of let-bound and case-bound variables, whose least grades are
  not complete, and the `s > 0` premises of Let and Case leave
  sensitivities with an infimum that no derivation attains; the paper
  proves only its algorithm's soundness (arXiv 2405.04612v2, Theorem
  6.3, p. 27). The cell is no longer blocked and is ranked by map
  order.
- 2026-10-19: owner decision (passed on by another session working
  for the owner), settling the two NumFuzz lines of 2026-10-18: do not
  use Flocq. The NumFuzz row is unblocked and builds its own model of
  rounding, abstractly: the reals, or whatever ordered field the
  soundness argument needs, and a rounding function with its
  relative-error bound are hypotheses or section variables, so the
  headline theorems stay closed under the global context (Stdlib's
  `Reals` carries axioms and would fail the assumptions check). The
  paper is Kellison and Hsu, "Numerical Fuzz: a type system for
  rounding error analysis" (arXiv 2405.04612, 2024; the venue, PLDI
  2024, is as relayed and not yet checked here). Before planning the
  row, read the paper to confirm that its soundness argument needs only
  a rounding function with a relative-error bound and not IEEE
  arithmetic, and split the row into sub-nodes if needed. A concrete
  model of the hypotheses, such as fixed-precision rounding, can come
  later as its own row. Read on 2026-10-20 (arXiv 2405.04612v2, §4,
  pp. 12-22): no IEEE arithmetic is needed, and the row is not split.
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
- 2026-10-19: owner decision (passed on in the same way): deduplicating
  `MLTT`, `MLTTSigmaId` and `MLTTSigmaId_WeakJ` is startable work,
  though it fills no cell of the map. Planning takes it when no higher
  item in `selecting-work.md` can be started, and does not stop with
  "no gap" while it remains. It goes in batches, each moving one group
  of files whose statements hold unchanged in each system into a
  library (a directory under `theories/` prefixed `Lib`) and switching the systems to import
  them. Each batch keeps `make verify` green and every audit theorem
  closed, and changes no headline statement.
- 2026-10-19: deduplication of the ladder into `LibLogRel` (owner
  decision above). The groups already moved are in
  `git log -- theories/LibLogRel`, whose commits say what each moved
  and how. What remains: what is left of `AutoSubst/Extra.v`,
  `Syntax/WeakeningLemmas.v` and `WeakeningSimpl.v` mentions term
  constructors or AutoSubst tactics, and the files after them need the
  typing judgments made generic over the terms. The copies left to
  remove are the groups of `scripts/duplicate-exceptions.txt` that the
  merge line of 2026-10-20 names.
- 2026-10-19: owner decision (passed on by another session working
  for the owner): Loquat supports homotopy type theory, with univalence
  that computes and higher inductive types, through a cubical branch,
  section 7 of the map (rows C1 to C4, Cartesian cubical type theory),
  beside the axiomatic route of D4 and D5, which stays. The branch does
  not depend on D3. The owner set no priority for it: a clause placing
  it after D3's startable cells came from the relaying session, not
  the owner, and on 2026-10-20 the owner placed D4 and D5 before the
  branch (line of that date).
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
  `GenericDerived.v`) restates what D2 now takes from `LibLogRel`: its
  property classes are not split into the library's base classes and
  their Σ and Id parts, `GenericDeterminism.v` restates the twelve
  lemmas of `LibLogRel/GenericDeterminism.v`, `GenericConsequences.v`
  ten of `RedTypeProperties.v` and `RedTermBaseProperties.v`, and
  `GenericDerived.v` eight of `SigIdGenericDerived.v`. Extending the
  deduplication to D3 takes several batches, starting with the classes;
  by the owner decision of 2026-10-19 it ranks below D3's startable
  cells, so the review records it here rather than as a coherence
  defect.
- 2026-10-20: the review of D4 found that D5's `Axioms.v`,
  `AxiomsTyping.v` and `AxiomsWeakening.v` are D4's `Axioms.v`,
  `AxiomsTyping.v` and `Weakening.v` with only their headers, imports
  and the names `D4Context` and `D5Context` changed, as D5's
  `DecidabilityAxioms.v` is D4's `Decidability.v` with its names
  prefixed `d5_` rather than `d4_`. A shared copy, in
  `LibLogRel` generic over the terms, needs term formers for levelled
  universes and decoding, which `LibLogRel/TermFormers.v` lacks, laws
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
  with D2-W (top level, `Algorithmic/`, `AutoSubst/`, `Checker/`,
  `Fundamental/`, `LogicalRelation/`, `LogicalRelation/Introductions/`,
  `Syntax/`, `TypingProperties/`, `Validity/`,
  `Validity/Introductions/`); D1 with D3 and with D5 (top level,
  `AutoSubst/`, `Syntax/`, `TypingProperties/`); D2 with D2-W (top
  level, `Algorithmic/`, `AutoSubst/`, `Checker/`, `Fundamental/`,
  `LogicalRelation/` and its `Definition/` and `Introductions/`,
  `Syntax/`, `TypingProperties/`, `Validity/Introductions/`); D2 with D3
  and with D5 (`Syntax/`); D3 with D5 (top level, `Algorithmic/`,
  `AutoSubst/`, `Checker/`, `Fundamental/`, `LogicalRelation/` and its
  `Definition/` and `Introductions/`, `Syntax/`, `TypingProperties/`,
  `Validity/` and its `Introductions/`); D4 with D5 (`AxiomsTyping.v`). The syntax groups
  come first, since every other group reaches the terms through
  `Syntax/All`.
- 2026-10-21: tool defect. Rendering a PDF page with the editor's file
  reader fails, since `pdftoppm` is not installed on this machine, and
  `pdftotext` is missing too; a session renders pages with Python's
  `pypdfium2` (through `uv run --with pypdfium2`) until poppler is
  installed.
- 2026-10-21: tool pitfall. On this machine the shell's `grep` wraps
  ugrep, and `grep -rn NAME --include=*.v .` run from `theories/`
  missed three of six files using a lemma about to be deleted; the
  build found them. Before deleting or renaming a declaration, list
  its uses with `git grep -lw NAME -- theories audit`.
- 2026-10-21: proof pitfall. A C1a file that C1b's or C1c's files
  export (`Instances.v`, `Unifiers.v`) must `Import`, not `Export`,
  C1a's `Stability`, `Decision` or `Semantics`, and be exported after
  the system's own modules: re-exported, C1a's `Entailment.E_refl`
  shadows the system's `E_refl`, and `Semantics.sat` the satisfaction
  of `Instances.sat`, and every later proof that names them breaks.
- 2026-10-21: proof pitfall, in C1c's `Fuel.v`. `erewrite (L _ _ E)`
  whose placeholders are proofs leaves them shelved, and the bullets
  after it then miscount; write `unshelve erewrite`, whose shelved
  goals come first. And `apply L, H` fails when `L`'s premise is a
  definition that unfolds to a `forall` (`seq`, `env_le`): Rocq tries
  to unify `H`'s conclusion with the unfolded body; write
  `apply L; exact H`.
- 2026-10-21: proof pitfall, in C1c's `EvalSimilar.v` and
  `Computations.v`. `simpl` unfolds a relation defined by `Fixpoint`
  on its first reading (`rsim`, `rle`) once that reading is a
  constructor, so `apply rsim_refl` then fails on the equation left;
  a local `first [apply rsim_refl | reflexivity]` covers both. In
  `t1; t2; [a | b]` the selector counts every goal that `t1; t2`
  leaves, not those of `t2` on one goal; parenthesize `(t2; [a | b])`.
  And `ltac:(lia)` as an argument runs before the placeholders around it
  are unified, so give the bound it proves explicitly.
- 2026-10-21: proof pitfall, in C1c's `NbePer.v`. `apply H, P` where
  `H` concludes a conjunction (as `claws`, an iff and two laws) tries
  each conjunct in turn and may take one whose conclusion unifies but
  whose premise is not `P`; the error then names the later step. Name
  the conjunct: `apply (proj1 (H x)), P`.
- 2026-10-21: proof pitfall, in C1c's `NbeSemForm.v`. `apply IH`
  fails to unify a goal `cenv_per Γ δ (ctl (cenv_shift τ ρ)) …` with
  the conclusion `cenv_per Γ δ (cenv_shift τ (ctl ρ)) …`, though the
  two are convertible through the `Fixpoint`; `exact (IH _ _ G H)`
  succeeds. And a lemma name already used in another file of the
  system (`sat_cbot`, in `ModelReduction.v`) fails `make verify`'s
  standards check; grep the system's directory before naming.
- 2026-10-21: proof pitfall, in C1c's `NbeNeIf.v` and
  `NbeSemIfStage.v`. `vshift τ v σ` is `v (dcomp σ τ)`, so an
  eliminator evaluated at the stage `σ` reads its scrutinee at
  `dcomp dvar σ`, not at `σ`; compare readings at pointwise equal
  stages by `rrel_req` on a regular computation, not by `rle`. And
  `repeat split` on a goal with `cereg` conjuncts splits them down to
  `cmono` goals; split explicitly.
- 2026-10-21: C1c's Dec goes through a redesign of the completeness
  relations of `NbePer.v` (owner decision of 2026-10-21, passed on by
  another session working for the owner). Landed: (r1), (r2), and
  (r3a): `NbeGlue.v` states reflection (`crefl_at`), a one-sided
  gluing law (`cglue_at`), readback (`crb_at`) and eventual
  definedness (`cdef_at`) at one type, with the cases at bool;
  `NbeGlueSigma.v` has the cases at Σ, (r3b) `NbeGluePi.v` those at
  Π, (r3c) `NbeNePath.v` and `NbeGluePath.v` those at paths (the
  endpoints by the gluing law at the component, the line by
  reflection or gluing at the component), and (r3d) `NbeReify.v` all
  four at every type, by induction on the type, and type readback;
  (r4) `NbeSemJudg.v` the semantic judgments under cofibration
  hypotheses, the environment of a context, and completeness from
  semantic equality; (r5a) `NbeSemForm.v` the rules of contexts, of
  `bool`'s formation and constants, of Π and Σ formation, and of
  absurd and split hypotheses; (r5b) `NbeSim.v` the invariance of
  `cper` and `cteq` under similarity of closures and computations, with
  witnesses fuel by fuel, and `NbeSemVar.v` the rule of variables;
  (r5c) `NbeSubst.v` related pairs of substitutions and environments,
  and the judgments of `NbeSemJudg.v` closed under substitution, with
  `NbeSemForm.v` and `NbeSemVar.v` under them; (r5d-0) `cper` at
  `bool` asks each side to be stable (`cstable` of `NbePer.v`: a
  computation reading `true` or `false` at a stage reads it at every
  later stage), and reflection asks its neutrals to be neither, with
  the cases at `bool` moved to `NbeGlueBool.v`; (r5d-0b) it asks too
  that each side read only normal forms (`cbool`), since `vif` reads a
  closure, pair or path as `abort` but the normal form `abort` as a
  neutral `if`, and related scrutinees must give the same neutral;
  (r5d-1) `NbeNeIf.v` the readings of an evaluated `if`, and
  `NbeSemMotive.v`, `NbeSemIfStage.v` and `NbeSemIf.v` the rules
  `E_if`, `E_if_true` and `E_if_false` (the computation rules by
  `ccof`, since a constant scrutinee makes the fuel uniform in the
  stage). Left to do: the rest of
  the fundamental lemma by groups of rules, (r6) Π, (r7) Σ,
  (r8) paths, (r9) the other cofibration rules, coercion and
  composition; then (r10) soundness and the decision. Why closed under
  substitution: relating evaluation of a substituted term to
  evaluation under the evaluated substitution looks hard with fuel (a
  closure built at fuel `m` holds the substitution's values at `m`,
  while the substituted closure evaluates them later with other fuel),
  and closed judgments avoid it: the motive premise of `if` relates
  `C[up σ]` under `b :: ρ` to `C[u[σ] · σ]` under `ρ`, and the body
  premise of β `t[up σ]` to `t[u[σ] · σ]` likewise. A rule whose
  premise is under a binder of a dimension (paths, coercion,
  composition) needs `dlift` of related substitutions, by
  `EvalSimilar.v`'s `eval_dsubst_sim` and `NbeSim.v`, as `csub_per_wk`
  does for `up`. Why stable: at a stage where the scrutinee of `if`
  reads `true`, the result must be related from that stage on (the
  second case of reflection), which asks the scrutinee to read `true`
  at every later stage, and readings at different stages are otherwise
  unrelated; a neutral may still become canonical later. How (r5d-1)
  went: by `crefl` at `C[u·τ]`; at a stage where the scrutinee reads
  `true`, relate each side to the branch by `cglue` (the fuel at which
  `if` reads the branch varies with the stage, so `ccof`, uniform in
  the stage, does not apply), then the branches by their premise; at a
  neutral scrutinee, `cneu` at `C[up τ]` under the scrutinee consed to
  the shifted environment, with the readbacks of the motive and the
  branches made equal by `crbty_rel` and `crb_rel`. Why
  definedness: the gluing law at Σ must tell a neutral pair from the
  other readings of a related computation, which needs a fuel at which
  it is defined; whether a computation is ever defined is not
  decidable. Why one-sided: a neutral path's endpoint is read at the
  neutral's own closure, stage by stage, and only a fixed related side
  keeps the second projection's family coherent across stages.