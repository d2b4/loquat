# Backlog

Dated lines for work that is blocked or stuck, and for decisions the
map leaves open. Remove a line when the work it names lands. A line
says what is blocked or left to do, not what has been done: `git log`
records progress, so a batch does not restate it here (owner request
of 2026-10-20). Pitfalls met in proofs or tools go in
[pitfalls.md](pitfalls.md) instead (owner decision of 2026-10-21).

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
- 2026-10-19: check the venue of Kellison and Hsu, "Numerical Fuzz: a
  type system for rounding error analysis" (arXiv 2405.04612), which
  NumFuzz follows: PLDI 2024 is as relayed by the owner and not yet
  checked here.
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
- 2026-10-21: citation to correct. The headers of C1c's
  `NbeSemPi.v`, `NbeSemSigma.v`, `NbeNeIf.v`, `NbeSemIfStage.v` and
  `NbeSemIf.v`, and their rows in `docs/sources/ledger/CartesianPiSigma.md`,
  cite Abel's habilitation thesis "§4.5 (p. 47)" for semantic typing
  justifying the typing rules; the thesis's PDF (page 47 as printed)
  puts that sentence at the end of §4.4, before §4.5's heading, which
  is about candidate spaces. Check each file's use and cite §4.4, p. 47
  where it is that sentence.
- 2026-10-21: tool defect. Rendering a PDF page with the editor's file
  reader fails, since `pdftoppm` is not installed on this machine, and
  `pdftotext` is missing too; a session renders pages with Python's
  `pypdfium2` (through `uv run --with pypdfium2`) until poppler is
  installed.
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
  stage); (r6) `NbeBeta.v` and `NbeSemPi.v` the rules of Π; (r7)
  `NbeSemSigma.v` those of Σ; (r8a) `NbeSemPath.v` path formation,
  application at a dimension and the endpoint equations; (r8b)
  `NbePlam.v` and `NbeSemPathLam.v` the typing rule of `plam`, its
  congruence, path β and η; (r9a) `NbeSplit.v` and `NbeSemSplit.v`
  the rules `T_split`, `E_split_l` and `E_split_eta`; (r9b)
  `NbeSemSplit.v` `E_split_r` and `E_split`, which take the cover, the
  second branch's typing and the branches' equation where both
  cofibrations hold as premises (C1b takes `split_coh`), so (r10) must
  carry them from `T_split` through conversion; (r9c-1)
  `NbeComStage.v`, `NbeComRead.v` and `NbeComBool.v` a composition at `bool` on computations: with one
  direction and cofibration, related bases, and tubes related where
  the cofibration holds and agreeing there with the bases at the
  source, two compositions are related at `bool`; (r9c-2)
  `NbeSemComPrem.v` and `NbeSemComBool.v` the rules `T_com`, `E_com`,
  `E_com_refl` and `E_com_tube` along the line `bool`, and
  `E_com_true` and `E_com_false`, where the congruence and the
  equations take the premises of `T_com` (the left side's, for
  `E_com`) as premises, so (r10) must carry them as for splits;
  (r9c-3a) `NbeKan.v` a Kan predicate of the model on computations
  (`ckan`: congruence, `E_com_tube` and `E_com_refl` for a line, with
  the left side's agreement of tube and base as a premise), `com` at
  Π, Σ and path types cofinal with its right side, and the predicate
  at `bool`; (r9c-3b) `NbeKanPathLaws.v` and `NbeKanPath.v` the predicate at a path type
  from it at the line with its two dimensions exchanged;
  (r9c-4a) `ckan` split into `ckan_at`, one pair of lines,
  environments and stage, and the path case asks it only at the
  line's shifted environments. Why: `ckan` quantifies over every
  environment, and at Σ it cannot be proved there, since the second
  component's line `B[F/x]` under `ρ` must be read as `B` under `F`
  consed to `ρ`, the substitution lemma of evaluation the closed
  judgments avoid; Π's line `B[F/x]` is the same; (r9c-4b)
  `NbeKanFill.v` the filler at each point of the line, and
  `NbeKanSigmaLaws.v` and `NbeKanSigma.v` `ckan_at` at Σ from it at the first line, the
  filler's line and the lines `B[u/x]` for `u` related along the line,
  with the family's instance at a term related to itself (`B[u/x]`
  under `ρ` against `B` under `u` consed to `ρ`, on each side) as
  hypotheses; (r9c-5b) `ckan_at` at Π likewise, from the
  filler of the coercion of the argument, whose laws `NbeKanPiLaws.v`
  holds (r9c-5a): `com` at Π applied to an argument is the body of
  `com_pi` under it (`cper_l_app_com_pi`, `cper_r_app_com_pi`), the
  domain and family of the line at a renaming and stage
  (`cteq_pi_line_dom`, `cteq_pi_line_fam`), and the coercion's filler
  (`fill_coe_kan`); (r9c-5b-1) `NbeKanPiBody.v` the body's premises
  (its line `B[F/x]`, the base applied to the coercion of the argument
  and the tube to the filler, and their agreement), its conclusions
  from the predicate at `B[F/x]`, and the body related at the family
  (`pi_body`); (r9c-5b-2) `NbeKanPi.v` the conclusions read back at
  the argument, and `ckan_at_pi`, from the predicate at the domain
  weakened past an argument and at the lines `B[u/x]`, with the
  family's instance, at every argument related at the domain. Left
  to do: the rest of the fundamental lemma by groups of rules, (r9c)
  composition, as (r9c-6) every type, by induction on the size of the line at
  judgment level: for a line valid in a context `Δ` and substitutions
  related at `Δ` at every point of the line (they may vary along it,
  as `F` consed to `τ` does), `ckan_at` holds, the family's instance
  coming from its validity by `csem_motive`; then the
  rules at every type and `E_com_pi`, `E_com_sigma`, `E_com_path`,
  which replace `NbeSemComBool.v`'s rules at `bool`; `NbeKanLine.v`
  (r9c-6a to c, 2026-10-22) states it as `ckan_line`, takes the line's
  validity at every substitution of dimensions (`ckv`, since the
  semantic judgments are not closed under them), and proves its cases
  at `bool`, path types and Σ (the family's instance by
  `csem_motive`); `NbeKanLinePi.v` (r9c-6d, 2026-10-22) its case at Π;
  `NbeKanLineAll.v` (r9c-6e, 2026-10-22) every pair with `ckv`, by
  induction on the size of the line, the right family's validity by
  context conversion (`csem_ty_ctx_conv`); (r9c-7, 2026-10-22)
  `NbeSemCom.v` the rules `T_com`, `E_com`, `E_com_refl` and
  `E_com_tube` at every line, the line with `ckv` as a premise, which
  (r10) must supply from typing at every substitution of dimensions
  (`judg_dsubst`); (r9c-8, 2026-10-22) `NbeSemComTypes.v`
  `E_com_pi`, `E_com_sigma` and `E_com_path`, likewise; (r10a,
  2026-10-22) `NbeValidSubst.v` `ckv` under substitutions semantic at
  every substitution of dimensions, and `NbeValid.v` its laws under
  absurd and split hypotheses, symmetry, transitivity and formation,
  with `ckva` (absurd hypotheses or `ckv`) for equalities of types;
  (r10b, 2026-10-22) `NbeFundMotive.v` the motives and
  `NbeFundamental.v` the fundamental lemma (`cfundamental`); (r10c,
  2026-10-22) `NbeCompleteness.v` completeness of normalization
  without cofibration hypotheses; left: soundness by gluing, as C1b's
  `Gluing*.v`, and the decision, split as (g1) the relation, (g2)
  renaming, glued types, reflection and reification, (g3) glued
  environments, semantic judgments and the rules of variables,
  `bool`, Π and Σ, (g4) paths, `if`, splits and `abort`, (g5)
  composition, by induction on the size of the line, (g6) the
  fundamental lemma, soundness of `norm` and the decision; (g1,
  2026-10-22) `Gluing.v` the relation, partial
  over a fuel (it constrains only defined readings, so it is closed
  downward in `rle`), recursive on shapes, Kripke over renamings at Π
  and Σ (Σ's second projection is glued at every renaming and every
  value glued to the first, which reflection of a neutral pair needs),
  and `GluingConv.v` its closure under conversion and judgmental
  equality; (g2, 2026-10-22) `GluingRenaming.v` renaming,
  `GluingTypes.v` glued types (closures of semantic types, with
  regular values, so invariant under pointwise equal stages), and
  `GluingReflection.v` reflection and reification together, by
  induction on shapes; (g3, 2026-10-22) `GluingEnv.v` glued
  environments (regular values, not NbE's model, since glued types are
  closures), `GluingSemantic.v` the glued judgments, shown at the identity stage, and the
  rules of variables, `bool` and conversion (shapes by
  `NormalForms.v`'s `ty_eq_shape`), and `GluingPiSigma.v` those of Π
  and Σ; (g4a, 2026-10-22) a reading glued at `bool` is a normal form
  or out of fuel (`rnormal`, Gluing.v), since `vif` reads any other as
  `abort`, `GluingPaths.v` the rules of paths and `GluingCof.v` those
  of `abort` and splits; (g4b, 2026-10-22) `GluingReflection.v` a
  glued type equal to its readback (`glue_reify_ty`), for the motive of
  a neutral `if`, and `GluingIf.v` the rule `T_if`. (g5) is split as (g5a) `com` at `bool`; (g5b) the glued
  judgments closed under substitution of dimensions (the gluing
  invariant under `Similarity.v`'s `rsim`, with `EvalSimilar.v`'s
  `eval_dsubst_sim`), and a glued validity of lines, as NbE's `ckv`:
  the endpoints of path types glued, and at Π and Σ the family's
  instance `B[u/x]` valid at every glued `u`. Why: `com_sigma` and
  `com_pi` evaluate the line `B[F/x]` as such, and a path type's
  endpoints `a0[F/x]` are read in `com_path`'s tube, while the glued
  judgments evaluate a term under the environment, not its
  substitution instance, so are not closed under substitution of
  terms; (g5c) the rule `T_com` at `bool` and path lines from it;
  (g5d) its case at Σ; (g5e) its case at Π, and every line by
  induction on the line's size; (g6)'s motives then give each
  judgment's type that validity at every glued substitution; (g5a,
  2026-10-22) `ComFaces.v` the faces of a stuck composition, and
  `GluingComBool.v` `com` at `bool` at one stage, the glued tube
  (`glued_tube`) and `T_com` at the line `bool`.
  (g5b-1, 2026-10-22) `GluingSim.v` the gluing invariant under
  `rsim` and the glued judgments of terms closed under substitution
  of dimensions (`glued_has_ty_dsubst`). Next, (g5b-2): the validity
  of a line is stated at a glued syntactic substitution `σ` of its
  context, by recursion on the type, not on instances: at a path type
  its line at `σ` lifted past the dimension (glued by
  `glued_has_ty_dsubst` at `dshift`) and its endpoints' instances
  glued, and at Π and Σ the domain at `σ` and the family at
  `u · σ[ξ]` for every renaming `ξ` of the context and every glued
  `u` (Kripke, since `com_pi`'s body is under `λ`; the glued
  judgments of terms are closed under renaming by `EvalSimilar.v`'s
  `eval_ren_sim`, as under dimensions); the family's instance
  `B[F/x]` is then the
  family at `F · id`, with no substitution lemma of evaluation.
  (g5b-2, 2026-10-22) `GluingSim.v` the glued judgments of terms
  closed under renaming, and `GluingValid.v` the validity (`gkv`, at a
  substitution of dimensions `ζ` and a syntactic substitution `σ`),
  invariant under pointwise equal substitutions (`gkv_ext`) and closed
  under renaming and substitution of dimensions (`gkv_kripke`). Next,
  (g5c): `T_com` at path lines, with the line `A[ζ][σ]` and `gkv` as
  premises, so that the induction on the line's size can use the
  family at `F · σ`. (g5c, 2026-10-22) `GluingComPath.v` the rule at
  a path line (`glued_com_rule_path`), from the rule at the line of
  the `com` under `Λx` in `com_path`, with the line valid at the
  identity (`gline`), the inner line's validity by `GluingValid.v`'s
  `gkv_inst` (an instance is valid when its type is at the composite
  substitutions). (g5d, 2026-10-22) `GluingComSigma.v` the rule at a
  Σ line (`glued_com_rule_sigma`), from the rules at the first line,
  at the filler's line `A[dup dshift]` and at the second line's
  instances `B[u/x]`, the second line valid at the filler by
  `gkv_inst` at `F · id`. (g5e-1, 2026-10-22) `GluingComPi.v` the
  rule at a Π line (`glued_com_rule_pi`), from the rules at the domain
  weakened past an argument, at the coercion filler's line and at the
  family's instances `B[u · ↑]`, the family valid at the filler by
  `GluingComSigma.v`'s `gline_fam`. (g5e-2, 2026-10-22)
  `GluingCom.v` the rule at every valid line (`glued_com_rule_all`),
  by induction on `Model.v`'s `ty_size`, which substitutions and
  renamings keep, so each case's premises at instances of the parts
  (`A[dswap]`, `A[dup dshift]`, `A[↑]`, `B[u/x]`, `B[u · ↑]`) need no
  motive at instances. Next, (g6): the fundamental lemma of the glued
  judgments, soundness of `norm` and the decision. (g6a, 2026-10-22)
  `GluingSubst.v` glued substitutions (`ζ` and `σ`, each `σ n` typed
  and glued at its type's instance) and `GluingFundamental.v` the
  lemma at each of them (`glue_fundamental`), the type of a `wf_ty`
  valid there (`gkv`), which `T_com` reads for its line; at the
  identity, the glued judgments (`glued_has_ty_of`). (g6b, 2026-10-22)
  `Decision.v` soundness of `norm` at every fuel that returns a normal
  form, and the decision of equality without hypotheses, searching
  the fuels (Stdlib's `ConstructiveEpsilon`); Dec is partial. (g6c,
  2026-10-22) `FaceDecision.v` the decision under cofibration
  hypotheses, face by face, each face tested by equality at its
  instance. Next: the checker, as C1b's `Checker*.v`; C1b's checker
  tests conversion by booleans (`conv_ty`), which C1c lacks, since its
  normalization needs a typing to find its fuel; so C1c's checker is a
  decider that carries its typings, for terms whose `lam`, `pair`,
  `abort` and `tsplit` stand in checking positions, split as (k1)
  inversion of typing, (k2) the decider, (k3) the decision without
  preconditions. (k1, 2026-10-22) `Inversion.v`. (k2, 2026-10-22)
  `CheckerCases.v`, `CheckerRules.v` and `Checker.v` (`form`, `tc`). The clauses at Π
  and Σ ask their arguments to
  be regular (`vrel x x`), since a family's glued type extends a
  regular environment by the argument. The semantic
  rule of application asks the family's validity in the context
  extended by the domain, which `E_app` does not give and `Π`'s
  validity does not imply (relating `B[u·τ]` under `ρ` to `B[up τ]`
  under the argument consed to `ρ` is the substitution lemma the
  closed judgments avoid); the second projection asks the same.
  (r10) supplies it from motives that hold at every substitution of
  dimensions and give each judgment's type `ckv`, whose cases at Π and
  Σ carry the family (decided 2026-10-22 by (r10a), over a second
  typing or a measure on derivations). Why closed under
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
- 2026-10-22: pitfall. In C1c, an `ltac:(… cregs)` argument of an
  `apply (lemma … ltac:(…)) in H` runs before the lemma's target
  computation is known, so `cregs` (`NbePerShift.v`) works on an evar
  goal and grows without bound: the build was killed by its memory
  cap, and coq-lsp ran out of memory on the file. Give the target
  explicitly, or rewrite the goal with `eapply` and solve the `creg`
  goal after the `comp_eq` goal has fixed it.
- 2026-10-22: pitfall. In C1c, `destruct` of a `ckv` hypothesis at a
  constructor (`ckv phi Gamma (TPi A B) (TPi A' B')`) leaves its
  components as unfolded `fix` terms, which `match goal` patterns on
  `ckv _ _ _ _` do not see; take them with `ckv_pi_inv`,
  `ckv_sigma_inv` or `ckv_path_inv` (NbeFundMotive.v), and a
  composite's first conjunct with `ckv_dc` (NbeValidSubst.v). Also,
  CartesianInterval's `Stability.entails_cshift_bot` goes from `phi` to
  its shift; the converse is `entails_unshift`.
