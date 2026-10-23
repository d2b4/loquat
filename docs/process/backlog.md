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
  4 and 5). A D4 or D5 cell that needs a decision that rule 4 of
  "Evidence first, and decide what can be undone"
  (`selecting-work.md`, owner decision of 2026-10-22) reserves to the
  owner, and that the owner has not made, is blocked, and gets a dated
  line here rather than a choice made for the owner.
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
  `GenericDerived.v`), and D5's copy of it, restates what D2 now takes
  from `LibLogRel`. Left, after the typed reduction of types and the
  base properties of typed reduction of terms, neutral conversion,
  typing and term conversion, and the lemmas of
  `LibLogRel/GenericDeterminism.v` (2026-10-22): its classes of type
  formation and type conversion are not split onto the library's
  `WfTypeBaseProperties` and `ConvTypeBaseProperties`, which name
  Russell's `U`, and `GenericDerived.v` restates eight lemmas of
  `SigIdGenericDerived.v`. D3's cells being done, it is startable, in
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
- 2026-10-21: tool defect. Rendering a PDF page with the editor's file
  reader fails, since `pdftoppm` is not installed on this machine, and
  `pdftotext` is missing too; a session renders pages with Python's
  `pypdfium2` (through `uv run --with pypdfium2`) until poppler is
  installed.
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
- 2026-10-22: plan for C2's Cons, split into parts that each leave
  `make verify` green. Consistency by C1c's model of closed terms over
  the points 0 and 1, related by an untyped reduction, extended with
  Glue: at a point, a Glue type whose cofibration holds is read as its
  partial type, and otherwise its elements are related by `unglue` at
  its base. Canonicity not by C1c's closed computability but from C2's
  normalization, consistency at the instances of a consistent face,
  and that no neutral form is typed without variables of terms, a
  technique C1c did not use (its batch adds a line to the map's
  "Experiments"). (c1), the untyped reduction with the rules of Glue
  (`ModelReduction.v`), landed 2026-10-22; (c2a) the relations
  (`Model.v`, `ModelUnfold.v`), landed 2026-10-22: a Glue type whose cofibration holds
  reads as its partial type on either side, keeping its base and
  equivalence, and the fuel of `teq` bounds both sides. C1c's model
  `ty_size` is C2's `ty_msize` there, since NormalForms.v's `ty_size`
  is another measure (rename it when adapting C1c's model files), and
  `is_bool` is `NormalForms.is_bool`; (c2b) their closure under
  reduction and their PER and transport properties (`ModelExpand.v`,
  `ModelPerFaces.v`, `ModelPer.v`), landed 2026-10-22: a face may be
  read on the right of any type, and `core` runs an inner induction on
  the right type; (c3a) the steps from the reducts of `com`
  (`ModelReducts.v`), landed 2026-10-22; (c3r) the domain of a Π type
  related after every substitution of dimensions (`ModelKripke.v`),
  landed 2026-10-22, answering the design question below; (c3b) what
  `com` asks, closed under substitution, and the cases of tubes,
  `bool` and Π, with the right line without a face (`ModelCom.v`,
  `ModelComPi.v`),
  landed 2026-10-22; (c3c) the cases of Σ and path types
  (`ModelComSigma.v`, `ModelComPath.v`), landed 2026-10-22. Left: (c3d)
  faces on the right, `com_glue`, and the induction over every line; (c4) closing and validity
  (`ModelClosing.v`, `ModelValid.v`); (c5) the rules' validity and
  consistency (`ModelRules*.v`, `Consistency.v`); (c6) canonicity
  (`Canonicity.v`).
- 2026-10-22: finding, met planning C2's Cons part (c3): the model of
  c2a and c2b, which relates closed terms at the points 0 and 1 only,
  cannot validate `com` in lines of Glue types. Two lines equal at
  both points may have different transports: ua(not), the line
  `Glue (z = 0 ↦ (bool, not)) bool`, against the constant line `bool`;
  and against the same line with the identity in place of `not`, which
  also agrees at the generic point while Glue types off their faces
  compare only their bases. C1c's model is not affected, since without
  Glue its transports depend on the endpoints alone. Huber's model
  (arXiv 1607.04156v2, §3) is Kripke over substitutions of dimension
  names, and its rule Gl-E (p. 7) compares the equivalences wherever
  the cofibration holds; C2's open computability (`OpenComputability.v`)
  is Kripke over dimension substitutions too. Revised by (c2r),
  landed 2026-10-22: the relations hold of terms with free dimension
  variables, compare path types and their elements at every
  dimension, and compare two Glue types off their faces as Gl-E does,
  with cofibrations that hold at the same instances and equal partial
  types, equivalence types and equivalences at each instance where
  they hold; the PER properties of c2b carried over. They are not
  Kripke: (c3) states `com_goal` for any dimensions `r` and `r'`,
  with the line, the tube and the base related after every
  substitution of dimensions, and (c4) closes judgments by
  substitutions of dimensions for dimension variables, not by
  valuations in {0, 1}. Not yet checked: that this suffices for
  `com_glue`, whose case with the cofibration holding at `r'` only
  needs the model's contractibility of fibers; and whether the
  recursive calls of `com` at instances of a line (C1c's `com_ok_pi`
  at the line of `fill`) need the relations stable under
  substitutions of dimensions, which instance-level relations do not
  give, since reduction is not stable under them (`WH_com_bool`
  asks a cofibration to fail). If they do, each clause quantifies
  over substitutions, as Huber's do, and `core` is proved for the
  quantified relations rather than instance by instance.
- 2026-10-22: design question for C2's Cons part (c3), found planning
  it. `fill A r c t b` composes from `r` to variable 0 of its own
  context (C2's `Syntax.v`), with the line and base shifted, so C1c's
  `com_ok_pi`, adapted, needs `fill` related with the line's variable
  free, from a base related at `A⟨r⟩` and shifted (`tm_dshift`): the
  relations must be stable under the shift of dimension variables.
  The instance-level relations of (c2r) do not give that, as their Π
  clause quantifies over every argument, those mentioning the new
  variable included. Two ways, neither tried in Rocq: (i) Kripke
  relations, as Huber's, each clause quantifying over substitutions of
  dimensions; expansion then holds only at an instance, so a clause's
  conclusion stays at the instance (Π: arguments related at every
  instance, the application at this one), and Σ's second component
  needs a form that expansion keeps, since `B[fst t]` changes with
  `t`; (ii) instance-level relations with lines compared at every
  dimension, a fresh variable standing for the line's own, which
  needs a bound on the free dimension variables of types and terms,
  absent from C2's syntax. Answered by (c3r), landed 2026-10-22: only
  the Π clauses are Kripke, an argument related and two domains equal
  after every substitution (`ksty`, `kteq`), and the other clauses
  stay at the instance, so expansion is unchanged. Plan for (c3), not
  yet checked in Rocq: `com_goal` asks the lines `kteq`, the base
  `ksty`, the tubes related after every substitution where the
  cofibration holds, and the cofibrations equivalent after every
  substitution; it concludes at the instance, and after every
  substitution by applying it to the substituted data, which have the
  same size. Σ needs no Kripke clause: `fst` of a `ksty` base is
  `ksty`, since `fst` commutes with substitution. A face read on the
  right of the line (`∀z.α` holding) needs an induction on the sum of
  the two lines' sizes, as `teqn`'s fuel bounds.
- 2026-10-22: design question for C2's Cons part (c3d), found planning
  it; (c3d) waits on its answer (owner decision requested; decided
  2026-10-22 under rule 3, entry below). In a Glue line whose
  cofibration holds (`face` on either side), `com` reduces
  through `com_glue` to the first projection of the contraction
  `snd (snd f' b')` applied to `glue_to_fiber a' f' g` at 1, not to `com`
  in `T`, so relating it needs that fiber related in `hfiber` after
  every substitution (`ksty`), since the model's Π domain is Kripke
  (c3r). The model's Σ clause (Model.v) quantifies the second
  component over `u` related to the first at the instance only, so
  `ksty` in `hfiber T B f b` of a pair `(g, p)` asks `app f u ~ app f g`
  in `B` for every `u` with `sty T u g`, which a function related at Π
  gives only for `ksty T u g`. Making Σ's quantifier Kripke (or every
  clause, as Huber's) loses closure under expansion, since weak-head
  reduction is not stable under substitutions of dimensions (`WH_com_*`,
  `WH_split_r` and `WH_unglue` off a face ask a cofibration to fail).
  Options seen, none tried in Rocq: (i) Huber's computability (arXiv
  1607.04156v2, §3), every clause Kripke with his coherence of
  reducts, which carries typing into the model; (ii) consistency from
  a completeness model of C2's Dec, Kripke over values, where expansion
  does not arise (C1c's route), once that Dec exists. Route (ii) was
  tried on C1c on 2026-10-22 (`docs/experiments/consistency-from-dec.md`):
  consistency follows from completeness in three lines, but not
  canonicity, and C2's completeness model waits on the design question
  for C2's Dec below.
- 2026-10-22: design question for C2's Dec, found planning its first
  part; Dec waits on its answer (owner decision requested; decided
  2026-10-22 under rule 3, entry below). C1c's route (evaluation
  into closures, readback directed by the type)
  does not extend to Glue types as it stands: off its cofibration a
  Glue type's `T` and `f` are typed only under the cofibration, C2's
  types have no systems, so readback cannot assemble them face by
  face, and C2's normal forms (NormalForms.v) keep them as given, which
  readback under an environment of values cannot reproduce; the same
  holds for the part `t` of `glue a t b`, which a system can assemble.
  Options seen: compare Glue types by their base and, at each face of
  their cofibration, by `T` and `f`, with a readback that is sound only
  up to those parts; or systems in types.
- 2026-10-22: open question from C2's Norm (landed 2026-10-22): the
  parts of a normal Glue type and of a normal `glue` under the
  cofibration are left as given, since C2's types have no systems
  (`NormalForms.v`'s header); whether normal forms should show them
  normal is open, and uniqueness of normal forms is unproved.
- 2026-10-22: pitfall. `IH _ ltac:(size_le)`, with the type left to
  unification, runs `lia` on an evar and does not terminate (met in
  C2's `ModelPer.v`); name the type, `IH (ty_dsubst sigma A)
  ltac:(size_le)`.
- 2026-10-22: pitfall. In a `rewrite <- (lemma a)` whose right side
  is the variable `a`, every `a` in the goal is rewritten; state the
  instance with `pose proof` instead (`ComGlueTyping.v`'s
  `entails_all_shift`).
- 2026-10-22: pitfall. In C2, `injection` of an equation between two
  `hfiber`s, or `cbn [ty_subst]` after unfolding `ty_subst1`, reduces
  the path component into its parts, so the component no longer
  matches the goal; state the component's equation and prove it by
  `cbn` and the parts' equations (`OpenFiber.v`'s `ocompty_hfiber`), or
  rewrite the goal back with the folded lemma (`ocomp_contr_path`).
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
- 2026-10-22: C3's Cons and Dec are blocked, found planning after C3's
  Norm: C3 extends C2 with the circle, so its consistency model and its
  decision of equality meet Glue types as C2's do, and wait on the
  owner's answers to the design questions of 2026-10-22 for C2's Cons
  part (c3d) and C2's Dec, above. Unblocked 2026-10-22: both were
  decided under rule 3 (entries below), so C3's Cons and Dec wait on
  C2's Dec, as C2's Cons does.
- 2026-10-22: plan for C4's Norm, split into parts that each leave
  `make verify` green, after C3's: (n1) context conversion, equal types
  of equivalences and the identity equivalence typed at any type
  (`CtxConv.v`, `EquivTyping.v`, `IdentitySquare.v`,
  `IdentityTyping.v`), landed 2026-10-22; (n2) the typing of the right
  side `com_u` of the composition in `TU l` (`ComU.v`), whose
  remaining piece is the coercion of the identity's proof along the
  line of `is_equiv`, with C3's typing of Kan systems and of the other
  right sides of `com`, and presupposition, split into (n2a) to (n2c),
  C3's typing of Kan systems, of the other right sides of `com` and of
  Glue types, with the inversion of well-formedness (`Inversion.v`)
  in place of C3's `Injectivity.v`, landed 2026-10-22; (n2d) the
  typing of `com_u` (`IsEquivTyping.v`, `ComUTyping.v`), landed
  2026-10-22; and (n2e) presupposition, split into (n2e1) the
  restating of `E_path_beta` and of the lifts' equations, below, landed
  2026-10-22, and (n2e2) the inversion of the codes' typing and
  presupposition (`CodeInversion.v`, `Presupposition.v`), landed
  2026-10-22; (n3) normal forms and their
  computation, split into (n3a) normal and neutral forms with codes
  (`NormalForms.v`), landed 2026-10-22; and, by the
  decision below, normalization by evaluation after C2's Dec, parts
  (d1) to (d6), and C4-SNe's domain, in which a code reads as the type
  it decodes to: (n3b) the domain, with the readings of codes and
  of Glue types, and evaluation and readback by fuel; (n3c) the laws of
  evaluation; (n3d) the completeness model, with clauses at `TU l` and
  `TEl a`, and its fundamental lemma; (n4) gluing for soundness, which
  gives normalization: a term judged under no cofibration hypotheses
  equals the readback of its value, a normal form of `NormalForms.v`,
  and under hypotheses a normal tree, as C2's `NormalTrees.v`. C4's Dec
  then follows as C2's does. Each part restates C2's files of the same
  part, so each starts once C2's has landed. Open question for
  (n2): C3's `Injectivity.v` inverts equalities of types syntactically
  (its `head_eq`), and its Kan systems, Glue and Π/Σ typing import it;
  in C4 `TE_El` equates `TEl a` and `TEl a'` for codes equal in `TU l`,
  which β and the lifts' equations reach, so two types of different
  heads may be equal through `TEl`, and that inversion needs either a
  syntactic argument over codes or injectivity from the model, as
  LogRel-Coq and McTT get it. Presupposition itself uses only the
  inversion of well-formedness (`wf_pi_inv` and the like), which holds
  in C4 as it does in C3, but for one case: C3's `E_path_beta` takes
  the typing of `plam t` at `TPath A a0 a1`, and its presupposition
  inverts the equality of that type with the one `T_plam` gives
  (`PathInversion.v`'s `path_eq_inv_any`), which (n2e) cannot do in C4
  without the same injectivity; restating C4's `E_path_beta` with the
  typing of the body, as C4's `T_plam` premises, is one way out
  (found 2026-10-22, planning (n2)). The lifts' equations `E_lift_pi`
  to `E_lift_glue` met the same question for the levels of universes,
  and (n2e1) took that way out for all five rules.
- 2026-10-22: pitfall. `rewrite <- !L` with an `L : f x = g (f' x)`
  whose left side `f x` names a definition that also unfolds inside
  `g (f' x)` (C4's `is_equiv_subst1`, where `is_equiv` appears on both
  sides) rewrites forever, and the compile hangs rather than failing;
  rewrite once per instance, naming its arguments.
- 2026-10-22: owner request, relayed by another session: a shared
  cubical library, as `LibLogRel` is for the ladder, so that later
  cubical rows cost less. C2 to C4 restate earlier rows' files (C4's
  batches list C3's `SyntaxLaws.v`, `SubstLaws.v` and others as
  intended copies over C4's terms). Candidates, generic over the
  terms: cofibration weakening and cut; dimension substitution; the
  face-by-face decision; normal trees; the typing of Kan systems.
  First size it: count which lines of C2 to C4 are copies and of what,
  then plan its parts, each leaving `make verify` green. How it ranks
  against C4's Norm and the cells waiting on the owner was not said,
  so the selection rules decide. Sized 2026-10-22 (entry below).
- 2026-10-22: sizing of the shared cubical library (owner request
  above). Method: each file's body (after its header and imports,
  without blank lines, with row names made equal) against the
  same-named file of an earlier row, counting the lines of the longest
  matching blocks; a copy under another name is missed. Of their body
  lines, C2 copies 5,508 of 10,627 (51 %, from C1c and C1b), C3 8,796 of
  9,849 (89 %, from C2), C4 4,309 of 6,207 (69 %, from C3 and C2); C1c
  copies 2,932 of 23,349 from C1b. By subject, copied lines in C2, C3
  and C4: syntax and its laws 1,143, 1,245, 1,076; Kan premises and the
  typing of composition 731, 1,157, 1,151; equivalences and Glue's
  typing 0, 663, 451 (new in C2); typing, presupposition and inversion
  1,349, 1,957, 1,037; open computability, normal forms and reduction
  2,266, 3,770, 459. 66 `identical` lines of
  `scripts/duplicate-exceptions.txt` are cubical. Not shareable as
  they stand: each row's syntax, typing rules and presupposition, and
  the inductions over its syntax (the `*_all` lemmas), whose proofs are
  copies but run over each row's constructors. Parts, in order, each a
  directory `LibCubical` file generic over a class of the row's terms
  with dimension substitution, renaming and substitution and the laws
  its inductions prove, as `LibLogRel`'s Base classes are, and each
  removing its `identical` exceptions: (s1) the laws derived from those
  inductions (`SyntaxLaws.v`, `SubstLaws.v`, `ContextLaws.v`,
  `CtxConv.v`; C1c to C4); (s2) the Kan premises and composition's
  typing (`KanSystems.v`, `KanTyping.v`, `FillTyping.v`,
  `ComPathTyping.v`, `ComPiSigma*.v`; C1b to C4), over a class of the
  typing judgments; (s3) equivalences and Glue's typing
  (`Equivalences.v`, `EquivTyping.v`, `FiberTyping.v`, `GlueTyping.v`,
  `WeakGlueTyping.v`, `ComGlue*.v`; C2 to C4); (s4) the parts of open
  computability that C3 copies from C2 (`Open*.v`), once (s1) to (s3)
  give their premises. C1c's decision of equality (about 16,700 lines,
  by evaluation into a domain with one value former per type former)
  is not a candidate: a domain generic over the type formers has no
  precedent here, and C2's Dec restates it with Glue types.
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
- 2026-10-22: plan for the experiment "Injectivity under a cubical
  universe" (map, "Experiments"), on C4-SNe (`CartesianUniverses_SNe/`),
  split into parts that each leave `make verify` green: (u1) Spec and
  Stab (`Typing.v`, `Stability.v`, `Examples.v`), landed 2026-10-22;
  (u2) the normalization function, a domain whose codes decode, with
  evaluation and readback by fuel, after C1b-SNe's `Evaluation.v`
  (`Domain.v`, `DomainLaws.v`, `Evaluation.v`, `EvalLaws.v`,
  `EvalSubst.v`), landed 2026-10-22; (u3)
  completeness by a model, after C1b-SNe's `Model.v` and
  `Completeness.v`, so that type formers are distinct and injective up
  to normal forms, with no inversion of type equality (`Model.v`,
  `ModelRules.v`, `Fundamental.v`, `Completeness.v`), landed 2026-10-22;
  (u4) soundness
  by computability predicates indexed by the normal form of the type,
  so that the predicate of a type is unique, and with it injectivity of
  type formers up to judgmental equality, Norm and Dec, split
  2026-10-22 into (u4a) readback stable in its fuel above the depth of
  its readings (`Fuel.v`), landed 2026-10-22; (u4b) the normal forms of
  path types, the universe and decodings in terms of their parts
  (`NormLaws.v`, `NormDecode.v`), landed 2026-10-23 after the revival;
  (u4c) computability predicates by levels, indexed by the reading of
  the type and stated at its normal type (`Computability.v`,
  `ComputabilityLaws.v`), landed 2026-10-23; (u4d)
  their fundamental lemma, soundness, Norm, Dec and injectivity
  (`Soundness.v`, `Decision.v`), not built when the experiment stopped
  at its budget after (u4a) (entry below), and revived 2026-10-23; (u5) the note, landed
  2026-10-22 as the experiment's record
  `docs/experiments/cubical-universe-injectivity.md`. The route under
  test: injectivity comes from a model in which codes decode by
  evaluation, before open computability, which then needs no
  irrelevance argument of its own.
- 2026-10-22: pitfall, C4-SNe. `rdepth` reads the line of a path type
  at `dscons (dvar 0) dvar`, a contraction, and readback at a fresh
  variable; they agree only by `Fuel.v`'s relation along renamings, so
  a lemma about readback at a line needs `tren dvar T T`, which
  `evalty_rren` gives for every evaluated type. Until (u4a), `rdepth`
  gave the universe no step, and `norm [TU 0] (TU 0) (var 0)` was
  `abort`: completeness held of it, since both sides were `abort`.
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
- 2026-10-22: plan for C2's Dec, after C1c's route, by option (a) of
  the decision above, split into parts that each leave `make verify`
  green: (d1) the domain with the readings of Glue types, evaluation
  and readback by fuel, readback leaving `abort` and `TBool` for the
  parts that live under a Glue type's cofibration (`Domain.v`,
  `Evaluation.v`), landed 2026-10-22; (d2) the laws of evaluation under
  renaming, stages and similarity, after C1c's `EvalRen.v`,
  `EvalStage.v`, `EvalStageExt.v` and `EvalSimilar.v`, with the laws of
  readings they rest on (`FuelOrder.v`, `Fuel.v`, `ReadingLaws.v`,
  `RenLaws.v`, `StageLaws.v`, `Similarity.v`), landed 2026-10-22; (d3) the
  completeness model, after C1c's `NbePer*.v`, `NbeKan*.v` and
  `NbeSem*.v`, with a Glue type related at its `T` where its
  cofibration holds and at its base elsewhere, split 2026-10-22 into
  (d3a) computations with `unglue` and the relations `cper` and `cteq`
  (`Computations.v`, `NbePer.v`), landed 2026-10-22, (d3b) their PER
  laws (`NbeClaws.v`, `NbePerGlue.v`, `NbePerLawsGlue.v`,
  `NbePerLaws.v`), landed 2026-10-22, (d3c) regularity, the cofinal order, shifts
  and renaming (`NbeRegular.v` to `NbePerRen.v`), split 2026-10-22 into
  (d3c1) regularity and the laws at `bool` (`NbeRegular.v`,
  `NbeBoolLaws.v`) and (d3c2) similarity and extensionality
  (`NbeSimClo.v`, `NbeSimGlue.v`, `NbeSim.v`, `NbePerExt.v`), landed
  together 2026-10-22, and (d3c3) the cofinal order, shifts and renaming
  (`NbeCofinalGlue.v`, `NbeCofinal.v`, `NbePerShiftGlue.v`,
  `NbePerShift.v`, `NbePerRen.v`), landed 2026-10-22, (d3d) reflection,
  gluing and readback (`NbeGlue*.v`, `NbeNe*.v`, `NbeReify.v`), split
  2026-10-22 into (d3d1) the laws by name and valid contexts, the
  statements and their cases at `bool` and `Σ` (`NbeCtx.v`,
  `NbeGlue.v`, `NbeGlueBool.v`, `NbeNePair.v`, `NbeGlueSigma.v`), landed
  2026-10-22, (d3d2) the cases at `Π` and paths (`NbeNeApp.v`,
  `NbeGluePi.v`, `NbeNePath.v`, `NbeGluePath.v`), landed 2026-10-22, and
  (d3d3) the cases at
  Glue types, `NbeReify.v` and `NbeNeIf.v`, split 2026-10-22 into
  (d3d3a) cofibrations read by their faces (decision below) with
  readback and definedness at Glue types (`NbeGlueGlue.v`), landed
  2026-10-22, (d3d3b) reflection and gluing at Glue types
  (`NbeNeUnglue.v`, `NbeGlueGlueRefl.v`), landed 2026-10-22, and (d3d3c)
  `NbeReify.v` and `NbeNeIf.v`, split 2026-10-22 into (d3d3c1)
  `NbeReify.v`, landed 2026-10-22, and (d3d3c2) `IfReadings.v` and
  `NbeNeIf.v`, landed 2026-10-22, (d3e)
  the semantic judgments and their rules (`NbeSem*.v`, `NbeSubst.v`,
  `NbeSplit.v`), split 2026-10-22 into (d3e1) related substitutions,
  the judgments and their structural and variable rules (`NbeSubst.v`,
  `NbeSemJudg.v`, `NbeSemForm.v`, `NbeSemVar.v`) and (d3e2) the rules
  of `Π`, `Σ`, paths, `if` and splits (`NbeBeta.v`, `NbePlam.v`,
  `NbeSemMotive.v`, `NbeSemPi.v`, `NbeSemSigma.v`, `NbeSemPath.v`,
  `NbeSemPathLam.v`, `NbeSemIfStage.v`, `NbeSemIf.v`, `NbeSplit.v`,
  `NbeSemSplit.v`), landed together 2026-10-22, and (d3e3) the rules
  of Glue types, `glue` and `unglue`, split 2026-10-22 into (d3e3a) the
  interchange of `unglue`s along related equivalences and the rules of
  Glue formation and of a Glue type on its cofibration
  (`NbeUnglueCross.v`, `NbeSemGlueTy.v`), landed 2026-10-22, and
  (d3e3b) the rules of `glue` and `unglue`, split 2026-10-22 into
  (d3e3b1) the readings of evaluated `glue`s and `unglue`s with the
  rules of `unglue` (`NbeGlueEval.v`, `NbeSemUnglue.v`) and (d3e3b2) the
  rules of `glue` (`NbeSemGlue.v`), landed together 2026-10-22; with
  this, (d3e) is complete but for the rules of composition
  (`NbeSemCom*.v`) moved to (d3f), since they rest on Kan composition;
  then (d3f) Kan composition (`NbeKan*.v`, `NbeComBool.v`
  and the rest) and the rules of composition, split 2026-10-22 into
  (d3f1) composition at `bool` on computations and the premises of
  composition (`NbeComStage.v`, `NbeComRead.v`, `NbeComBool.v`,
  `NbeSemComPrem.v`, `NbeSemComBool.v`), landed 2026-10-22, (d3f2) the
  Kan predicate and its cases at `bool`, `Σ` and `Π` (`NbeKan.v` to
  `NbeKanPi.v`), split 2026-10-22 into (d3f2a) composition at a Glue
  type evaluated as at its `T` where its cofibration holds along the
  line (decision below), with the laws of evaluation, and (d3f2b) the
  Kan predicate and its case at `bool` (`NbeKan.v`, `NbeKanBool.v`),
  landed together 2026-10-22, and (d3f2c) its cases at `Σ` and `Π`
  (`NbeKanFill.v` to `NbeKanPi.v`, importing `NbeKanBool.v` where C1c's
  import `NbeKan.v`, and reducing a right side that is a Glue type on
  its cofibration by `ckan_at_glue_r`), landed 2026-10-22, with the
  files unchanged but for their imports and the reduction left to
  their uses in (d3f3), (d3f3) its cases at paths and lines
  (`NbeKanPathLaws.v` to `NbeKanLinePi.v`), split 2026-10-22 into
  (d3f3a) the case at path types (`NbeKanPathLaws.v`, `NbeKanPath.v`),
  landed 2026-10-22, and (d3f3b) the predicate at lines valid at every
  substitution of dimensions (`NbeKanLine.v`, `NbeKanLinePi.v`),
  landed 2026-10-22 without C1c's `ckv`, which moves to (d3f5) (design
  question below), (d3f4) its case at Glue
  types, after C2's `OpenFiber.v`, `OpenWeakGlue.v` and
  `OpenKanGlue.v`, with a composition in a Glue type whose cofibration
  holds along the line related to the composition in its `T`, split
  2026-10-22 into (d3f4a) a left side on its cofibration along the
  line, right sides read by their head along the line, and the
  reduction to two Glue types off their cofibrations
  (`NbeKanGlueOn.v`), landed 2026-10-22, (d3f4b) the predicate at
  fiber types and the extension of a partial element of a contractible
  type (`NbeKanFiber.v`, after `OpenFiber.v`), landed 2026-10-22, (d3f4c) weak glue
  (`NbeKanWglue.v`, after `OpenWeakGlue.v`), split 2026-10-22 into
  (d3f4c1) `glue` related at one pair of environments
  (`cper_glue_at`) and the parts of a related element of a fiber
  (`cper_hfiber_parts`), landed 2026-10-22, and (d3f4c2) weak glue,
  split 2026-10-22 into (d3f4c2a) the premises of `ckan_at` for weak
  glue's `hcom` in `B` (`NbeLineStage.v`, `NbeKanWtube.v`,
  `NbeKanWhcom.v`), its tube related by `cper_split` to the fiber's
  path where the cofibration holds and else to the `unglue`, given the
  `unglue`s related, landed 2026-10-22, and (d3f4c2b) weak glue
  (`NbeKanWeak.v`), landed 2026-10-22, by `cper_glue_at` with the
  fiber's first component and that `hcom`, taking `ckan_at` at `B` at the closure
  and at every later stage, since the base's relation to the
  function's value is read at later stages, and the `unglue`s related
  as a hypothesis, which (d3f4d) reads from the Glue closures'
  interchange clause, and (d3f4d) the
  incoherent and aligned compositions and the case at two Glue types
  off their cofibrations (`NbeKanGlue.v`, after `OpenKanGlue.v`), with
  the equivalences related at `equiv T B` where the cofibration holds
  as a hypothesis (finding below), split 2026-10-22 into (d3f4d1) the
  `unglue`s of related elements of two Glue closures related at `B`,
  at a stage where the cofibrations agree, and of two tubes along two
  Glue lines (`NbeKanGlueUng.v`), landed 2026-10-22, taking the
  cofibrations' agreement at each point of the line as a hypothesis
  beside the equivalences' relation, (d3f4d2) the composition in `B`
  of the `unglue`s, the fiber's extension and the incoherent
  composition (`NbeKanIcom.v`), split 2026-10-23 into (d3f4d2a) the
  premises of composition at every later stage, the composition `b'`
  in `B` of the `unglue`s, and the incoherent composition's tube `g`
  with its `unglue`s, related and equal to `b'` where `β ∨ r = r'`
  holds (`NbeKanIcomPrem.v`, `NbeKanIcomB.v`), landed 2026-10-23,
  taking `ckan_at` at `B` at the one stage, which (d3f4d2b) supplies
  at every later stage as `cper_wglue` takes it, and the lines of `B`
  equal as hypotheses (finding below), and (d3f4d2b) the fiber's
  extension and the incoherent composition, by `cper_wglue`
  (`NbeKanIcom.v`), split 2026-10-23 into (d3f4d2b1) an element of a
  fiber from its parts, the converse of `cper_hfiber_parts`, and
  `glue_to_fiber` related where the cofibration holds
  (`NbeKanIcomFib.v`), landed 2026-10-23, and (d3f4d2b2) the fiber's
  extension and the incoherent composition, by `cper_contr_extend` and
  `cper_wglue` (`NbeKanIcom.v`), split 2026-10-23 into (d3f4d2b2a) the
  premises of `cper_wglue` read from `ic_hyps`, all but the fiber's,
  at every later stage (`NbeKanIcomW.v`), landed 2026-10-23, and
  (d3f4d2b2b) the fiber's extension, its premises read from `ic_hyps`
  and `cper_glue_to_fiber`, and the incoherent composition
  (`NbeKanIcom.v`), split 2026-10-23 into (d3f4d2b2b1) `glue_to_fiber`
  of the tubes related at the fiber over `b'` at every later stage
  where `α⟨r'/z⟩` and `β ∨ r = r'` hold, and the fiber's path equal to
  the tube's `unglue` (`NbeKanIcomX.v`), landed 2026-10-23, and
  (d3f4d2b2b2) the incoherent composition, by `cper_contr_extend` and
  `cper_wglue` (`NbeKanIcom.v`), landed 2026-10-23, taking the fiber's
  lines, contraction and Kan predicate and the Kan predicate of the
  constant line at `B⟨r'/z⟩` as hypotheses (decision below), and (d3f4d3) the aligned composition
  and the case at two Glue types off their cofibrations
  (`NbeKanGlue.v`), and
  (d3f5) the predicate at every line and the rules of composition
  (`NbeKanLineAll.v`, `NbeSemCom.v`, `NbeSemComTypes.v`), with C1c's
  `ckv` and `ckv_l` from its `NbeKanLine.v`; (d4) its fundamental
  lemma, and completeness of readback up to the placeholders; (d5) the
  comparison of readbacks that compares a Glue type's parts, and a
  `glue`'s, by the readbacks at the faces of its cofibration, by
  recursion on `ty_size`, and its completeness; (d6) gluing for
  soundness, after C1c's `Gluing*.v`, relating a term to its readback
  up to the placeholders; (d7) the decision of equality, after C1c's
  `Decision.v` and `FaceDecision.v`; (d8) the checker and its
  certificate. Each may split further. Open: whether (d6) can relate
  the parts under the cofibration by their instances at its faces
  alone, which Sterling and Angiuli's partial normal forms suggest
  (arXiv 2101.11479v2, Fig. 7, p. 9) and C1c's `FaceDecision.v` does
  for equality.
- 2026-10-22: design question for C2's Dec part (d3f5), found
  planning (d3f3b): C1c's `ckv` (validity of a pair of lines at every
  substitution of dimensions, with its components) matches the two
  sides by type former, but C2's `TE_glue_face` equates a Glue type
  with its `T` where the cofibration is entailed, so the fundamental
  lemma must give `ckv` of such pairs. Options: (a) read the right side
  by its head under `φ` (strip Glue types whose cofibration `decide φ`
  holds, a subterm, so the recursion on the left stays structural), a
  left Glue type on its cofibration being valid as its `T`, and two
  Glue types off it by `T` under `c :: φ` and `B` under `φ`, as C2's
  `cteq` reads its right side (decision of 2026-10-22 on `cteq`); its
  `ckv_l`, transitivity and the case of `TE_split`, where the head
  under `a :: φ` may differ from that under `φ`, are the cost; (b) drop
  the structure and take the components' validity from the semantic
  judgments at every substitution of dimensions, if `cteq` at Σ, Π and
  path types gives them. Neither is tried yet; `NbeKanLine.v` and
  `NbeKanLinePi.v` do not use `ckv`.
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
  undone"), on how C2's readback writes a Glue type's cofibration,
  found planning part (d3d3) of C2's Dec: `cteq` relates Glue closures
  whose cofibrations hold at the same later stages, which `TE_glue`
  needs since it relates cofibrations that entail each other, so
  readback writing `csubst δ a` as it is makes `crb_at` false at Glue
  types, and the neutral `unglue` would differ between related sides.
  Options: (i) write the cofibration by its faces, `disj (faces a)`
  (`Domain.v`'s `ccanon`), CartesianInterval's canonical form up to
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
- 2026-10-22: pitfall. `simpl` turns `csubst d (call c)` into
  `call (csubst (dup d) c)`, so a stage-by-stage `if` on a cofibration
  under `call` (C2's composition at a Glue type) is rewritten with
  `csubst_ext _ _ c (dup_ext _ _ H)` or `csubst_sim (dup _) (dup _) _ c`,
  not with the lemma at `call c`; and `ccof_unfold` (C2's `NbeKan.v`)
  takes its equation pointwise, since such an `if` is not the unfolded
  value as a function.
- 2026-10-22: finding, planning part (d3f4) of C2's Dec. C2's `cteq`
  relates two Glue closures off their cofibrations by their
  equivalences' functions only (decision of 2026-10-22 on the clauses
  of Glue types), but `com_glue` reads the contraction of the
  equivalence (`contr_extend` over `snd f`), and at a later stage
  where the cofibration holds at the target and not along the line,
  the two sides' compositions are their contractions' centres moved by
  `com` in `T`, related only if the contractions are. `TE_glue` asks
  `f` and `f'` equal at `equiv T B`, so the fundamental lemma has the
  relation, but `cteq`, and so `ckan_at`'s line, does not carry it,
  and `cper` at `equiv T B` cannot enter `cteq`'s clause, whose
  recursion is structural on the left type (C2's `Model.v` uses a
  measure, `ty_msize`, for the same clause). (d3f4d) takes the
  relation of the equivalences as a hypothesis, and (d3f5) must supply
  it: the validity of a pair of lines there (design question of
  2026-10-22 on `ckv`) must give it at each Glue type of the line.
- 2026-10-22: pitfall. `cper_r_sim` and `cper_l_sim` (C2's
  `NbeSubst.v`) take the similarity from the new computation to the old
  one, and C2 has no `csim_sym`; to move a side along `csim old new`,
  as `csim_eval` gives for a renamed term, use `cper_csim_iff`. The
  `cregs` tactic leaves `creg (capp _ _)` and `creg (cpapp _ _)` of
  evaluations unsolved, without failing; give `creg_app`, `creg_papp`
  and `creg_eval` explicitly.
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
- 2026-10-22: pitfall. Destructing a `cper` or `cteq` hypothesis at a
  type former in C2 (`destruct H as (_ & _ & P & _)` at `TSigma`)
  unfolds the mutual fixpoint into the hypotheses, and every later
  goal display prints it (tens of kilobytes per MCP reply); use the
  projections that exist (`cper_sigma_fst`, `cper_glue_on`,
  `cper_glue_off`, `cteq_glue_off`) instead. Relations moved between a
  stage and its later stages are in `NbeLineStage.v`
  (`cper_dshift_later`, `cper_unshift`, `cper_l_wpath0`,
  `comp_eq_eval2`) and `NbeKanWhcom.v` (`wt_hyps_shift`).
- 2026-10-23: finding, building C2's Dec part (d3f4d2a). `cteq` at a
  Glue type whose cofibration holds is `cteq` at its `T` and says
  nothing of `B`, so the lines of `B` equal along the whole line are a
  hypothesis of the incoherent composition (`ic_hyps` in
  `NbeKanIcomPrem.v`), beside the cofibrations' agreement and the
  equivalences' relation; (d3f5) reads them from the rule of Glue
  formation. The Kan predicate at `B` is taken as `ckan_at` at the one
  stage, not as `ckan B` at every environment, since (d3f5) gets it
  from `ckan_line`, which holds only at related substitutions.
- 2026-10-23: design question for C2's Dec part (d3f4d2b2b), found
  planning it. `cper_contr_extend` at the fiber `A` of `f[r'/z]` over
  `b'` asks the lines of `A` equal, the contractions `app (snd f) b'`
  related at `contractible A`, and `ckan_at` at `A` shifted, at every
  later stage. Options: (a) prove them here, by a two-sided `cteq` of
  fibers and of `contractible` from the `cteq` of their parts, the
  contraction from `HE` by `cper_sigma_snd` and the family's reading
  at `b'`, and `ckan_at_hfiber`; (b) take them as hypotheses of the
  incoherent composition, for (d3f5) to read from the semantic rules
  of Σ, Π and path types, which handle the family's substitution
  syntactically. Recommendation: (b), since (a) restates, at one pair
  of environments, what the semantic rules give, and (b) is cheaper to
  undo until (d3f5) builds on it.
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
- 2026-10-23: owner decision, relayed by another session. Rule 1 of
  `selecting-work.md`'s "Evidence first, and decide what can be
  undone" now allows an experiment at most six batches, for future
  experiments. The experiment "Injectivity under a cubical universe"
  is revived, overturning the decision of 2026-10-22 that stopped it,
  with six batches counted from its revival on 2026-10-23, enough for
  (u4b) to (u4d) and an updated note; it is taken under
  selecting-work item 2.
- 2026-10-23: finding, C4-SNe, part (u4b) of the experiment
  "Injectivity under a cubical universe". The normal type of `TEl a`
  is the decoding of the normal form of `a` at the universe only on
  readings in which no code decodes to the universe and no neutral
  term is a code (`NormDecode.v`'s `rnu`), since `readback_code` sends
  `RTU` and a stray code to `abort`; evaluation produces only such
  readings, so `normty_El` holds unconditionally.
- 2026-10-23: finding, planning C2's Dec part (d3f4d3).
  `ckan_at` asks, beside the relation of the two compositions, the
  composition related to the other tube at `r'` where the tube's
  cofibration holds, and to the other base where `r = r'`; `cper_icom`
  gives only the relation, so (d3f4d3) first needs the incoherent
  composition related to the other tube `g'` where `β ∨ r = r'` holds
  (the fiber's first component by `cper_contr_extend`'s second part,
  and off `α⟨r'/z⟩` the `hcom` in `B⟨r'/z⟩` by `ckan_at`'s second
  conclusion at the tube's `β`-face). Composition at a Glue type off
  its cofibration is evaluated stage by stage (`com T` at stages where
  `∀z.α` holds, `com_glue` elsewhere), so the case at two Glue types
  relates it by `cglue`, as `NbeSplit.v`'s `cper_split` does for
  `tsplit`. Suggested split: (d3f4d3a) the incoherent composition at
  the tube, landed 2026-10-23 (`NbeKanIcom.v`'s `cper_icom_tube`,
  related to the other tube `g'` itself, which covers both boundary
  conclusions of `ckan_at`), (d3f4d3b) the premises of `cper_icom` for
  the aligned composition's tube widened by `∀z.α`, split 2026-10-23
  into (d3f4d3b1) the widened cofibrations agreeing and, where `∀z.α`
  holds, the premises at the Glue lines read at `T` for `fill_kan`
  (`NbeKanIcomAlign.v`), landed 2026-10-23, and (d3f4d3b2) the widened
  tubes related, and related to the base at `r`, by `cper_split` with
  the filler's relations from `ica_fill` (`NbeKanAlignTube.v`'s
  `ica_hyps`, `ic_hyps` of the widened tube), landed 2026-10-23,
  (d3f4d3c) the case
  at two Glue types off their cofibrations (`NbeKanGlue.v`), split
  2026-10-23 into (d3f4d3c1) `com_glue` related to `com T` where
  `∀z.α` holds, with `cper_icom`'s premises beside `ic_hyps` bundled
  as `ic_kan` (`NbeKanAlign.v`'s `cper_com_glue_on`), landed
  2026-10-23, and (d3f4d3c2) the case itself, by `cglue` stage by
  stage (`com T` where `∀z.α` holds, `com_glue` elsewhere), with the
  boundary conclusions from `cper_icom_tube_kan`, split 2026-10-23
  into (d3f4d3c2a) `ckan_at` invariant under `ceenv` and `seq`, and
  the Kan hypotheses of `T` that `cper_com_glue_on` takes carried to
  the later stages of each later stage (`NbeKanExt.v`), landed
  2026-10-23, and (d3f4d3c2b) the case itself: `cglue` relates each
  side's `com` at the Glue line to the other side's `com_glue` (where
  `∀z.α` holds at a stage, by `cper_com_glue_on` there and
  `cper_icom_kan`; elsewhere by `cper_icom_kan`), so the two `com`s
  are related through the two `com_glue`s, with the hypotheses at
  every later stage of `ic_kan` of the widened tube for every
  composition data that `ic_hyps` admits, landed 2026-10-23
  (`NbeKanGlue.v`'s `ckan_at_glue_glue`). Its hypotheses are what
  (d3f5) must supply at a Glue line off its cofibration: the lines of
  `B` equal, the cofibrations agreeing and the equivalences related
  at every point of the line (the parts of `ic_hyps` beyond
  `ckan_prem`, decisions of 2026-10-22), the Kan predicate of `T` at
  the stages where `∀z.α` holds and at its filler line there, and
  `ic_kan` of the widened tube at the stage and at every later stage
  where `∀z.α` holds. It needs no hypothesis that the cofibrations
  fail along the line, so `ckan_at_glue_cases`'s second premise
  follows from it.
- 2026-10-23: plan, C2's Dec part (d3f5), found planning it after
  (d3f4d3c2b). `ckan_at_glue_glue` (`NbeKanGlue.v`) leaves (d3f5) its
  hypotheses, most of them read from the line's validity, but `ic_kan`
  asks of the fibers over the compositions in `B` closures that no
  judgment gives, since the compositions' data are not in the line's
  context. Suggested split: (d3f5a) two fibers equal closures from
  their parts (`NbeFiberEq.v`'s `cteq_hfiber`), landed 2026-10-23;
  (d3f5b) the contraction of related
  equivalences at related points related at the contractible closure
  of their fiber, which nests renamings and later stages twice, so it
  may need `cteq` closed under renamings of values (C2 has
  `cper_ren` and `cteq_shift`, no `cteq_ren`), split 2026-10-23 into
  (d3f5b1) two contractible types equal closures where the types are
  equal at every environment reached by renamings and later stages
  (`NbeContrEq.v`'s `kreach` and `cteq_contractible`, which need no
  `cteq_ren`), landed 2026-10-23, and (d3f5b2) the contraction itself,
  by `cteq_contractible` and `cteq_hfiber`, whose hypotheses at the
  environments reached its caller supplies, landed 2026-10-23
  (`NbeEquivContr.v`'s `cper_equiv_contr`: it asks `T` and `B` to be
  types at every environment reached from the closure's, and the
  equivalences and points related at the closure's environment only);
  (d3f5c) `ic_kan` of the widened tube from the Kan predicates of `T`
  and `B` and the relation of the equivalences, with `ckan_at_hfiber`,
  split 2026-10-23
  into (d3f5c1) its last two clauses, the fibers over the compositions
  in `B` equal and the contractions related, from `ic_hyps`, the Kan
  predicate of `B` at later stages and the types at `r'` equal at every
  pair reached (`NbeKanIcomContr.v`'s `icc_fiber_eq` and `icc_contr`),
  landed 2026-10-23, and (d3f5c2) its Kan clauses (`B`, its instance at
  `r'`, the fiber by `ckan_at_hfiber`) and `ic_kan` of the widened tube
  assembled, with `ica_hyps`, landed 2026-10-23 (`NbeKanIcomKan.v`'s
  `ic_kan_widened`: it asks the Kan predicates of `B` and of the
  constant lines at `B⟨r'/z⟩` and, where `α⟨r'/z⟩` holds, `T⟨r'/z⟩`,
  each also with a second dimension inserted, at every later stage,
  and the types at `r'` equal at every pair reached, for (d3f5e) to
  supply from the line's validity); (d3f5d) C2's
  `ckv` with clauses at Glue types, deciding the design question of
  2026-10-22, and its laws, split 2026-10-23 into (d3f5d1) the
  definition and the laws that keep `φ` and the dimensions
  (`NbeKanValid.v`: `ckv_head_r`, `ckv_le`, `ckv_l`, `ckv_eq`), landed
  2026-10-23, and (d3f5d2) `ckv` closed under substitutions of
  dimensions (where an off pair can become an on pair, by `ckv_le` and
  the right side's head), of terms, weakening and context conversion,
  after C1c's `NbeKanLineAll.v` and `NbeValidSubst.v`, landed
  2026-10-23 (`NbeKanValidDsubst.v`, `NbeValidSubst.v`); (d3f5e) the
  case of `ckan_line` at Glue lines, split 2026-10-23 into (d3f5e1) the case reduced, given `ckv`,
  to the pair of heads along the line where both are Glue types off
  their cofibrations (`NbeKanLineGlue.v`'s `ckan_line_glue_cases`, whose
  premises at `T` are `ckan_line` at `T` and `A'`, and under the
  cofibration at `T` and `T'`), landed 2026-10-23, (d3f5e2) the
  hypotheses of `ckan_at_glue_glue` but `ic_kan`'s at such a pair, from
  `ckv`'s Glue clause and the Kan predicate of `T` at lines valid under
  the cofibration (the line of `B`, the cofibrations deciding alike,
  the equivalences, `T` at later stages and at its filler line),
  landed 2026-10-23 (`NbeKanLineGlueOff.v`'s `ckan_at_glue_glue_valid`,
  which asks `ckan_line` under `α` with `φ` at `T` and `T'`, also with a
  dimension inserted, and leaves `ic_kan` at the stage and at the later
  stages where `∀z.α` holds), and
  (d3f5e3) `ic_kan` of the widened tube by `ic_kan_widened`, its
  hypotheses from `ckv_dsubst` and the Kan predicates of `B` and `T`,
  and the case assembled for (d3f5f)'s induction, landed 2026-10-23
  (`NbeKanLineGlueAll.v`'s `ckan_line_glue`, which asks `ckan_line` at
  the valid lines of `ty_dsubst ζ T` and `ty_dsubst ζ B` for every `ζ`,
  as a size induction supplies; `ic_kan_widened` asks the right sides of
  the constant lines at `r1'`, not `r'`, which `ckan_line` does not
  give, so `NbeKanLineConst.v`'s `ckan_at_r_dim` moves a right side's
  composition to a term substituted in its dimensions, where the two
  agree); (d3f5f) `ckan_line` at every valid line (`NbeKanLineAll.v`),
  landed 2026-10-23 (`ckan_line_ckv`);
  (d3f5g) the rules of composition (`NbeSemCom.v`,
  `NbeSemComTypes.v`), landed 2026-10-23, all but `E_com_glue`, which
  the decision of 2026-10-22 above leaves to (d4). Each may split
  further.
- 2026-10-23: plan, C4-SNe, part (u4d) of the experiment "Injectivity
  under a cubical universe", found building (u4c). Reflection of a
  neutral cannot ask that its value be a reflection at every stage: the
  line of a neutral path reads as an endpoint where its dimension is
  `0` or `1`, and a stuck `if` reads as a branch where its scrutinee
  becomes `true`. So it asks, at each stage, either the predicate's
  stage there or a reflection of a neutral equal to the term, together
  with the model's typing of the value (`Model.v`'s `typed`), whose
  `rtyped` at a path type makes the value's endpoints the type's, and
  `Computability.v`'s `stable`, which keeps a path type a path type at
  later stages. The fundamental lemma gets `stable` for a decoding
  from its code's equation at the universe and the model of
  `Completeness.v` (`tm_eq_model`). Suggested split: (u4d1) reflection
  and the fundamental lemma; (u4d2) soundness, Dec and injectivity of
  path types and of decodings. (u4d1) split again 2026-10-23 into
  (u4d1a) reflection (`ReflectionLines.v`, `Reflection.v`), landed
  2026-10-23, and (u4d1b) the fundamental lemma, which gets each
  variable's hypothesis from `env` (its value reflects the variable at
  every stage) and each stuck `if`'s from its scrutinee's equation at
  that stage. (u4d1b) split again 2026-10-23 (entry below) into
  (u4d1b1) presupposition and the semantic rules of types, paths and
  codes (`Presupposition.v`, `CompPaths.v`, `CompRules.v`,
  `CompCodes.v`), landed 2026-10-23, and (u4d1b2) the environments of
  renamed contexts, `if` and variables by reflection, and the
  fundamental lemma (`CompEnv.v`, `CompFundamental.v`), landed
  2026-10-23. (u4d2) soundness and injectivity (`Soundness.v`,
  `Injectivity.v`), landed 2026-10-23, concluding the experiment. Left
  for C4-SNe's Dec, not part of the experiment: a decision of equality
  of C4's syntax, to decide judgmental equality by normal forms, and a
  type checker.
- 2026-10-23: finding, C4-SNe, part (u4d1b) of the experiment
  "Injectivity under a cubical universe", found building it. The
  computability predicates are stated at the normal type (planned so
  that closure under equal types needs no inversion), and that loses a
  path type's syntactic line: at `T_papp`, the predicate of
  `t : TPath A a0 a1` gives its application at the normal line, and
  converting to `A⟨r/x⟩` needs `A` equal to the normal line, which is
  the injectivity of path types, or soundness for `A`, which no
  sub-derivation gives. `TE_El_path` meets the same need for the
  injectivity of `cpath`, and presupposition (for `E_path_beta`'s right
  side) for that of path types. Way out taken: carry, beside each
  typed term's type, the predicates of the syntactic lines of its path
  types (a recursion on the type's syntax), moved along a type
  equality by induction on its derivation; this needs the premises of
  `TE_El_path` to be those of `T_cpath`, and `E_path_beta` to take the
  typing of the body, as C4's does. The point bears on the
  experiment's verdict: injectivity is not needed, but the syntactic
  structure of path types is carried by the induction, not read off
  the model.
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
- 2026-10-23: check the published version of the C6 candidate's
  reference. arXiv 1801.01568v3 has now been read at the locators the
  map and `docs/literature.md` give. Cavallo's thesis (CMU-CS-21-100)
  lists "Higher inductive types in cubical computational type theory",
  PACMPL 3, POPL 2019, 1:1–1:27, doi:10.1145/3290314, as the
  publication of its Part II. That published version is not in the
  library and is unread.
- 2026-10-23: plan, C2's Dec part (d4), the fundamental lemma of the
  completeness model and completeness of readback up to the
  placeholders, after C1c's `NbeValid.v`, `NbeFundMotive.v`,
  `NbeFundamental.v` and `NbeCompleteness.v`. Split: (d4a) the
  semantic equality of the types of equivalences (`NbeSemEquiv.v`) and
  `ckv`'s symmetry and transitivity (`NbeValidSym.v`), whose clause at
  two Glue types moves the equivalences between the two sides' types
  of equivalences, landed 2026-10-23; (d4b) the rest of C1c's
  `NbeValid.v`: validity under absurd hypotheses, the closure of `ckv`
  under splits of the decision below with its laws, and the formation
  rules, with Glue types; (d4c) the Kan predicate at two lines related
  by that closure, by the stage's generic point (a split that holds
  along a line holds at its generic point, so one side holds along the
  whole line), and `csem_com_cong` over it; (d4d) `E_com_glue`, by
  `NbeKanGlue.v`'s `gk_left` with the hypotheses of
  `NbeKanLineGlueAll.v`'s `ckan_line_glue`, given the parts of the
  Glue line valid; (d4e) the motives, with a typing of a Glue type
  carrying its parts' validity, which a composition at a Glue line
  whose cofibration holds needs and `ckv` does not keep; (d4f) the
  fundamental lemma; (d4g) completeness. Each may split further.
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
  reversible-decision rule; the owner may overturn it.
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
- 2026-10-23: C2's Dec part (d4c) landed: the Kan predicate of a pair
  at every substitution of dimensions (`ckanv`) at booleans, Π, Σ, path
  types, a Glue type on its cofibration on either side, and two Glue
  types with equivalent cofibrations (`NbeKanLineCong.v`).
  `ic_kan_line` now takes its parts' semantic equalities. Next, (d4d):
  `E_com` and `E_com_glue` from the pair's predicate.
- 2026-10-23: C2's Dec part (d4d) split: (d4d1), landed 2026-10-23,
  the congruence `E_com` (`NbeSemCom.v`'s `csem_com_cong`) at two
  lines related by `csv` and `ckanv`, the motive of an equality of
  types, with `csem_com_at` reading the lines' semantic equality and
  Kan predicate at the stage, so that `T_com`, `E_com_refl` and
  `E_com_tube` keep `ckv`; (d4d2) `E_com_glue`, by `NbeKanGlue.v`'s
  `gk_left` with the hypotheses of `NbeKanLineGlueAll.v`'s
  `ckan_line_glue`, given the parts of the Glue line valid. Then (d4e)
  the motives, (d4f) the fundamental lemma, (d4g) completeness.
- 2026-10-23: C2's Dec part (d4d2) landed: `E_com_glue` in the
  completeness model (`NbeSemComGlue.v`'s `csem_com_glue`), by
  `gk_left`, with the Glue line's parts valid as premises (its `T`
  under its cofibration, its `B`, and its `f` at every substitution of
  dimensions), since `ckv` drops them where the cofibration holds under
  `φ`; `NbeSemCom.v`'s `csem_com_prem` now gives the hypotheses of the
  Kan predicate to both. So (d4e)'s motive of a well-formed Glue type
  must carry those parts. Next, (d4e) the motives.
- 2026-10-23: C2's Dec part (d4e) landed: the formation laws of `ckv`
  (`NbeValidForm.v`, with `ckv_glue` from a Glue type's parts) and the
  motives of the fundamental lemma (`NbeFundMotive.v`). A well-formed
  type's motive is `cv_ty`, `ckv` with a Glue type's parts
  (`cglue_coh`), and the line of `ccom_coh` is a `cv_ty`, so that
  `E_com_glue` gets `csem_com_glue`'s premises; an equality of types'
  is `cv_tyeq`: `csv`, `ckanv` and both sides' `ckv`, closed under
  symmetry, transitivity, and splits and absurd hypotheses given both
  sides valid, which `TE_split` and `TE_absurd` give. Unlike C1c there
  is no `cv_eq_absurd`: `ckv` of a type under absurd hypotheses is not
  proved, and no rule needs it, since every rule that reads it has a
  typing premise. Next, (d4f) the fundamental lemma, which may split.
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
- 2026-10-23: C2's Dec part (d4f1) landed: the deep motive of a
  well-formed type (`NbeValidDeep.v`), the motives revised over it
  (`NbeFundMotive.v`), and the cases `TE_pi`, `TE_sigma`, `TE_path`,
  `TE_glue` and `TE_glue_face` (`NbeFundTyEq.v`). Next, (d4f2) the
  fundamental lemma by mutual induction, after C1c's
  `NbeFundamental.v`, with the Glue rules read by `NbeSemGlue.v`,
  `NbeSemUnglue.v`, `NbeSemGlueTy.v` and `NbeSemComGlue.v`; `E_com`
  reads `csem_com_cong` with the line pair's `csv` and `ckanv` from
  `cv_tyeq`. It may split, by moving groups of cases into lemmas.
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
- 2026-10-23: C2's Dec part (d4f2) landed: the fundamental lemma of the
  completeness model, `cfundamental` (`NbeFundamental.v`, audited),
  with the cases at the Glue rules in `NbeFundGlue.v`. Next, (d4g)
  completeness of readback up to the placeholders, after C1c's
  `NbeCompleteness.v`.
- 2026-10-23: C2's Dec part (d4g) landed, concluding (d4): completeness
  of normalization by evaluation up to the placeholders
  (`NbeCompleteness.v`, audited), from `cfundamental` at the identity
  substitution of dimensions. Next, (d5): the comparison of readbacks
  that compares a Glue type's parts, and a `glue`'s, by the readbacks
  at the faces of its cofibration, and its completeness. C2's Cons by
  route (ii) of the decision of 2026-10-22 waited only on this
  completeness, and is now startable, as C1c's `ConsistencyNbe.v`;
  being earlier in the row than Dec, it comes first.
- 2026-10-23: C2's Cons landed by route (ii) of the decision of
  2026-10-22: consistency from `nbe_complete` (`Consistency.v`,
  audited), as C1c's `ConsistencyNbe.v`. The files of route (i),
  `Model*.v` (parts (c1) to (c3c)), stay audited but no cell names
  them; whether to keep them as a start on canonicity or remove them
  is left to a review of section 7. Next in the row: C2's Dec part (d5).
- 2026-10-23: finding, planning C2's Dec part (d5). Readback freezes
  what it reads into neutral terms: an argument at application, a
  motive and branches of `if`, a tube of the stuck `com`. A placeholder
  frozen there under a binder of a dimension (a `plam` argument whose
  line is a Glue type along `i = j`, `i` bound) has a cofibration over
  that bound dimension, which no change of stage reaches; so the
  comparison planned for (d5), on values at the faces of a Glue type's
  cofibration, cannot reach it, and two terms differing only there
  (`x p` and `x q`, with `p` and `q` paths differing only in their
  parts at `i = j`) would read back alike. The placeholder of
  `unglue`'s equivalence is harmless: a typed neutral fixes it, since
  equal Glue types have equal equivalences under the cofibration
  (`Injectivity.v`'s `glue_eq_inv`). That inversion also lets type
  equality be decided by recursion on the types, face by face at Glue
  types, so no comparison of type readbacks is needed.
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
- 2026-10-23: C2's Dec part (d5a) landed: readback writes the part of
  an element of a Glue type off its cofibration as the system of its
  readbacks at the faces (`Evaluation.v`'s `rbsys`), with its fuel,
  renaming and stage laws and its completeness (`NbeGlueGlue.v`'s
  `crbsys_agree`); `nbe_complete` and `consistency` stand unchanged.
  Next, (d5b): the decision of type equality by `Injectivity.v`'s
  `ty_eq_inv`, face by face at Glue types, given a decision of term
  equality; or first (d6), which (d5b) waits on for its terms.
- 2026-10-23: C2's Dec part (d5b1) landed: equality under cofibration
  hypotheses from the instances at the faces, and deciders under
  hypotheses from deciders under none (`FaceDecision.v`, audited).
  Next, (d5b2): the decision of type equality by `ty_eq_inv`, by
  recursion on the types, given a decider of term equality.
- 2026-10-23: C2's Dec part (d5b2) landed: the decision of type
  equality under no hypotheses from a decider of term equality, by
  recursion on the sum of the types' sizes through `Injectivity.v`'s
  inversion, Glue types face by face, and the injectivity of Π and Σ
  under the binder (`TypeDecision.v`, audited). Next, (d6): gluing for
  soundness, neutrals carrying their types, which (d7) needs for the
  decider of term equality that `ty_eq_dec_of` takes.
- 2026-10-23: finding, planning C2's Dec part (d6); it answers the
  open question of the decision of 2026-10-23 on readback: a Glue
  type's parts in a frozen `if` motive matter for soundness. With `x :
  Bool → Bool` and `p : isEquiv (λz. z)` in the context and `i` free,
  let `C(y) = Glue [i = 0 ↦ Bool, (λz. z, if y p p)] Bool`, `C'(y) =
  Glue [i = 0 ↦ Bool, (λz. z, if (x true) p p)] Bool`, `b = glue
  [i = 0 ↦ true] true`, `t = if_C (x true) b b` and `u = if_C' (x true)
  b b`. Both have type `C(x true)`, and `unglue t` and `unglue u` read
  back alike (the motives are read as `TGlue (ccanon (i = 0)) TBool
  abort Bool`), but `E_if` asks for `C ≡ C'`, which `glue_eq_inv`
  refutes, and no other rule relates them. Reading a motive's partial
  type and equivalence at the faces, as (d5a) reads a `glue`'s part,
  would need `cteq` to relate the equivalences as elements of their
  types, which its Glue clause does not (it relates their functions
  only), so that every law of `cteq` in (d3) and (d4) would change.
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
