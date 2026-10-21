# Backlog

Dated lines for work that is blocked or stuck, and for decisions the
map leaves open. Remove a line when the work it names lands.

- 2026-10-20: NumFuzz's Dec is blocked on an owner decision. A
  checker sound and complete for the typing of `NumFuzz/Typing.v`
  needs the type of each injection's other summand, which the syntax
  does not carry (the paper's algorithmic rule for `inl`, arXiv
  2405.04612v2, Fig. 10, p. 26, leaves it unexplained), and the types
  of let-bound and case-bound variables, whose monad grades can be
  constrained by their uses, so that taking the least grades is not
  complete; the `s > 0` premises of Let and Case also leave
  sensitivities with an infimum that no derivation attains. The paper
  proves only the soundness of its algorithm (Theorem 6.3, p. 27).
  Options: annotate injections and binders, as `lam` is, and decide
  with strict lower bounds; or a checker proved sound only, leaving Dec
  partial.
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
- 2026-10-19: deduplication, groups 1 to 61 done: the eight files of
  `MLTT` that do not mention terms are the library `LibLogRel`; the
  parts of `Syntax/Weakening.v` and `Syntax/Sections.v` that mention
  neither terms nor contexts are `LibLogRel/Syntax/RawWeakening.v` and
  `RenamingSections.v`; the relation `in_ctx` is
  `LibLogRel/Syntax/ContextAccess.v`; and the well-formed weakenings
  and their sections are `LibLogRel/Syntax/WellWeakening.v`, with the
  lemmas on them that mention only renaming in
  `WellWeakeningLemmas.v`, generic
  over the terms (a type in `Set`, its `Ren1` instance and the laws of
  `RenamingLaws.v`), which the systems instantiate by type inference
  and instance resolution; `context` is an abbreviation of `list term`,
  and the lemmas used in rewriting are named for each system's terms
  by abbreviations, since rewriting with a lemma whose instances are
  undetermined finds no match. The judgment classes and their
  notations are `LibLogRel/JudgmentNotations.v`, each class taking the
  terms as a parameter and named for them in each system's
  `Notations.v`; a field `Transitive (red_tm Γ A)` needs `Γ : context`
  written, or the relation's universe is not lowered to `Set`. The
  reserved notations of the logical relation are
  `LibLogRel/NotationsLogRel.v`, and the notations of
  `AutoSubst/Extra.v` that mention no terms are
  `LibLogRel/AutoSubst/SubstNotations.v`. The equations between
  substitutions, and between weakening and substitution, that mention
  no term constructor but the variables are
  `LibLogRel/Syntax/SubstLemmas.v` and `WeakeningSubstLemmas.v`,
  generic also over substitution, variables (`ids`) and the laws of
  `SubstitutionLaws.v`; the functions AutoSubst generates for each
  system's terms (`subst_term`, `upRen_term_term`, `up_term_term`) are
  passed as arguments, so that the statements name them as the
  systems' goals do. The tactic `renToWk` is `LibLogRel/RenToWk.v`,
  which each system's `GenericTypingRenToWk.v` applies to its
  `ren_term` and `upRen_term_term`. The judgments bundled with their
  side conditions, well-typed substitutions, context conversion and
  typing and conversion at a class are `LibLogRel/GenericJudgments.v`,
  and the classes themselves, `class`, are in `JudgmentNotations.v`.
  The packs of term equalities of the logical relation and their
  adequacy, shared by D1, D2 and D2-W, and the classes of access to
  their weak-head normal forms are `LibLogRel/LogRelPrelude.v`, and
  the properties of well-formed contexts, `WfContextProperties`, and
  the meta-conversion lemmas are `LibLogRel/GenericProperties.v`; the
  classes of `PropertiesDefinition.v` that mention no term constructor
  are `LibLogRel/PropertiesDefinition.v`, and the record `normalising`
  is `LibLogRel/NormalisationDefinition.v`; the bundles of a reduction with its
  weak-head normal form are in `GenericJudgments.v`, taking the
  normal-form predicates as arguments. The class `RedTypeProperties` and
  the lemmas on well-formed type reduction that need only it are
  `LibLogRel/RedTypeProperties.v`, with the universe and the untyped
  reduction as implicit arguments; each system names the class by an
  abbreviation taking the tag, since named arguments cannot follow an
  abbreviation, and a lemma whose conclusion is the untyped reduction,
  a variable there, is a hint only through `Hint Extern`. The fields of
  `RedTermProperties` that mention no term constructor are the class
  `RedTermBaseProperties` of `LibLogRel/RedTermBaseProperties.v`, with
  the lemmas that need only them; the bundle has it as a field, and
  each instance of `RedTermProperties` gives up those cases to an
  instance of it; likewise the fields of `ConvNeuProperties`, `ConvTypeProperties`
  and `ConvTermProperties` are the classes `ConvNeuBaseProperties`,
  `ConvTypeBaseProperties` (with the universe as an implicit argument)
  and `ConvTermBaseProperties` of `LibLogRel/ConvNeuBaseProperties.v`,
  `ConvTypeBaseProperties.v` and `ConvTermBaseProperties.v`, and those
  of `WfTypeProperties` and `TypingProperties` are the classes
  `WfTypeBaseProperties` and `TypingBaseProperties` of
  `LibLogRel/TypingBaseProperties.v`. The records of reducibility of
  neutral types and of neutrals, `neRedTy`, `neRedTmEq` and
  `NeNf.RedTmEq`, with `NeNf.conv_`, are `LibLogRel/LogRelNe.v`, which
  also exports the records' short names; each system's `Ne.v` names
  `neRedTy` for its universe and keeps the access to weak-head normal
  forms, whose proofs use its normal-form constructors. The polynomial
  packs of `Poly.v` are `LibLogRel/LogRelPoly.v`, generic also over
  substitution and variables, which the systems' records reach by
  instance resolution: their fields read `ρ >> ids` where the systems
  wrote `ρ >> tRel`, and the callers of `whredL0` and `whredR0` name
  `isType`, since a tactic argument runs before unification finds it.
  The type levels and the records of reducibility of the universe of
  `Universe.v` are `LibLogRel/LogRelUniverse.v`, with the weak-head
  normal types declared `term -> Set` so that `URedTm` stays in `Set`;
  each system names the records for its universe and normal types and
  keeps the access to weak-head normal forms and `level_unique`, a
  headline theorem, since a library has none of its own. The
  reducibility of Π types of `Pi.v` is `LibLogRel/LogRelPi.v`, with Π,
  λ and application as implicit arguments; each system names its
  definitions by abbreviations and keeps the access to weak-head normal
  forms, and writes the library's name, with named arguments, where it
  gives a universe instance, which an abbreviation cannot take. The
  records of reducibility of the empty type of `Empty.v` are
  `LibLogRel/LogRelEmpty.v`, with the empty type as an implicit
  argument, and those of the natural numbers of `Nat.v`, with their
  schemes, are `LibLogRel/LogRelNat.v`; each system keeps
  `NatRedEqInduction`, a headline theorem, built from the library's
  combined scheme with the terms and constructors named. The
  reducibility of Σ types of `Sig.v`, shared by D2 and D2-W, is
  `LibLogRel/LogRelSig.v`, with Σ, pairs and projections as implicit
  arguments; a file that imported the system's module `SigRedTmEq` for
  the records' fields imports them from the library's module by name,
  since importing all of it would hide the abbreviations. The
  reducibility of identity types of `Id.v`, also shared by D2 and D2-W,
  is `LibLogRel/LogRelId.v`, with the identity type and reflexivity as
  implicit arguments; each system keeps `IdPropEq_isId`. The reserved
  notations for identity types are in `LibLogRel/NotationsLogRel.v`,
  and D2 and D2-W have no `NotationsLogRel.v` of their own. The logical
  relation of `Def.v`, shared by D2 and D2-W, and its closure by levels
  are `LibLogRel/LogRelDef.v`, whose term formers are
  instance arguments of the classes of `LibLogRel/TermFormers.v`; each
  system's `Def.v` gives its formers by `Hint Extern` instances that
  return the constructor itself, so the elaborated terms are those an
  abbreviation would give, and the systems write `LogRel@{i j k l}`
  with the library's name unchanged; the folding lemmas, at first left
  in the systems, are now `LibLogRel/LogRelFold.v` (below). The records
  `PolyRed` and `ParamRedTy` of `Helper.v`, with `PiRedTy`, `SigRedTy`,
  `LRPi'` and `LRSig'`, are `LibLogRel/LogRelHelper.v` in the same way;
  each system's `Helper.v` keeps `instKripke`, the notations for terms
  at Π and Σ types and the access to weak-head normal forms. The record
  `IdRedTy` of `HelperSigId.v`, with `IdRedTmEq`, `IdPropEq` and
  `LRId'`, is `LibLogRel/LogRelHelperId.v`; each system's module
  `IdRedTy` keeps `whredL`, `whredR` and `outTy` beside the library's.
  The well-typed functions and pairs in weak-head normal form,
  `isWfFun` and `isWfPair`, shared by D1 (functions only), D2, D2-W,
  D3 and D5, are `LibLogRel/WellTypedForms.v`; each system's
  `GenericTyping.v` gives the term formers by instance, D2's and
  D2-W's for the logical relation too, and keeps the notations of
  reduction to weak-head normal form, which name its `isType` and
  `whnf`. The classes `WfTypeProperties` and `ConvTypeProperties` of
  D2 and D2-W are `LibLogRel/SigIdTypeProperties.v`, and
  `ConvTermProperties` is `LibLogRel/SigIdConvTermProperties.v`, named
  in each system as the base classes are; their fields that mention a
  former are `gen_typing` hints under a pattern. `TypingProperties` is
  `LibLogRel/SigIdTypingProperties.v` in the same way, with D2-W's
  typing of `tIdElimComp` a class of its own, `TypingIdElimCompProperties`,
  in its bundle. The fields of `ConvNeuProperties` but J's are
  `LibLogRel/SigIdConvNeuProperties.v`, and each system keeps its
  neutral conversion of J as `ConvNeuIdElimProperties`; the fields of
  `RedTermProperties` but J's reductions are
  `LibLogRel/SigIdRedTermProperties.v`, and D2 keeps J's reductions as
  `RedTermIdElimProperties`. The property classes left in D2 and D2-W
  are their J cases, which differ. The lemmas of D2's and D2-W's
  `GenericConsequences.v` are `LibLogRel/SigIdGenericConsequences.v`,
  but `redtmwf_appwk`, which renames a Π type and stays in each
  system. The determinism lemmas of `GenericDeterminism.v` of D1, D2
  and D2-W but the headline theorem `redtmwf_det` are `LibLogRel/GenericDeterminism.v`, with the facts of
  untyped reduction they use the class `WhRedLaws`, of which each
  system gives an instance. The derived rules of `GenericDerived.v`
  of D2 and D2-W that compute no renaming or substitution through a
  term former are `LibLogRel/SigIdGenericDerived.v`; the others, and
  `GenericDerivedComp.v`, need laws of renaming and substitution
  through the formers, which no library class states yet. The
  embedding and induction principles of the logical relation shared by
  D2 and D2-W, with the tactics `indLR` and `caseLR`, are
  `LibLogRel/LogRelInduction.v`. The access to weak-head normal forms
  of the reducibility of the universe, neutral types, natural numbers
  and the empty type, shared by D2 and D2-W, is
  `LibLogRel/LogRelWhRedTy.v`, with the facts of normal types it uses
  the class `WhTypeLaws`, of which each system's `Prelude.v` gives an
  instance; its instances of `WhRedTyRel` are hints that refine, since
  resolution does not unfold the classes of the formers. The access at
  the terms of the universe, neutral types and the empty type, and of
  neutrals at any type, is `LibLogRel/LogRelWhRedTm.v`, whose hints
  match the class alone, since goals name the relation through the
  logical relation's packs. The access at Π, Σ and identity types is
  `LibLogRel/LogRelWhRedTyHelper.v`, with three more fields of
  `WhTypeLaws`, and the access at the terms of natural
  numbers, Π, Σ and identity types is `LibLogRel/LogRelWhRedTmHelper.v`,
  with the facts of normal terms it uses the class `WhTermLaws`, of
  which each system's `Helper.v` gives an instance; D1's stays in D1.
  Escape, with the access to weak-head normal forms of the whole
  relation (`whredTyLR`, `whredTmLR`, `whredL_conv`), is
  `LibLogRel/LogRelEscape.v`; each system restates `escapeTm`, a
  headline theorem, and keeps its inversion principles, which match on
  its term constructors. The irrelevance of the relation at Σ and identity
  types, shared by D2 and D2-W, is
  `LibLogRel/LogRelIrrelevanceSigId.v`; each system restates `irrΣ`
  and `irrId`, headline theorems. The inversion by the head of a weak-head
  normal type is `LibLogRel/LogRelInversion.v`, with the heads the
  inductive `TypeHead` and the class `TypeHeadLaws`, whose function
  `tyHeadOf` each system's `Inversion.v` defines by matching on its
  `isType`, so that inversions still compute on its constructors; each
  system keeps `invLRU` to `invLRId`, which use its untyped reduction's
  reflexivity. A class that mentions the logical relation would not
  do: a section variable has one universe instance, and irrelevance
  uses the relation at several. The folding lemmas of `Def.v` are
  `LibLogRel/LogRelFold.v`, each system restating `redTyRecFwd`, and
  the rest of `Irrelevance.v` is `LibLogRel/LogRelIrrelevance.v`, each
  system restating `irrLR` and `cumLR`; where a case analysis needs
  the head of an inversion, the library rewrites it by the tactic
  `invLRHead`. Definitions in a section whose context has the
  normal-form predicates gain their universes, so `cum` and `irr` are
  in a section with only the judgments. Symmetry is
  `LibLogRel/LogRelSymmetryLemmas.v`, `LogRelSymmetrySigId.v` and
  `LogRelSymmetry.v`, each system restating `symLRΣ`,
  `symLRId` and `symLR`; the record `sym` is likewise in a section with
  only the judgments, and the lemmas name its instance `sym@{i j k l v}`,
  or `v` collapses to `k`. Instance resolution does not find symmetry of
  conversion at a former such as `U` or `Nat`, whose type is a class,
  so the file gives it by local hints. Transitivity is
  `LibLogRel/LogRelTransitivityLemmas.v`,
  `LogRelTransitivityLemmasSigId.v` and `LogRelTransitivity.v`, each
  system restating `transLRΣ`, `transLRId` and `transLR`; the
  inversions on zero, successor and reflexivity go through the class
  `TermFormerLaws` (`LibLogRel/TermFormerLaws.v`), which each system
  instantiates in its `Helper.v`. A `subst` or `rewrite` that needs a
  dependent rewriting scheme fails in a polymorphic section unless
  `Stdlib.EqdepFacts` and `Equations.Prop.EqDecInstances` are loaded
  first. The consequences of transitivity are
  `LibLogRel/LogRelTransitivityConsequences.v`, with local instances;
  each system declares `perLRTy`, `perLRTm` and `iperLRTm` and
  re-exports `TypeHeadLaws_term` from its `TransitivityConsequences.v`,
  since the library's lemmas cannot be used without it. The closure
  under weak-head expansion is `LibLogRel/LogRelReductionLemmas.v`,
  each system restating `redSubstTmEq`, and the reduction of reducible
  types and terms to their weak-head normal forms is
  `LibLogRel/LogRelReduction.v`, each system restating `redTmFwd'`;
  `gen_typing` does not find the typing of `U`, `Nat` or `Empty` or of
  a reduct there, which the library's proofs give by name. What is left
  of `AutoSubst/Extra.v`,
  `Syntax/WeakeningLemmas.v` and `WeakeningSimpl.v` mentions term
  constructors or AutoSubst tactics, and the files after them need the
  typing judgments made generic.
  Ignoring header and import lines, `Syntax/All.v`,
  `AutoSubst/AstNotations.v`, `GenericAll.v` and
  `GenericTypingRenToWk.v` are identical in D1, D2, D2-W, D3 and D5,
  and 113 of D2's 165 files, 15,964 lines, were identical in D2-W
  before group 3.
- 2026-10-19: owner decision (passed on by another session working
  for the owner): Loquat supports homotopy type theory, with univalence
  that computes and higher inductive types, through a cubical branch,
  section 7 of the map (rows C1 to C4, Cartesian cubical type theory),
  beside the axiomatic route of D4 and D5, which stays. The branch does
  not depend on D3; D3's startable cells stay ahead of it, but it does
  not wait for all of D3. C1's Norm is research and waits on the
  experiment "Cubical normalization" in the map.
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
  and the names `D4Context` and `D5Context` changed. A shared copy, in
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
- 2026-10-20, owner request (relayed by another session working for
  the owner), item 1 of five process changes drawn from a review of
  the whole history, landed in the order 1, 2, 3, 5, 4, one commit
  each, ahead of other work: reviews and their fixes
  (`docs/process/reviewing.md`). A review takes the part with the most
  commits touching it since its last review, not the one reviewed
  longest ago; after a review with no findings, the interval before
  the next one doubles; a fix for a duplicate or a wrong cell greps
  every sibling (D1, D2, D2-W, D3, D4, D5 and LibLogRel) and fixes
  every instance in one batch; if coherence defects are numbered, they
  are never renumbered, and commit subjects cite their IDs. Evidence:
  reviews d987d8b, 6cfb8f6 and 3f0d0fb found nothing; fixes 7fb44af
  and e3c2a47 left siblings' copies for 78df8ac and 191da52.
- 2026-10-20, owner request (relayed in the same way), item 2: a
  duplicate check at landing. `scripts/check_standards.sh` fails when
  a declaration name is defined in two files, or when two files are
  identical apart from their headers and imports, with intended
  exceptions marked explicitly; the standards say that a new variant
  imports or extends the library and never copies a sibling; the
  writing workflow gains a step: before writing a helper lemma, search
  for its statement with `Search`, LibLogRel first. Evidence: about 83
  commits copied LogRel-Coq into D1, D2 and D2-W and then moved the
  copies into LibLogRel; 64b46f1 found 17 D5 files that were D3's but
  for their headers, and 39524ad found HoistLetIn stated three times.
- 2026-10-20, owner request (relayed in the same way), item 3: the map
  becomes checkable, followed by one cleanup commit. A row's notes over
  the map's "Notes" limit fail `make verify`; a script checks that every
  present cell names audit entries that exist (Stab needs typing_ren:
  ba5822c, 710a8c9, e154fd7, bc125ca); a row that inherits from
  another, as D4 and D5 do from D3, is flagged when a base cell is
  ahead of it (fixed twice by 616f0a8 and a59dd8a). Evidence: D3's
  notes regrew within hours of 99b6c03, and section 7's are over the
  limit.
- 2026-10-20, owner request (relayed in the same way), item 5, landed
  after item 3: every `Defined.` carries a comment on its line saying
  why the proof stays transparent, as
  `Defined. (* computes: the checker's Dec reduces through it *)`;
  `docs/standards/proofs.md` says so, `scripts/check_standards.sh`
  fails on a `Defined.` without one, and one cleanup commit turns each
  `Defined.` into `Qed.` or gives it its comment, with the computing
  examples and the evaluated checkers still passing.
- 2026-10-20, owner request (relayed in the same way), item 4: stop
  restating progress in files. Progress and status lines leave this
  backlog, such as the deduplication line's "groups 1 to N", which 62
  LibLogRel commits rewrote; `git log` records progress.
- 2026-10-19, reported by a session: `scripts/check_assumptions.sh`
  exits without printing anything when an audit file fails to compile.
