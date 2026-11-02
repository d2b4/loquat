# Plan: a shared cubical library

A library `LibCubical`, generic over the terms, for what the cubical
rows (section 7 of the map) restate from each other, as `LibLogRel` is
for the ladder. Moved from the backlog on 2026-10-23 with the owner's
decision of that date ([decisions.md](../process/decisions.md)); the
two entries below are as the backlog had them. Its parts rank as the
ladder's deduplication does (decision of 2026-10-22 under the
reversible-decision rule, in `decisions.md`). Delete this file in the
batch that lands its last part.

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
- 2026-11-01: checked while planning (s1), in scratch files outside
  the repository. In C4, `ContextLaws.v` (153 body lines) and 117 of
  `SubstLaws.v`'s are laws derived from the inductions, 55 of
  `SyntaxLaws.v`'s; the rest are the inductions over each row's
  syntax. A lemma generic over a class does not rewrite a goal stated
  with the row's own operation (`rewrite` finds no subterm matching the
  class's projection, also with `T := ty` given, and with `Keyed
  Unification` and `Declare Equivalent Keys`); restating each statement
  in every row would leave only the proofs shared, one to four lines
  each. A lemma of a `Section` over the operations and their laws as
  variables, applied to the row's (`Definition x := gen lib_x`, with a
  local notation `gen` supplying the arguments), has the row's own
  statement and rewrites; a module functor works too, but its module
  type needs `Parameter`, which the standards forbid in `theories/`.
  Not decided: `ContextLaws.v` inducts on and inverts each row's
  `in_ctx` and states `ren_ok`, so sharing it needs the context's
  membership generic, or its constructors and inversion as hypotheses.
- 2026-11-02: (s1) split into (s1a) the laws of `SubstLaws.v` derived
  from its inductions, (s1b) those of `SyntaxLaws.v`, (s1c)
  `ContextLaws.v` and `CtxConv.v`, each over C1c to C4. (s1a) landed
  with `LibCubical/TermSubst.v`, by the technique of the entry above:
  a `Section` whose every lemma takes all its variables (`Default Proof
  Using "All"`), the row's definitions given as equations it proves by
  `eq_refl`, and each row taking a lemma as `Definition x := gen x`.
  (s1b) and (s1c) are left.
- 2026-11-02: (s1b) landed with `LibCubical/DimSubst.v`, the eleven
  laws of `SyntaxLaws.v` derived from its inductions, by the same
  technique, generic over C1a's dimension terms too, with C1a's
  computations and laws of them as arguments, since a library imports no
  system (`docs/standards/systems-and-layers.md`). (s1c) is left. The
  parts (s2) to (s4), stated over C1a's cofibrations and entailment, need
  those generic too, or C1a's interval moved into a library first.
- 2026-11-02: (s1c) landed with `LibCubical/Contexts.v`, the laws of
  `ContextLaws.v`, by the same technique; a row's `in_ctx` is an
  argument given by its constructors and induction principle, and the
  inversions become one induction. `CtxConv.v` states judgments, so it
  moves to (s2), which is over the typing judgments. (s1) is done; (s2)
  to (s4) are left.
- 2026-11-02: (s2) split into (s2a) `CtxConv.v` and (s2b) the files
  the sizing names for (s2). (s2a) landed with
  `LibCubical/UnifierInst.v`, by the same technique, its section over
  the row's judgments as variables and the rules and laws its proofs
  use as hypotheses, and over C1a's cofibrations, their order and
  unifiers; the rows restate the headline theorems and prove them by
  the library's, and keep `in_ctx_wf`, which inverts their `wf_ctx`.
  (s2b) to (s4) are left.
- 2026-11-02: (s2b) split into (s2b1) `KanSystems.v`, (s2b2)
  `KanTyping.v`, (s2b3) `FillTyping.v` and `ComPathTyping.v`, (s2b4)
  `ComPiSigmaTyping.v`, each over C1b, or C1c, to C4. (s2b1) landed with
  `LibCubical/KanSystems.v`, by the same technique, its section over
  C1a's dimensions, cofibrations and entailment, with the rules of
  entailment it uses as hypotheses, and over the row's path types, path
  application, systems and judgments; C1b imports `LibCubical` from
  this part. Each row keeps its `hyp` tactic, and C1c to C4 their
  `tm_eq_cof_le`, which other files use. (s2b2) to (s4) are left.
- 2026-11-02: (s2b2) landed with `LibCubical/KanTyping.v`, by the same
  technique, its section over C1a's dimensions, substitutions and
  cofibrations and the row's judgments, with the row's `kan_ok`,
  `com_path_cof` and `com_path_tube` as arguments given by their
  equations, C1a's computations on `dshift`, `dins1` and `dswap` as
  hypotheses proved by `eq_refl`, and `split3_typed` and `split3_ends`
  as hypotheses. Two pointwise laws of `dins1`, `dswap` and `dpin1`
  moved into C1a's `Unifiers.v`. Each row keeps its definitions and its
  `dext` tactic, which other files use. (s2b3) to (s4) are left.
- 2026-11-02: (s2b3) split into (s2b3a) `FillTyping.v` and (s2b3b)
  `ComPathTyping.v`, each over C1c to C4 (C1b's `ComPathTyping.v` is an
  earlier form, and C1b has no `FillTyping.v`). (s2b3a) landed with
  `LibCubical/FillTyping.v`, by the same technique, with the row's
  `fill`, `coe` and `kan_ok` given by their equations, and its
  `fill_dsubst1`, `kan_ok_dsubst` and `has_ty_kan` as hypotheses; C1a's
  `Syntax.v` gains the pointwise law of `dup dshift` at `dvar 0`.
  (s2b3b), (s2b4), (s3) and (s4) are left.
- 2026-11-02: (s2b3b) landed with `LibCubical/ComPathTyping.v`, by the
  same technique, over C1c to C4. The rows' `dext` steps are C1a's
  pointwise laws of its substitutions, added to its `Syntax.v`, and their
  computations through the tube's and the base's term formers are
  hypotheses proved by `eq_refl`; the rows restate the two audited
  theorems and prove them by the library's. C1b's `ComPathTyping.v`,
  an earlier form with its own proofs, is left. (s2b4), (s3) and (s4)
  are left.
- 2026-11-02: (s2b4) landed with `LibCubical/ComPiSigmaTyping.v`, by the
  same technique, over C1c to C4. Its section takes no dimension
  substitution: the row's computations of `ty_dsubst1` and `tm_dsubst1`
  through Π, Σ, application and the projections, and of renaming
  through Π, are hypotheses proved by `eq_refl`, as are the equations of
  `com_sigma`, `com_pi`, `coe` and `kan_ok`; `FillTyping.v`'s lemmas are
  hypotheses. Each row keeps `ty_dsubst1_subst1` and
  `ty_subst_scons_shift`, laws of its own syntax that the library takes
  and other files use. (s2) is done; (s3) and (s4) are left.
- 2026-11-02: (s3) split into (s3a) `EquivTyping.v`, (s3b)
  `FiberTyping.v`, (s3c) `GlueTyping.v` and `WeakGlueTyping.v`, (s3d)
  the `ComGlue*.v` files, each over C2 to C4. (s3a) landed with
  `LibCubical/EquivTyping.v`, by the same technique, its section over
  C1a's cofibrations and the row's judgments, with the row's
  `contractible`, `hfiber` and `equiv` given by their equations; each row
  keeps `judg_wf_ctx`, `wf_ty_wf_ctx`, `ty_eq_weaken` and
  `ty_eq_dshift`, which induct on or come from its judgments and which
  other files use. (s3b) to (s4) are left.
- 2026-11-02: (s3b) landed with `LibCubical/FiberTyping.v`, by the same
  technique, over C2 to C4, with the row's `contractible`, `hfiber`,
  `equiv`, `equiv_fun`, `contr_extend`, `glue_to_fiber`, `hcom` and
  `kan_ok` given by their equations, and its dimension shift through
  path types as an equation with the row's `ty_dsubst (dup dshift)` as
  an argument. The laws of term substitution that the proofs use are
  hypotheses stated at the types they rewrite, which each row proves:
  `contr_path_ty`, `papp_shift_end` and `hfiber_path_ty`, as before, and
  `ty_subst1_pi_shift` and `equiv_contr_ty`, new. (s3c), (s3d) and (s4)
  are left.
- 2026-11-02: C1b's `SyntaxLaws.v`, `CtxConv.v` and `ComPathTyping.v`
  take the laws of `DimSubst.v` but `inst_inst`, the judgments at a
  unifier of `UnifierInst.v` and the two theorems of `ComPathTyping.v`
  by `gen`, as C1c's do, fixing the finding of the review f56f4ec.
- 2026-11-02: the paragraph on `LibCubical` in
  `docs/standards/systems-and-layers.md` restated by subject, naming no
  files, so that later parts need not change it, fixing the second
  finding of the review f56f4ec.
- 2026-11-02: (s3c) landed with `LibCubical/GlueTyping.v` and
  `LibCubical/WeakGlueTyping.v`, by the same technique, over C2 to C4,
  with the row's `equiv`, `equiv_fun`, `hfiber`, `hcom`, `wglue` and
  `kan_ok` given by their equations; the second component of `equiv`
  is an argument, so that `GlueTyping.v` takes no contractibility.
  Each row keeps `glue_inv`, which inducts on its typing, its `inc`
  tactic, which other files use, and `papp_shift_plam` and
  `tm_dsubst1_split`, which the library takes as hypotheses at C4's
  form (C4's β-law of paths has one more premise). (s3d) and (s4) are
  left.
- 2026-11-02: (s3d) split into (s3d1) `ComGlueTyping.v` and (s3d2)
  `ComGlueLaws.v`, each over C2 to C4 (`ComGlue.v` holds each row's
  definitions, and the `Gluing*` and `Nbe*` files read them in each
  row's model). (s3d1) landed with `LibCubical/ComGlueTyping.v`, by the
  same technique, with the row's `kan_ok`, `icom_glue` and `com_glue`
  given by their equations, and its dimension substitution through
  Glue types and `unglue` as equations proved by `eq_refl`. The
  library takes `entails_all_shift`, a law of C1a's entailment that the
  rows' gluing files use, as a hypothesis; since 2026-11-02 it is
  stated once, in C1a's `NormalEquiv.v`. (s3d2) and (s4) are left.
- 2026-11-02: (s3d2) left in the rows: its proofs compute through each
  row's term formers, so the library would take each computation as a
  hypothesis and add more lines than it removes (decision of that date
  in [decisions.md](../process/decisions.md)). (s4) split by file, in
  the order of their imports, each over C1c, or C2, to C3: (s4a)
  `OpenSubst.v`, then `OpenInstances.v`, `OpenIntro.v`,
  `OpenTypeEq.v`, `OpenTypeEqGlue.v`, `OpenGlueRules.v`,
  `OpenKanPath.v`, `OpenKanSigma.v`, `OpenKanPi.v`, `OpenTerms.v`,
  `OpenTermsPiSigma.v`, `OpenTermsGlue.v`, `OpenFiber.v` and
  `OpenWeakGlue.v`, the files that the `identical` exceptions of
  `scripts/duplicate-exceptions.txt` name. (s4a) landed with
  `LibCubical/OpenSubst.v`, by the same technique, its section over
  C1a's instances and the row's judgments and computability, with the
  row's `osub`, `subst_ok`, `dlift`, `up` and `scons` given by their
  equations, and its `in_ctx` by `in_here` and its induction principle,
  from which the library proves the inversion the rows took by
  `inversion`. C1c keeps its judgments at an instance, which C2 and C3
  state in `Restriction.v`, and C1b's `OpenSubst.v`, whose substitutions
  extend under the motive of `if` only, is left. The rest of (s4) is
  left.
- 2026-11-02: the paragraph on `LibCubical` in
  `docs/standards/systems-and-layers.md` names open computability as a
  subject, by subject and naming no files, fixing the second finding of
  the review 4b36a0f.
- 2026-11-02: (s4b) landed with `LibCubical/OpenInstances.v`, by the
  technique of (s4a), its section over C1a's instances and order of
  cofibrations and the row's judgments and computability, with the
  row's `dlift`, `up`, `osub`, `kan_ok` and `ocompfam`, and its
  computations through `var` and Π types, given by their equations.
  Each row keeps `ofund_ty`, which the library's `ocompfam_inst` takes
  unfolded, and `ocompty_bool_wf`, which names the row's booleans. Each
  row file is about 30 lines shorter, and the `identical` exceptions of
  the rows' copies stay, as (s4a)'s do. `OpenIntro.v` and the files
  after it are left.
- 2026-11-02: (s4c) landed with `LibCubical/OpenIntro.v`, by the
  technique of (s4a), its section over C1a's dimensions and the row's
  syntax, judgments and computability, with the row's `ty_dsubst1` and
  its computations through Σ and path types, pairs and abstractions
  given by their equations. Each row file is about 30 lines shorter,
  and the `identical` exceptions of the rows' copies stay.
  `OpenTypeEq.v` and the files after it are left.
- 2026-11-02: (s4d) landed with `LibCubical/OpenTypeEq.v`, by the
  technique of (s4a), over C2 and C3 (C1c has no `OpenTypeEq.v`), its
  section over C1a's instances and the row's judgments and
  computability, with the row's `scons`, `osub` and `ofund_ty`, and its
  computations of substitution through Π and Σ types, given by their
  equations. Its `osub_binder` extends the substitution's tail by its
  head with the row's `osub_scons`, so the library takes no induction
  on the row's membership of contexts. Each row keeps its example.
  `OpenTypeEqGlue.v` and the files after it are left.
- 2026-11-02: (s4e) landed with `LibCubical/OpenTypeEqPath.v` and
  `LibCubical/OpenTypeEqGlue.v`, split by subject from the rows'
  `OpenTypeEqGlue.v`, by the technique of (s4a), over C2 and C3, their
  sections over C1a's dimensions, cofibrations, entailment and
  instances and the row's judgments and computability, with C1a's
  computations of `dscons` and of `dsubst` at the endpoints, the row's
  `osub`, `ofund_ty` and `ofund_tm`, and its computations of
  substitution through path and Glue types, given by their equations,
  and the head of a satisfied context by `sat`'s definition; each row
  takes them by two notations, `gen_path` and `gen_glue`. Each row keeps its `ofund_tm`, which
  later files use. `OpenGlueRules.v` and the files after it are left.
- 2026-11-02: (s4f) landed with `LibCubical/OpenGlueRules.v`, by the
  technique of (s4a), over C2 and C3, its section over C1a's
  cofibrations and their entailment and the row's judgments and
  computability, with the row's computations of substitution and
  renaming through Glue types, `glue`, `unglue` and the application of
  an equivalence's function given by their equations, and its
  `stagewise` and `glue_ann` unfolded in the hypotheses that name them.
  `OpenKanPath.v` and the files after it are left.
- 2026-11-02: (s4g) landed with `LibCubical/OpenKanPath.v`, by the
  technique of (s4a), over C1c, C2 and C3, its section over C1a's
  dimensions, cofibrations and their entailment and the row's
  judgments and computability, with the row's `ocomp_on`, `kan_comp`
  and `kan_ok`, and its computations of substitution through path
  types, `com` and the tube and base of `com_path`, given by their
  equations. The pointwise laws of dimension substitution that the
  rows' proofs computed by `cbn` are lemmas of a new C1a file,
  `KanPathSubst.v`.
  Each row keeps `dctx_ins1`; C1b's `OpenKan.v`, whose `ocomp_tm_eq`
  takes no computable type, keeps its own tube lemma.
  `OpenKanSigma.v` and the files after it are left.
- 2026-11-02: (s4h) landed with `LibCubical/OpenKanSigma.v`, by the
  technique of (s4a), over C2 and C3 (C1c's `OpenKanSigma.v` asks `com`
  at smaller types, not at the types no larger than either component,
  and stays), its section over C1a's dimensions, cofibrations and their
  entailment and the row's judgments and computability, with the row's
  `ocomp_on`, `kan_comp`, `kan_ok` and `fill`, and its computations of
  substitution through Σ types and projections, given by their
  equations; the lemmas the rows state at the empty cofibration context
  (`kan_ok_fill`, `fill_tube`, `wf_ctx_dshift`) are hypotheses at it,
  which the rows supply by applying theirs to `[]`. `OpenKanPi.v` and
  the files after it are left.
- 2026-11-02: (s4i) landed with `LibCubical/OpenKanPi.v`, by the
  technique of (s4a), over C1c, C2 and C3 (C1c's file keeps its
  `ocomp_com`), its section over C1a's dimensions, cofibrations and
  their entailment and the row's judgments and computability, with the
  row's `ocomp_on`, `kan_comp` and coercion, its computations of
  substitution through Π types and application, and the irrelevance of
  `kan_ok` to the target of `com`, given by their equations; the row's
  `ocomp_fill` is a hypothesis, so C1c's, which stays in its row,
  serves as C2's and C3's do. `OpenTerms.v` and the files after it are
  left.
- 2026-11-02: (s4j) landed with `LibCubical/OpenTerms.v` and
  `LibCubical/OpenTermsBool.v`, split by subject from the rows'
  `OpenTerms.v`, by the technique of (s4a), over C2 and C3, their
  sections over C1a's cofibrations, entailment and instances and the
  row's judgments and computability, with the row's `osub`, `ofund_ty`,
  `ofund_tm` and `up`, and its computations of substitution through
  path types, booleans, variables, `if` and systems, given by their
  equations; the row's normal forms at `bool` are a predicate on terms,
  with `nf_true` and `nf_false` as hypotheses. Each row keeps its
  example. `OpenTermsPiSigma.v` and the files after it are left.
- 2026-11-02: (s4k) landed with `LibCubical/OpenTermsPiSigma.v` and
  `LibCubical/OpenTermsPathCom.v`, split by subject from the rows'
  `OpenTermsPiSigma.v`, by the technique of (s4a), over C2 and C3,
  their sections over C1a's cofibrations, entailment and instances and
  the row's judgments and computability, with the row's `kan_ok`,
  `ocomp_on`, `osub`, `ofund_ty` and `ofund_tm`, and its computations
  of substitution and renaming through Π, Σ and path types, their terms
  and `com`, given by their equations; the row's `ocomp_com` is a
  hypothesis. Each row keeps its example. `OpenTermsGlue.v` and the
  files after it are left.
- 2026-11-02: (s4l) landed with `LibCubical/OpenTermsGlue.v`, by the
  technique of (s4a), over C2 and C3, its section over C1a's
  cofibrations, their entailment and order and the instances that
  satisfy them and the row's judgments and computability, with the
  row's `ofund_ty` and `ofund_tm`, and its computations of substitution
  through Glue types, `glue`, `unglue` and the application of an
  equivalence's function, given by their equations; the row's
  `osub_dstage`, `ofund_ty_stage`, `ocomp_glue_intro` and
  `ocomp_unglue_any` are hypotheses. The rows' judgments under a
  cofibration, which nothing else used, are the library's local
  lemmas. Each row keeps its example. `OpenFiber.v` and
  `OpenWeakGlue.v` are left.
- 2026-11-02: (s4m) landed with `LibCubical/OpenFiber.v` (the fiber
  type, `com` in it and `glue_to_fiber`) and `LibCubical/OpenContr.v`
  (systems, contractions, an equivalence's contraction and
  `contr_extend`), split by subject from the rows' `OpenFiber.v`, by
  the technique of (s4a), over C2 and C3, their sections over C1a's
  dimensions and cofibrations and the row's judgments and
  computability, with the row's definitions of the fiber, of
  contractions, equivalences, `glue_to_fiber`, `contr_extend`,
  `ocompfam`, `ocomp_on` and `kan_comp`, and its computations of
  substitution through Σ, Π and path types, `tsplit`, application and
  the second projection, given by their equations. The laws of the
  fiber's path type under dimension substitution and renaming are the
  second components of the row's `ty_dsubst_hfiber` and
  `ty_ren_hfiber`, and the judgments at the empty cofibration context
  the rows' rules taken there. Each row file is about 50 lines
  shorter. `OpenWeakGlue.v` is left.
