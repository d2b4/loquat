# Generic files on the D-ladder

Done on 2026-11-19, in its budget of two batches. The experiment of the
owner's decision of 2026-11-19 on which mechanism new library code
uses (item 7, [`../process/decisions.md`](../process/decisions.md)),
run in the refactoring slot before part (p5) of
[`../plans/cubical-reuse.md`](../plans/cubical-reuse.md). Both batches
work on scratch trees outside the repository; no file under
`theories/` changes. The verdict for (p5) is at the end of the
measures.

## Question

Part (p4) measures the two mechanisms, sections over classes and
functors over module types, on the cubical libraries only. This
experiment gives (p5) evidence from `LibLogRel`'s side: what it costs
to state D3's and D5's per-system instance files once, as functors over
module types that state each field once, per former, with each system
supplying rows. The files: D3's and D5's
`Validity/Introductions/Empty.v`, `Validity/Introductions/Nat.v` and
`LogicalRelation/Introductions/Pi.v` as functors, and
`Algorithmic/DeepNormalisation.v` by class dispatch over one eliminator
per system.

Outcomes, and what each informs: if the functors build with the
systems' downstream files unedited, at fewer hand-written lines than
the two copies, with no field repeated and nothing the standards
reject, module types are a candidate convention for `LibLogRel` at
(p5); if the fields multiply per file, the rows repeat across systems,
or the build order forces edits, that weighs against them for
`LibLogRel`, whatever (p4) finds for `LibCubical`. The verdict is the
owner's, at (p5); this note reports.

What the small set leaves out: the files are the per-system instances
of `LibLogRel` sections, whose proofs only apply a library lemma, so
they show the cost of the rows and of quantifying over a system's
bundle of judgment properties, not the cost of moving a proof that
cases on a system's syntax (the fourth file is that test). D4 and the
other rungs are not converted.

Budget: two batches (owner decision, item 7).

## Method

The scratch tree is `git archive` of `6bd254ed` with the repository's
`_build` copied beside it, built with the repository's switch. Batch 1
converted `Validity/Introductions/Empty.v` in D3 and D5:

- `LibLogRel/ValidityRowBase.v`: a module type `Base` of what every
  former's row shares: the terms and their renaming and substitution
  laws, the Π formers and the universe with their laws, the system's
  bundle of judgment properties (`GTP`, D3's and D5's class
  `GenericTypingProperties`, as a field of the eight judgment classes
  `LibLogRel` already states), its projection to the context
  properties, the reducibility relations (`RedTyEq`, `RedTmEq`) and
  their two law classes, and the universes' reducibility. Every field
  that depends on the judgments takes the judgment instances and the
  bundle as explicit arguments, so each system's lemma, stated in a
  section over `GenericTypingProperties`, is a field's value as it is.
- `LibLogRel/ValidityIntroEmptyRow.v`: a module type `EmptyRow` over
  `Base` (the empty type, its code, its eliminator, their substitution
  equations, and its four reducibility lemmas) and a functor `Make`
  whose section over the judgment instances states the file's three
  theorems once, each proof the library lemma applied to fields.
- Each system's `Validity/Row.v`: modules `RB <: Base` and
  `RE <: EmptyRow RB` naming its own constants and lemmas.
- Each system's `Validity/Introductions/Empty.v`: a short header and
  `Include ValidityIntroEmptyRow.Make Row.RB Row.RE.`

The text of the module types, D3's row and the stub is in the appendix.

## Measures (batch 1: `Validity/Introductions/Empty.v`)

- Fields: `Base` 24 (17 for the terms and their laws, 7 for the
  judgments' bundle and the relation), `EmptyRow` 10. No field is
  declared twice. Two fields belong to no single former: the
  eliminators' law class `ElimLaws` covers the empty type's and the
  natural numbers' eliminators together, so `HasNatElim` and
  `ElimLaws` sit in `EmptyRow` and would be needed again by `Nat.v`'s
  row (measure (c) below).
- Repeats: each field is given once per system row, so 34 definitions
  in each of D3's and D5's `Row.v`; D5's row is D3's with the
  directory renamed, since the two systems name their constructors,
  instances and lemmas alike.
- Hand-written non-blank lines (without headers): before, 33 in each
  system's `Empty.v`, 66 in all. After, 55 (`Base`) + 59 (`EmptyRow` and
  `Make`) + 54 + 54 (rows) + 3 + 3 (stubs) = 228. `Base` is shared by
  the later files; without it, 173 against 66.
- Compile attempts: 9 to a green build of D3, D5 and every importer.
  Four failed: an instance used before the `Existing Instance` of the
  field it needs (declared after each field instead); a binder named
  `e` shadowing a judgment instance named `e` in a field's statement;
  instance resolution unable to find the relation's laws from the
  bundle (`GTP` is a field, not a class, so `Make` passes the laws by
  name); a missing import in the row.
- `Print Assumptions`: `scripts/check_assumptions.sh` on the scratch
  tree, with both stubs in place: all 2956 headline theorems closed.
  The audit names none of the converted theorems; they are reached
  through the fundamental lemmas it names.
- `scripts/check_standards.py` on the scratch tree: the two library
  files declare parameters, which the standards allow only in module
  types under `LibCubical` (owner decision of 2026-11-13), so the
  convention needs the same allowance for `LibLogRel`; D3's and D5's
  `Row.v` are reported identical apart from their header and imports,
  a new identical pair, which needs an owner decision under the freeze
  of `scripts/duplicate-exceptions-other.txt`; the stubs are not
  reported; the new files lack ledger rows, as scratch files do.
- (a) Audited statements under a system's path: none of the file's
  theorems is named in an audit file, so the version supplies no audit
  line.
- (b) Build order: each row sits in `Validity/`, after the
  `LogicalRelation` files whose lemmas it names, and each stub requires
  only its row and the functor's file; no other file was edited, and
  no importer of the stubs changed.
- (c) Fields of no single former: `HasNatElim` and `ElimLaws`, above.
- (d) `.vo` sizes: D3's `Empty.vo` 8447 bytes before, 8361 after, plus
  its row 12883; D5's 8399 and 8342, plus 12843; the library files 9503
  (`Base`) and 24709 (`EmptyRow`). No build failed or fell back to
  fewer jobs.

## What broke or surprised (batch 1)

- Quantifying over a system's bundle as a field works without packing
  it: with the eight judgment instances and the bundle as the field's
  arguments, the included theorems have the same binders as the
  systems' own, and the systems' importers, which find the instances by
  resolution, built unchanged.
- The rows are copies. D3 and D5 share their constructors' and
  lemmas' names, so the row the functor asks for is the same text in
  both, and the standards' identical-pair check, which the functor was
  to take off the two `Empty.v`, now finds the pair in the rows.
- For one file of 33 lines the rows cost more than the copy they
  replace; whether `Base` and the rows pay for themselves depends on
  how many of their fields the next files reuse, which batch 2 measures.

## Method (batch 2)

The scratch tree is `git archive` of `2a7c9cd3` with the repository's
`_build` copied beside it; batch 1's files were rewritten from the
appendix. On top of `Base` and `EmptyRow`:

- `Validity/Introductions/Nat.v`: `LibLogRel/ValidityIntroNatRow.v`, a
  module type `NatRow` over `Base` and `EmptyRow` and a functor `Make`
  stating the file's eight theorems once; each system's
  `Validity/RowNat.v` (`RN <: NatRow RB RE`); the stub includes
  `Make Row.RB Row.RE RowNat.RN`.
- `LogicalRelation/Introductions/Pi.v`: `LibLogRel/LogRelIntroPiRow.v`,
  a module type `PiRow` over `Base` and a functor `Make` stating the
  file's five theorems; each system's `LogicalRelation/RowPi.v`
  (`RP <: PiRow RB`), which also takes the file's lemma
  `prod_red_inj`, whose proof cases on the system's terms (by
  `injection`); the stub re-exports it by a notation and includes
  `Make Row.RB RowPi.RP`.
- `Algorithmic/DeepNormalisation.v` by class dispatch:
  `LibLogRel/DeepNormDispatch.v` declares a class `AlgoConvDNorm` (the
  two projections of a system's eliminator that the corollaries read)
  and states the two corollaries once, in a section over completeness
  and reflexivity of declarative conversion; each system keeps its
  eliminator (`algo_conv_dnorm`, by `AlgoConvInduction` and `now
  econstructor`), declares the instance, and proves its corollaries by
  the generic ones. The text is in the appendix.

## Measures (batch 2)

- Fields. `NatRow` 22: the three formers, the code, the successor
  case's type and its law class, five substitution equations, five
  rules of the relation, two reductions of the recursor, and four
  lemmas of other validity files (Π types, arrows, application,
  expansion), quantified over the bundle like the rest. `PiRow` 22:
  the relation `LogRel` itself; a second projection of the bundle
  (`ConvTypeBaseProperties`, beside `Base`'s `wfc_prop`); four
  conversions between `Base`'s relation and `LogRel`; eight laws of
  `LogRel` (symmetry, transitivity, escape for types and terms, the
  variable, the relation read from a type, irrelevance, expansion);
  and eight of Π (introduction, inversion, injectivity of reduction,
  and five rules of the bundle). No field is declared twice.
- Reuse of `Base`. `Nat.v` reads all 24 of its fields (the laws by
  instance resolution) and `EmptyRow`'s `HasNatElim` and `ElimLaws`,
  as batch 1 predicted. `Pi.v` reads 21 (all but the universe and its
  laws). So `Base` pays for itself across the files; the per-former
  rows do not, since each repeats what the library section already
  lists as hypotheses.
- Fields of no single former, measure (c). Besides batch 1's two,
  `Pi.v`'s eight laws of `LogRel`, its four conversions and its second
  projection of the bundle: thirteen of its 22. Every file at the
  level of the relation (the other `Introductions` files, `Reduction`,
  `Irrelevance`) would need them again, so a second base, under
  `LogicalRelation/`, would hold them. The conversions exist because
  inside the functor `Base`'s relation is opaque, while the library's
  lemmas state theirs as `exists R, LogRel ...`, which each system's
  relation is by definition; a manifest field would remove them but
  needs `Base with Definition`, which every row would then repeat.
  Five of Π's fields are methods of the bundle (`wft_prod`,
  `convty_prod`, `redtywf_refl`, `redtm_app`, `redtm_conv`), restated
  as fields because the bundle is a field, not a class.
- Hand-written non-blank lines, without headers: `Nat.v` 99 + 99
  before; after 156 (`NatRow` and `Make`) + 51 + 51 (rows) + 3 + 3
  (stubs) = 264 against 198. `Pi.v` 73 + 73 before; after 144 + 61 +
  61 + 5 + 5 = 276 against 146. `DeepNormalisation.v` 38 + 38 before;
  after 20 + 39 + 39 = 98 against 76. Over the experiment's four files,
  with `Base` (55) counted once: 866 against 486, 1.8 times.
- Compile attempts. `Nat.v` 6 to green, 3 failed: a notation that does
  not parse as an argument of `inhabited`; a missing import in the row;
  D5's `elimSuccHypTy_subst` in another file than D3's
  (`TypingProperties/SubstitutionPremises.v`, not `Substitution.v`),
  so the rows differ in one import. `Pi.v` 10, 7 failed: the context
  notation `,,` and the weakening coercion, local to the library's
  files, needed again; `PiRedTmEq` takes its formers as plain
  implicit functions, not instances; a row field named like the
  system's `LogRel` shadowed it in later fields' types; `RedTyEq_LogRel`
  is a notation, which takes no named argument; two implicit terms
  not inferable in a field's value. `DeepNormalisation.v` 1. The stubs
  built with every importer unchanged at the first attempt in all
  three files.
- `Print Assumptions`: `scripts/check_assumptions.sh` on the scratch
  tree with all four stubs in both systems: all 2956 headline theorems
  closed.
- `scripts/check_standards.py` on the scratch tree: the four library
  module types declare parameters, which the standards allow only
  under `LibCubical`; three new identical pairs, the rows (`Row.v`,
  `RowNat.v`, `RowPi.v`), while the converted stubs leave the
  exception list; `DeepNormalisation.v` stays an identical pair (its
  line in `scripts/duplicate-exceptions-other.txt` stays), since the
  eliminator's proof is the same text in both systems. No near-copy
  warning on the new files.
- (a) Audited statements: the audit names 8 theorems of `Nat.v`, 5 of
  `Pi.v` and 3 of `DeepNormalisation.v` in each system. The included
  theorems keep their paths, so the audit files are unchanged; the
  statements are the systems' own after inlining (`Pi.v`'s say
  `ρ >> ids` where D3 wrote `ρ >> tRel`, convertible).
- (b) Build order: `RowNat.v` sits in `Validity/` after
  `Validity/Introductions/Pi.v` and `Validity/Expansion.v`, whose
  lemmas are its fields; `RowPi.v` sits in `LogicalRelation/` but
  requires `Validity/Row.v` for `Base`'s row, so a conversion in the
  repository would move that row under `LogicalRelation/`. One lemma
  (`prod_red_inj`) moved from `Pi.v` into its row, since the row
  needs it and cannot import the stub, and `Lambda.v` reads it through
  the stub's notation. No importer was edited.
- (d) `.vo` sizes, before and after (stub + row): D3's `Nat.vo` 19260,
  21507 + 17825; D5's 19221, 21457 + 17795; D3's `Pi.vo` 18895, 20462 +
  24028; D5's 19088, 20442 + 24203; D3's `DeepNormalisation.vo` 13847,
  16371; D5's 16701, 19224. Library files: `ValidityIntroNatRow` 59484,
  `LogRelIntroPiRow` 56308, `DeepNormDispatch` 7656. No build failed or
  fell back to fewer jobs.

## What broke or surprised (batch 2)

- The rows are the cost. Each functor's module type restates, as
  fields, the hypotheses of the library section it applies, and each
  system's row then names its lemma for every field. Since D3 and D5
  name their constants alike, the rows are the same text, and the
  identical pairs move from the instance files to the rows.
- The relation's level needs its own base. `Pi.v`'s row is mostly
  laws of `LogRel` and of the bundle that no former owns; the
  validity files did not need them because the library's validity
  sections take the relation's two law classes, which `Base` had.
- Class dispatch shares nothing that matters for a file that cases
  on derivations: the eliminator's proof is one tactic line, the same
  text in both systems, and it cannot be shared, because each run of
  `econstructor` finds that system's constructors. Only the two
  corollaries move, at more lines than they had.

## Verdict for (p5)

This note reports; the choice is the owner's at (p5). By the
outcomes stated under "Question": the functors built with every
downstream file unedited and every audited theorem closed, but at
1.8 times the hand-written lines (2.6 for `Empty.v` without `Base`, 1.3 for `Nat.v`,
1.9 for `Pi.v`); the fields multiply at the relation's level (13 of
`Pi.v`'s 22 belong to no former); the rows repeat across systems as
new identical pairs, which need an owner decision under the freeze;
and the build order forced one lemma's move and a row below its
directory. Each of these weighs against module types for
`LibLogRel`'s per-system instance files, whose present form (a
library section, and in each system a file applying its lemma to the
system's constants) is the cheaper one there. What the experiment does
not show: a file whose proofs are long and would move into the
library (the files here apply one lemma each), and rungs whose
constants are named differently, where the rows would not be copies.
A convention adopted for `LibCubical` at (p5) need not extend to these
files; adopting module types for them would also need the standards'
allowance of parameters to cover `LibLogRel`.

## Appendix: the scratch files of batch 1

`LibLogRel/ValidityRowBase.v`:

```coq
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericProperties LogRelPropLaws.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws.

Module Type Base.
  Parameter Inline term : Set.
  Parameter Inline RenT : Ren1 (nat -> nat) term term.
  #[global] Existing Instance RenT.
  Parameter Inline SubstT : Subst1 (nat -> term) term term.
  #[global] Existing Instance SubstT.
  Parameter Inline VarT : Var nat term.
  #[global] Existing Instance VarT.
  Parameter Inline RLaws : RenamingLaws term.
  #[global] Existing Instance RLaws.
  Parameter Inline SLaws : SubstitutionLaws term.
  #[global] Existing Instance SLaws.
  Parameter Inline subst_fun : (nat -> term) -> term -> term.
  Parameter Inline up_ren_fun : (nat -> nat) -> nat -> nat.
  Parameter Inline up_subst_fun : (nat -> term) -> nat -> term.
  Parameter Inline SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun.
  #[global] Existing Instance SFLaws.
  Parameter Inline Rel : HasRel term.
  #[global] Existing Instance Rel.
  Parameter Inline Prod : HasProd term.
  #[global] Existing Instance Prod.
  Parameter Inline Lam : HasLam term.
  #[global] Existing Instance Lam.
  Parameter Inline App : HasApp term.
  #[global] Existing Instance App.
  Parameter Inline PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App).
  #[global] Existing Instance PLaws.
  Parameter Inline Sort : HasSort term.
  #[global] Existing Instance Sort.
  Parameter Inline FLaws : FormerLaws (Sort := Sort).
  #[global] Existing Instance FLaws.
  (** The system's bundle of judgment properties. *)
  Parameter Inline GTP : forall (ta : tag), WfContext term ta -> WfType term ta -> Typing term ta ->
    ConvType term ta -> ConvTerm term ta -> ConvNeuConv term ta -> RedType term ta -> RedTerm term ta -> Type.
  Parameter Inline wfc_prop : forall ta a b c d e f g h, @GTP ta a b c d e f g h ->
    WfContextProperties (term := term) (ta := ta).
  (** The reducibility relation and its laws. *)
  Parameter Inline RedTyEq : forall (ta : tag), WfContext term ta -> WfType term ta -> Typing term ta ->
    ConvType term ta -> ConvTerm term ta -> ConvNeuConv term ta -> RedType term ta -> RedTerm term ta ->
    nat -> list term -> term -> term -> Prop.
  Parameter Inline RedTmEq : forall (ta : tag), WfContext term ta -> WfType term ta -> Typing term ta ->
    ConvType term ta -> ConvTerm term ta -> ConvNeuConv term ta -> RedType term ta -> RedTerm term ta ->
    nat -> list term -> term -> term -> term -> term -> Prop.
  Parameter Inline RL : forall ta a b c d e f g h, @GTP ta a b c d e f g h ->
    RedRelLaws (@RedTyEq ta a b c d e f g h) (@RedTmEq ta a b c d e f g h).
  Parameter Inline RW : forall ta a b c d e f g h, @GTP ta a b c d e f g h ->
    RedRelWkVar (@RedTyEq ta a b c d e f g h) (@RedTmEq ta a b c d e f g h).
  (** The universes' types. *)
  Parameter Inline ty_U : forall ta a b c d e f g h, @GTP ta a b c d e f g h ->
    forall l Γ j, wf_context Γ -> j < l ->
    @RedTyEq ta a b c d e f g h l Γ (Sort j) (Sort j).
End Base.
```

`LibLogRel/ValidityIntroEmptyRow.v`:

```coq
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericProperties LogRelPropLaws
  ValidityProp ValidityRowBase.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import ElimLaws.
From Loquat.LibLogRel Require ValidityIntroEmptyProp.
Import UnscopedNotations.

Module Type EmptyRow (Import B : Base).
  Parameter Inline Empty : HasEmpty term.
  #[global] Existing Instance Empty.
  Parameter Inline EmptyElim : HasEmptyElim term.
  #[global] Existing Instance EmptyElim.
  Parameter Inline NatElim : HasNatElim term.
  #[global] Existing Instance NatElim.
  Parameter Inline ELaws : ElimLaws (Rel := Rel) (EmptyElim := EmptyElim) (NatElim := NatElim).
  #[global] Existing Instance ELaws.
  Parameter Inline cEmpty : nat -> term.
  Parameter Inline Empty_subst : forall σ : nat -> term, subst1 σ (Empty : term) = (Empty : term).
  Parameter Inline cEmpty_subst : forall j (σ : nat -> term), subst1 σ (cEmpty j) = cEmpty j.
  Parameter Inline ty_empty : forall ta a b c d e f g h, @GTP ta a b c d e f g h ->
    forall l Γ, wf_context Γ -> @RedTyEq ta a b c d e f g h l Γ Empty Empty.
  Parameter Inline tm_cEmpty : forall ta a b c d e f g h, @GTP ta a b c d e f g h ->
    forall l Γ j, wf_context Γ -> j < l ->
    @RedTmEq ta a b c d e f g h l Γ (cEmpty j) (cEmpty j) (Sort j) (Sort j).
  Parameter Inline tm_emptyElim : forall ta a b c d e f g h, @GTP ta a b c d e f g h ->
    forall l Γ (P Q t t' : term), wf_type ((Empty : term) :: Γ) P -> wf_type ((Empty : term) :: Γ) Q ->
    conv_type ((Empty : term) :: Γ) P Q ->
    (forall m m', @RedTmEq ta a b c d e f g h l Γ m m' Empty Empty ->
      @RedTyEq ta a b c d e f g h l Γ P[m..] Q[m'..]) ->
    @RedTmEq ta a b c d e f g h l Γ t t' Empty Empty ->
    @RedTmEq ta a b c d e f g h l Γ (EmptyElim P t) (EmptyElim Q t') P[t..] P[t..].
End EmptyRow.

Module Make (Import B : Base) (Import E : EmptyRow B).
Section Empty.
  Context {ta : tag} {a : WfContext term ta} {b : WfType term ta} {c : Typing term ta}
    {d : ConvType term ta} {e : ConvTerm term ta} {f : ConvNeuConv term ta}
    {g : RedType term ta} {h : RedTerm term ta} {G : GTP ta a b c d e f g h}.

  Local Notation RTy := (@RedTyEq ta a b c d e f g h).
  Local Notation RTm := (@RedTmEq ta a b c d e f g h).

  Theorem VTyEq_empty {l Γ} : VCtxOk RTy RTm Γ -> VTyEq RTy RTm l Γ Empty Empty.
  Proof.
    exact (ValidityIntroEmptyProp.VTyEq_empty_prop Empty_subst RTy RTm (ty_empty _ _ _ _ _ _ _ _ _ G)).
  Qed.

  Theorem VTmEq_cEmpty {l Γ j} :
    VCtxOk RTy RTm Γ -> j < l -> VTmEq RTy RTm l Γ (cEmpty j) (cEmpty j) (Sort j).
  Proof.
    exact (ValidityIntroEmptyProp.VTmEq_code_prop cEmpty cEmpty_subst RTy RTm
      (ty_U _ _ _ _ _ _ _ _ _ G) (tm_cEmpty _ _ _ _ _ _ _ _ _ G)).
  Qed.

  (** The eliminator. *)
  Theorem VTmEq_emptyElim {l Γ P Q e0 e0'} :
    VTyEq RTy RTm l ((Empty : term) :: Γ) P Q -> VTmEq RTy RTm l Γ e0 e0' Empty ->
    VTmEq RTy RTm l Γ (EmptyElim P e0) (EmptyElim Q e0') P[e0..].
  Proof.
    exact (ValidityIntroEmptyProp.VTmEq_emptyElim_prop (WfContextProperties0 := wfc_prop _ _ _ _ _ _ _ _ _ G)
      Empty_subst RTy RTm (RL := RL _ _ _ _ _ _ _ _ _ G) (RW := RW _ _ _ _ _ _ _ _ _ G)
      (tm_emptyElim _ _ _ _ _ _ _ _ _ G)).
  Qed.
End Empty.
End Make.
```

D3's `Validity/Row.v` (D5's replaces `MLTTUniverses` by `MLTTTarget`):

```coq
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import Neutral Reduction.
From Loquat.MLTTUniverses.LogicalRelation.Introductions Require Import Universe Empty.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericProperties LogRelPropLaws.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws PiLaws FormerLaws ElimLaws.
From Loquat.LibLogRel Require ValidityRowBase ValidityIntroEmptyRow.

Module RB <: ValidityRowBase.Base.
  Definition term := term.
  Definition RenT : Ren1 (nat -> nat) term term := _.
  Definition SubstT : Subst1 (nat -> term) term term := _.
  Definition VarT : Var nat term := _.
  Definition RLaws : RenamingLaws term := _.
  Definition SLaws : SubstitutionLaws term := _.
  Definition subst_fun := subst_term.
  Definition up_ren_fun := upRen_term_term.
  Definition up_subst_fun := up_term_term.
  Definition SFLaws := SubstFunctionLaws_term.
  Definition Rel : HasRel term := tRel.
  Definition Prod : HasProd term := tProd.
  Definition Lam : HasLam term := tLambda.
  Definition App : HasApp term := tApp.
  Definition PLaws := PiLaws_term.
  Definition Sort : HasSort term := tSort.
  Definition FLaws := FormerLaws_term.
  Definition GTP := @GenericTypingProperties.
  Definition wfc_prop ta a b c d e f g h (G : @GenericTypingProperties ta a b c d e f g h) :
    WfContextProperties (term := term) (ta := ta) := _.
  Definition RedTyEq := @Def.RedTyEq.
  Definition RedTmEq := @Def.RedTmEq.
  Definition RL ta a b c d e f g h (G : @GenericTypingProperties ta a b c d e f g h) :
    RedRelLaws (@Def.RedTyEq ta a b c d e f g h) (@Def.RedTmEq ta a b c d e f g h) := _.
  Definition RW ta a b c d e f g h (G : @GenericTypingProperties ta a b c d e f g h) :
    RedRelWkVar (@Def.RedTyEq ta a b c d e f g h) (@Def.RedTmEq ta a b c d e f g h) := _.
  Definition ty_U ta a b c d e f g h (G : @GenericTypingProperties ta a b c d e f g h) l Γ j
    (wfΓ : [|- Γ]) (hj : j < l) := RedTyEq_U (l := l) wfΓ hj.
End RB.

Module RE <: ValidityIntroEmptyRow.EmptyRow RB.
  Definition Empty : HasEmpty term := tEmpty.
  Definition EmptyElim : HasEmptyElim term := tEmptyElim.
  Definition NatElim : HasNatElim term := tNatElim.
  Definition ELaws := ElimLaws_term.
  Definition cEmpty := cEmpty.
  Definition Empty_subst (σ : nat -> term) : tEmpty[σ] = tEmpty := eq_refl.
  Definition cEmpty_subst j (σ : nat -> term) : (cEmpty j)[σ] = cEmpty j := eq_refl.
  Definition ty_empty ta a b c d e f g h (G : @GenericTypingProperties ta a b c d e f g h) l Γ
    (wfΓ : [|- Γ]) := RedTyEq_empty (l := l) wfΓ.
  Definition tm_cEmpty ta a b c d e f g h (G : @GenericTypingProperties ta a b c d e f g h) l Γ j
    (wfΓ : [|- Γ]) (hj : j < l) := RedTmEq_cEmpty (l := l) wfΓ hj.
  Definition tm_emptyElim ta a b c d e f g h (G : @GenericTypingProperties ta a b c d e f g h)
    l Γ P Q t t' tyP tyQ cPQ hPQ ht := RedTmEq_emptyElim (l := l) (Γ := Γ) (P := P) (Q := Q)
      (e := t) (e' := t') tyP tyQ cPQ hPQ ht.
End RE.
```

D3's `Validity/Introductions/Empty.v` after the conversion:

```coq
From Loquat.MLTTUniverses.Validity Require Row.
From Loquat.LibLogRel Require ValidityIntroEmptyRow.

Include ValidityIntroEmptyRow.Make Row.RB Row.RE.
```

## Appendix: from the scratch files of batch 2

`LibLogRel/DeepNormDispatch.v`:

```coq
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments.

(** A system's eliminator of algorithmic conversion into deep normalisation. *)
Class AlgoConvDNorm {term : Set} {al : tag} `{ConvType term al} `{ConvTerm term al}
  (dnorm_ty : list term -> term -> Type) (dnorm_tm : list term -> term -> term -> Type) := {
  algo_conv_ty_dnorm : forall Γ A B, [Γ |-[al] A ≅ B] -> dnorm_ty Γ A;
  algo_conv_tm_dnorm : forall Γ A t u, [Γ |-[al] t ≅ u : A] -> dnorm_tm Γ A t }.

Section Complete.
  Context {term : Set} {de al : tag} `{WfType term de} `{Typing term de}
    `{ConvType term de} `{ConvTerm term de} `{ConvType term al} `{ConvTerm term al}
    {dnorm_ty : list term -> term -> Type} {dnorm_tm : list term -> term -> term -> Type}
    `{!AlgoConvDNorm (al := al) dnorm_ty dnorm_tm}.

  Hypothesis complete_ty : forall {Γ A B}, [Γ |-[de] A ≅ B] -> inhabited [Γ |-[al] A ≅ B].
  Hypothesis complete_tm : forall {Γ A t u}, [Γ |-[de] t ≅ u : A] -> inhabited [Γ |-[al] t ≅ u : A].
  Hypothesis refl_ty : forall {Γ A}, [Γ |-[de] A] -> [Γ |-[de] A ≅ A].
  Hypothesis refl_tm : forall {Γ A t}, [Γ |-[de] t : A] -> [Γ |-[de] t ≅ t : A].

  Theorem dnorm_tm_complete_gen {Γ A t} : [Γ |-[de] t : A] -> inhabited (dnorm_tm Γ A t).
  Proof. intros h; destruct (complete_tm (refl_tm h)) as [c]; exact (inhabits (algo_conv_tm_dnorm _ _ _ _ c)). Qed.

  Theorem dnorm_ty_complete_gen {Γ A} : [Γ |-[de] A] -> inhabited (dnorm_ty Γ A).
  Proof. intros h; destruct (complete_ty (refl_ty h)) as [c]; exact (inhabits (algo_conv_ty_dnorm _ _ _ c)). Qed.
End Complete.
```

Each system's `DeepNormalisation.v` keeps its section `AlgoConvNorm`
and ends:

```coq
#[export] Instance AlgoConvDNorm_inst :
  DeepNormDispatch.AlgoConvDNorm (al := al) dnorm_ty dnorm_tm :=
  {| DeepNormDispatch.algo_conv_ty_dnorm := fst algo_conv_dnorm;
     DeepNormDispatch.algo_conv_tm_dnorm := fst (snd (snd (snd (snd algo_conv_dnorm)))) |}.

Corollary dnorm_tm_complete {Γ A t} :
  [Γ |-[de] t : A] -> inhabited (dnorm_tm Γ A t).
Proof.
  exact (DeepNormDispatch.dnorm_tm_complete_gen (@algo_conv_tm_complete) (fun _ _ _ h => TermRefl h)).
Qed.
```

A field of `PiRow` that converts `Base`'s relation, and the functor's
use of it (`g_ X` abbreviates `X _ _ _ _ _ _ _ _ _ G`):

```coq
  Parameter Inline ty_out : forall ta a b c d e f g h, @GTP ta a b c d e f g h -> forall l Γ A B,
    (exists R, @LogRel ta a b c d e f g h l Γ A B R) -> @RedTyEq ta a b c d e f g h l Γ A B.

  Theorem RedTyEq_prod_dom {l Γ F F' G' G''} :
    RTy l Γ (Prod F G') (Prod F' G'') -> RTy l Γ F F'.
  Proof.
    intros h'; apply (g_ ty_out).
    exact (LogRelIntroParamProp.param_dom_prop LR Prod TmRel (g_ prod_inv) (g_ prod_red_inj)
      (g_ ty_in _ _ _ _ h')).
  Qed.
```

D3's `LogicalRelation/Introductions/Pi.v` after the conversion:

```coq
From Loquat.MLTTUniverses.LogicalRelation Require RowPi.
From Loquat.MLTTUniverses.Validity Require Row.
From Loquat.LibLogRel Require LogRelIntroPiRow.

Notation prod_red_inj := RowPi.prod_red_inj.
Include LogRelIntroPiRow.Make Row.RB RowPi.RP.
```
