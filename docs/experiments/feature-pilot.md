# The feature pilot

Done on 2026-11-20, in its budget of fourteen batches (`4ccb7106` to
`75954cc1`, then this note). Part (p4) of
[`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), the evidence
on which the owner adopts a convention for new library code at (p5).
Every measure below is from the commit message of the batch that took
it, unless it says it was taken from the tree at this note's commit.
Non-blank lines are counted by `grep -cv '^[[:space:]]*$'` and words
by `wc -w`, over whole files, comments included.

## Question

Can normalization be built from features, each former with its own
modules over an interface, which a system puts together, and which of
three interface conventions should new library code use?

- (i) Classes: one class per former for its constructors, clauses and
  laws, consumed in sections, no superclasses.
- (ii) Module types: one module type per former, each field declared
  once, consumed by functors.
- (iii) One syntax indexed by a feature record: each optional former's
  constructors and rules guarded by its feature, every lemma proved
  once for all feature sets, each product a feature set (owner
  decision of 2026-11-19, in
  [`../process/decisions-archive.md`](../process/decisions-archive.md)).

What each outcome selects: a version that builds the fragment at fewer
hand-written lines, with fields declared once and no edits forced by
the build order, is a candidate convention; the pilot stops, and the
flags fallback (f) runs, if adding sums edits a file of the universe,
of Π or of the booleans or a shared relation, or if the hand-written
text exceeds 1.25 times the restated fragment of C5.

What the pilot leaves out, so what it does not show: the completeness
model and the gluing relation, normal forms, readback and the final
induction; the decision procedure; every former of C5 other than the
booleans, Π, the universes with their codes, Kan composition and
binary sums.

## Variants

All under `theories/`, with no map row (reading of 2026-11-20, below).
Each version's shared files are in `LibCubical/`, its products in a
directory of its own.

| | (ii) module types | (i) classes | (iii) indexed syntax |
|---|---|---|---|
| Library | `LibCubical/Features/`, 29 files | `LibCubical/FeatureClasses/`, 22 files | `LibCubical/FeatureIndexed/`, 10 files |
| Products | `FeaturePilot_Modules/`, 26 files | `FeaturePilot_Classes/`, 18 files | `FeaturePilot_Indexed/`, 5 files |
| Booleans and Π with codes, over C1a-Conj | `BoolPiU/` | `BoolPiU/` | `BoolPiU.v` |
| Π with its code, no booleans, over C1a | `PiU/` | `PiU/` | `PiU.v` |
| Booleans and sums with codes, no Π, over C1a-Conj | `BoolSumU/` | not built | `BoolSumU.v` |

Each built product proves, from the features: C5's six syntax laws and
six substitution laws; the operations the rules read (single
substitutions, shifts, coercion, filling, composition in Π); the five
judgments of C5's `Typing.v` at its formers (58 rules for booleans and
Π, 46 for Π alone, 61 for booleans and sums; `E_com_U` left out with
the universe's own composition); stability under renaming, under
`cof_le` and under any dimension substitution; and the fundamental
lemma's cases for Π (eight rules) and for sums (ten), stated over a
model taken as a parameter. Version (i) stops before sums: the pilot
went on in (ii) for them, by its tie rule, and in (iii) as the owner
asked.

The order of building: (ii) first at every layer; (i) generated from
(ii)'s files by a script outside the repository and fixed by hand;
(iii) written from C5's files, after (ii) at each layer, reusing
(i)'s interval class.
So (i) had (ii) as an example, and where (i) wins by a small margin the
margin does not separate the two (owner request of 2026-11-16).

## Measures

### Hand-written lines, by layer

Lines added by each batch, library and products together.

| Layer (batch) | (ii) | (i) | (iii) |
|---|---|---|---|
| Syntax and its laws (`a4bc3cac`, `1d322441`, `99644f1a`) | 1,133 | 1,045 | 363, and (i)'s interval (37) |
| Substitution of terms and its laws (`c866c97c`) | 758 | 722 | 166 |
| Operations the rules read (`0975e7dc`) | 164 | 144 | 64 |
| Typing (`72e8972a`) | 781 | 699 | 278 |
| Stability under renaming (`9c7daf28`) | 686 | 662 | 205 |
| Π's case of the fundamental lemma (`e803b0e1`) | 221 | 216 | 231 |
| Stability under cofibrations and dimensions (`75954cc1`) | 1,571 with sums, 1,208 without | 1,163 | 447 with sums |
| Sums: syntax, substitution, operations (`89eecbd8`) | 709 | | 121 |
| Sums: typing, renaming (`835f73e6`) | 669 | | 150 |
| Sums: fundamental lemma's case (`f1b464a6`) | 175 | | 194 |

Taken from the tree at this note's commit:

| | (ii) | (i) | (iii) |
|---|---|---|---|
| Library | 4,296 lines, 38,497 words | 3,193, 27,060 | 1,671, 16,102 |
| Products | 2,553 lines, 21,073 words | 1,440, 12,319 | 513, 3,842 |
| Total | 6,849 | 4,633 | 2,184 |
| The first stage only, without sums | 4,933 | 4,633 | about 1,700 |
| Per product: BoolPiU, PiU, BoolSumU | 839, 718, 888 | 715, 631, none | 146, 147, 149 |
| `.vo` bytes, library and products | 5,314,076 (3,817,588 without sums) | 1,749,640 | 659,611 |

At the first stage, (i) takes 6% fewer lines than (ii), and (iii)
about a third of either. Against closed products, measured at the two
layers where a closed form was counted: two closed products' syntax
and laws take about 366 lines, against 1,133 (ii), 1,045 (i) and 363
(iii); their substitution laws about 270, against 758, 722 and 166.

The per-layer table shows where (iii)'s margin comes from. At every
layer whose proofs case on the syntax or the derivations, (iii) takes
a sixth to two fifths of (ii)'s lines: one proof serves every feature
set, and C5's tactic scripts take the cases nearly unchanged. At the
fundamental lemma's cases, stated over a model taken as a parameter,
it takes 5% to 11% more than (ii), since its proofs pass the feature
set, the model and the guard to every field (`sty_pi F M PM gp ...`)
where (ii) and (i) name the field alone.

The stop criterion's quarter: the version the pilot continued in, (ii),
has 6,849 hand-written lines against the baseline's 68,316 (397 of
C5's files, `4ccb7106`), far under 1.25 times. The comparison is not
informative: the baseline covers normalization and gluing, which the
pilot did not reach.

### Fields, and how often each is declared

- (ii): 253 `Parameter Inline` fields in the library, 249 distinct.
  Every former's field is declared once, in its former's module type.
  The four declared twice are laws a product proves, read back as
  module types in two files: `tm_dsubst_ren`, `ty_dsubst_ren`,
  `ty_subst_ext` and `tm_subst_ext`, in `RenamingBase.v`'s `RenLawsT`
  and `DimStabilityBase.v`'s `DimLawsT`. Against today's
  `LibCubical` module types, 2,989 fields for 839 distinct
  (`../plans/cubical-reuse.md`, (p6)'s count of 2026-11-16).
- (i): the same fields as class fields, each declared once, with the
  carriers as parameters (68 fields at the syntax, against (ii)'s 72).
- (iii): no field per former. The feature record has the carriers,
  the interval and one switch per optional former (seven with sums);
  the interval's laws are a second record, the model of the
  fundamental lemma a third.

### Fields that belong to no single former

- (ii): the interval and its laws (`Interval.v`, `IntervalLaws.v`);
  the base's sorts and four operations (`Base.v`); the products' laws
  read as module types (`RenLawsT`, `SubstRenLawsT`, `DimLawsT`,
  `DimSubstLawsT`); the base model of the fundamental lemma.
- (i): the same, as the classes `Interval`, `IntervalLaws`, `Base`,
  `RenLaws` (12 fields) and `DimLaws` (one class for (ii)'s two
  module types), and `BaseModel`.
- (iii): the feature record, the interval's laws' record and the base
  model's.

### Interaction modules

- (ii): at the first stage, the codes of the booleans and of Π
  (`BoolCode.v`, `PiCode.v`, with the universes) and Π's composition
  (`KanPi.v`). Sums added the code of sums (`SumCode.v`) and
  composition at a sum, stated as module types inside sums' files
  (`KanSumTyping`, `KanSumRen` and the sums' stability files).
- (i): the first stage's three, as classes.
- (iii): none as files: a constructor or rule naming two formers takes
  both guards (`csum` takes sums' and the universes').

### What adding a former edited

The three layers of the plan, in the order it gives:

1. The interface and typing. (ii): nothing. Sums are new files
   (`Sum.v`, `SumCode.v`, `SumTyping.v`, `RenamingSum.v`,
   `CofStabilitySum.v`, `DimStabilitySum.v`) and a new product
   directory; no file of the booleans, Π, the universes, the base or
   Kan composition changed, and no relation. (iii): three shared files,
   `Syntax.v` (+30 lines: the switch, five constructors, fifteen
   clauses), `Typing.v` (+101: sixteen guarded rules) and `Renaming.v`
   (+21), and one line in each existing product, the new switch, for
   which a feature record has no default. Its stabilities under
   cofibrations and dimensions were built after sums, with sums in.
2. The per-former cases of the gluing relation and of the fundamental
   lemma. Only the fundamental lemma's cases were built, over a model
   taken as a parameter; no model and no gluing relation. Sums' case
   edited nothing in either version: each adds a file beside Π's.
3. The closed parts, normal forms, readback and the final induction:
   not reached. So the boundary case of Sterling's thesis, the
   predicate `isPi` at a lifted neutral type (§7.2.2), was met in
   neither of the two forms the plan names.

Neither stop condition held: in (ii) no file of the booleans, Π or the
universes and no shared relation was edited, and the quarter was not
reached. The fallback (f) was not run.

### Compile attempts and errors

Every file built in under three seconds in the batches' own builds; no
build failed or fell back to fewer jobs. Failed attempts, by version:

- (ii), built first: one or two per layer, from its own text (a hint
  database not yet created, a module type not yet written, a functor's
  module not imported, `eauto 1` too shallow, `do 3 f_equal` one level
  too deep). Sums' library files built at the first attempt in all
  three of their batches.
- (i): besides fixing the generator's output, failures of its own:
  without `Canonical Structure` after each instance a product's
  induction leaves every case open, since unification does not find
  the instance from the constructor; `eauto` leaves an instance no goal
  names until `typeclass_instances` is among its databases; a tactic
  defined over a lemma interns it without its implicit arguments; a
  global rewrite hint whose left side does not mention the instance
  leaves the instance as a goal. Each is in `../process/pitfalls.md`.
- (iii): the fewest. Guards in `SProp` were dropped after a scratch
  build (`f_equal` cannot state an equation of `SProp` proofs); a
  `Scheme` cannot name a section's local notation; record projections
  outside their section take the feature set explicitly; names shared
  with (i) in the same library put (iii)'s files in modules (`Ops`,
  `IndexRen`, `IndexFund`, ...).

What an error looks like:

- A missing field. (ii): "The field tm_ren_cpi is missing in
  S.PiU.PiCodeRow." (i): "Cannot infer field tm_ren_cpi of record
  PiCodeSyntax." at the syntax; at the judgments, a unification of
  "let (wf_ctx, ..., _) := ?HJ in has_ty" with the product's instance,
  or "Attempt to save an incomplete proof" at `Qed`. (iii): "Non
  exhaustive pattern-matching: no clause found for pattern cpi _ _ _
  _".
- A wrong clause. (ii): "Signature components for field tm_ren_cpi do
  not match", both statements printed. (i): "The term eq_refl has
  type ... while it is expected to have type ...", at the field.
- An absent former used at a product, (iii): "cannot unify has_bool F
  and true".

### Equations where `cbn` stopped

None: every clause of a product's rows or instances is `eq_refl`,
checked by conversion. What (ii) and (i) need instead is the
per-former commuting equations of C5's dimension normalization
(`ty_dsubst_sumrec_inl`, `tm_dsubst_com_pi`, ...), proved per former;
in (iii) they are computation.

### Shared definitions

Product files that unfold a library definition: under (ii) a product
gets its own copy of each definition a functor or a manifest field
gives it (`up` and `dlift`, restated as row definitions whose bodies
the module type fixes; the motive `fv_has`, from its own `BaseMotives`
application). Under (i) and (iii) the products see the library's
definitions, and none needs more than one unfolding (`fv_has` once in
each fundamental example).

### The instance form, (i)

A case lemma concludes at a method applied to an instance
(`TPi pi A B`), while a product's induction gives the constructor
(`S.TPi A B`). One `Canonical Structure` per instance (12 lines at the
syntax) closes that gap; at the typing layer, instance evars in a
lemma's statement also blocked a conversion, and the examples were
stated through `change` in every version. `setoid_rewrite` was not
used.

### A shared base under module types, (ii)

The per-former module types take the base as a parameter, not by
`Include`, so they combine. The cost is in parameters: `KanPiTyping`
takes eight module parameters, the renaming functors eight to fifteen
arguments, and a product names every parameter in each row's `<:`
line. A former's definitions that a later module type names need a
module type of their own (`KanPiDefsT`, `SumDefsT`), the one edit the
build order forced: `KanPi.v` gained `KanPiDefsT` at the typing layer.

### The products that are not prefixes

Π without booleans in all three versions, booleans and sums without Π
in (ii) and (iii). (ii) omits rows and functor applications, though
`BoolSumU` still loads Π's module types through `Typing.v`'s exports.
(i) keeps the two products' interval instances apart by exporting each
from a module of its own (C1a's and C1a-Conj's have the same carrier),
imported by one product alone. (iii) sets a switch to `false`; the
absent former's constructors stay in the product's syntax, with no
terms (`no_bool`), and its rules behind a guard that cannot hold.

The features take the interval as a parameter in every version, and
instantiate at both cofibration languages: `PiU` at C1a's, the other
products at C1a-Conj's, the interval's laws at both by `eq_refl` and
the two systems' entailment lemmas.

### The four measures of item 3 (owner decision of 2026-11-19)

(a) How a version supplies a product's statements. No audit file names
a product's statements, since the products have no map row. A
product's theorems are, in (ii), functor applications (one line each,
up to fifteen arguments) and one induction per stability, `apply
judg_mut; intros; eauto 2 with ren_cases`, about 60 lines a layer; in
(i) the same with the laws' instance (12 fields) and
`typeclass_instances`; in (iii) one-line `Definition`s at the feature
set (12 lines for a product's laws) or nothing, the library's theorem
at `F` being the product's.

(b) Build order. (ii): rows follow the product's fixpoints, functors
are applied after the predicates they read, and one edit was forced
(`KanPiDefsT`, above). (i): a `Canonical Structure` after each
instance, and each interval instance in its own module. (iii): the
schemes before the section; the interval's instance declared once, in
`Syntax.v`.

(c) Where a field that belongs to no single former was declared: in
the files of the base and the interval, listed above.

(d) `.vo` size: in the table above; (ii)'s products are larger than
(i)'s by 2.7 times at the first stage. No build failed or fell back to fewer jobs.

### Against C5's Norm and the literature

C5's Norm took 70 commits of copying and 107 of new mathematics (the
relaying session's count at `75e91ecc`). The pilot reached none of the
layers where those copies went, so it shows no count of copies saved.
What it shows is the cost of a former added to the layers it reached:
in (ii) no edit, and 1,028 library lines for sums; in (iii) 152
lines added to shared files, and about 330 in new files (sums' case of
the fundamental lemma and the new product).

Meta-Theory à la Carte reports features of about 1,100 lines and
languages of about 100 (as `../literature.md` records it). The pilot's
(iii) products are near that, about 150 lines each; (ii)'s and (i)'s
are 630 to 890, because each restates its closed syntax and its
judgments and checks them against the features. MTC avoids the
restatement with Church encodings, which need `-impredicative-set`,
which Loquat does not use.

## What broke or surprised

- (iii)'s margin. The owner's third version was added as evidence for
  (p5), not as a candidate to continue in, and it separates from both
  others by far more than the quarter that item 5 of the mechanism
  decision of 2026-11-19 sets for reopening a convention.
- (i) and (ii) did not separate: (i) took 2% to 12% fewer lines a
  layer, built second and by script, with as many or more compile
  failures in its library from the third layer on.
- C5's proofs moved into (iii) nearly unchanged at every layer that
  cases on the syntax or the derivations: the substitution laws gained
  one statement (the commutation of dimension lifting with the shift),
  and dimension stability explicit types in seven lemmas.
- Renaming needs two facts that C5 proves from its other stabilities;
  the pilot stated renaming under them as hypotheses and discharged
  them in a later part, `75954cc1`.

The choices made under the reversible-decision rule during the pilot,
whose entries leave `../process/decisions.md` with this note: the
baseline is C5's files stating a fragment's former or shared
normalization, with the universe's own composition counted apart
(`4ccb7106`); the files sit in `LibCubical/` and product directories
with no map row (`a4bc3cac`); (iii)'s guards are boolean equations in
`Prop` (`99644f1a`); renaming took the two facts as hypotheses
(`9c7daf28`); and sums went on in (ii), the tie rule reading (i)'s
margin as small (`89eecbd8`). Each commit message gives the options.

## Verdict

The choice is the owner's, at (p5); this note reports.

- (i) and (ii) do not separate; by the plan's tie rule the pilot went
  on in (ii). Where they differ: (ii)'s errors name the missing field,
  (i)'s often show only at `Qed`; (i)'s `.vo` files are smaller; (ii)
  needs functors of definitions and long applications, (i) a canonical
  declaration per instance.
- (iii) takes about a third of the lines of either, a fifth to a
  sixth of the per-product lines, an eighth of (ii)'s `.vo` size, and
  reuses C5's proofs nearly unchanged, at the cost of a closed world: a new former edits
  the shared syntax and judgments, every product carries every
  former's constructors, and every product rebuilds. It is near the
  flags route (f) of the plan, with features as switches.
- (ii) is the only version in which a former was added with no edit,
  which the stop criterion measured; at the cost of about three times
  the lines of the closed form at the layers measured.
- Confidence: high for the layers built (syntax to stability, and
  cases over a model), where the margins are large and repeat at each
  layer. Low for normalization and gluing, the layers that hold most of
  the copies (136 of the 235 cubical pairs), which the pilot did not
  reach. What would change it: the gluing relation's case for Π, or the
  closed readback, built in (iii) and in (ii), showing whether (iii)'s
  margin holds where a relation is defined by recursion on the syntax
  and has to be stated per former. The experiment "Generic files on the
  D-ladder" ([`generic-files-d-ladder.md`](generic-files-d-ladder.md))
  is the evidence from `LibLogRel`'s side.
