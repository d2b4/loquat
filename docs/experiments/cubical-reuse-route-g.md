# Route (g) on C2 and C3

In progress: part (p1b) of
[`../plans/cubical-reuse.md`](../plans/cubical-reuse.md), the pilot of
route (g), with a budget of five batches. Batches 1 (the probe), 2
(substitutions and their laws), 3 (the judgments and renaming) and 4
(the extensibility test) are done and recorded here; the plan holds
the open batch, the write-up. Like
[`cubical-reuse.md`](cubical-reuse.md), it works on scratch files
outside the repository and changes no file under `theories/`.

## Question

Can Product Lines of Theorems' recipe (Delaware, Cook and Batory,
OOPSLA 2011, as read in
[`../product-line-review.md`](../product-line-review.md)) build C2's
and C3's syntax, substitutions and typing judgments, and a proof by
induction over each, so that adding the circle to C2 adds the circle's
files and edits none of C2's, at a cost no higher than today's copies?
It informs the owner's decision of 2026-11-13 (decisions.md) on how the
rungs share code, for the files that prove by induction over the syntax
or the derivations, which (p1) left out.

## Method

Each feature is a module whose definitions and lemmas are stated over
parameters standing for the final `ty` and `tm`; each product is a
module that defines the final types and dispatches to the features.
The base feature has C2's formers, the circle feature C3's additions;
the products are C2 (base) and C3 (base and circle). Files are compiled
with `rocq compile` against the repository's `_build` at `7caf3031`.
Lines are counted without blank lines and comments; today's slice
counted the same way is the inductive types and renaming of
`Syntax.v`, with `Scheme`, `ren_ext_all` and `ren_comp_all` of
`SyntaxLaws.v`: 71 lines in C2 and 80 in C3, 151 together.

## Batch 1: the probe

Renaming (`ty_ren`, `tm_ren`) and two laws by induction over the
syntax, renaming's extensionality and its composition (the second
assumes the first, as a feature's stated assumption), built both ways
the plan names.

### (g1) wrapping constructors

A feature's syntax is an inductive type over the final types, its
operations and law cases are functions and lemmas on it, and the
product's types wrap each feature's type in a constructor, a nested
inductive in a mutual block:

```coq
(* Base.v *)
Inductive base_ty {ty tm : Type} : Type :=
| TBool_ | TPi_ (A B : ty) | TSigma_ (A B : ty) | TPath_ (A : ty) (a0 a1 : tm)
| TGlue_ (a : cof) (T : ty) (f : tm) (B : ty).
(* base_tm likewise, with var_ to unglue_ *)
Definition base_ty_ren rty rtm xi (A : base_ty ty tm) : base_ty ty tm :=
  match A with
  | TPi_ A B => TPi_ (rty xi A) (rty (up_ren xi) B)  (* and so on *)
  end.
(* What an induction hypothesis says of a node's children, and its proof
   from functions on all children, used by every product's principle. *)
Definition base_ty_all P Q (A : base_ty ty tm) : Prop :=
  match A with TBool_ => True | TPi_ A B | TSigma_ A B => P A /\ P B | ... end.
Definition base_ty_all_gen P Q (f : forall A, P A) (g : forall t, Q t) A
  : base_ty_all P Q A := ...
Lemma base_ty_ren_ext : forall b, base_ty_all ext_P ext_Q b -> forall xi zeta,
  (forall n, xi n = zeta n) -> base_ty_ren xi b = base_ty_ren zeta b.

(* C3.v *)
Inductive ty : Type := TB : base_ty ty tm -> ty | TC : s1_ty ty tm -> ty
with tm : Type := MB : base_tm ty tm -> tm | MC : s1_tm ty tm -> tm.
Fixpoint ty_ren xi A {struct A} : ty :=
  match A with
  | TB b => TB (base_ty_ren ty_ren tm_ren xi b)
  | TC c => TC (s1_ty_ren xi c)
  end
with tm_ren xi t {struct t} : tm := (* MB and MC likewise *).
Fixpoint ty_ind' A : P A :=          (* by hand, in a section *)
  match A with
  | TB b => HTB b (base_ty_all_gen P Q ty_ind' tm_ind' b)
  | TC c => HTC c (s1_ty_all_gen P Q ty_ind' tm_ind' c)
  end
with tm_ind' t : Q t := (* likewise *).
Lemma ren_ext_all : ... .
Proof.
  apply ty_tm_ind; intros b IH xi zeta H; cbn; apply f_equal;
    [ exact (Base.base_ty_ren_ext ty_ren tm_ren b IH xi zeta H)
    | exact (Circle.s1_ty_ren_ext ty_ren tm_ren b IH xi zeta H)
    | (* base_tm, s1_tm likewise *) ].
Qed.
Notation TPi A B := (TB (TPi_ A B)).  (* today's names, usable in patterns *)
```

- Rocq accepts the nested mutual block, and the guard checker accepts
  the fixpoints, which pass `ty_ren` unapplied to a feature's
  non-recursive function and are checked through its unfolding.
- Rocq generates no useful induction principle for a nested type: each
  product needs its own, written by hand (19 lines for C3), from each
  feature's `_all` predicate and its proof `_all_gen` (written once per
  feature, 37 lines for the base). `Scheme` and `Combined Scheme` do not
  apply.
- `inversion` works through the extra constructor: `TPi A B = TPi A' B'`
  and `wf (TPi A B)` for an inductive `wf` over the product's syntax
  invert as today, and `discriminate` separates `TPi A B` from `TS1`.
  With an abbreviation per constructor, patterns and statements keep
  today's names, but `destruct` and `induction` on a `ty` give the two
  wrapping constructors, so every downstream case analysis changes
  shape, and a constructor is no longer a function to pass unapplied.
- Six failed compiles: `cbn` leaves a feature's function with no
  `match` (`s1_ty_ren` returning `TS1_`) folded, so `f_equal` descended
  to `xi = zeta` (twice, until the function matched on its argument);
  `f_equal` on `TC (s1_ty_ren xi c) = TC (s1_ty_ren zeta c)` descended
  past the feature's function to its arguments (fixed with `apply
  f_equal`); a feature lemma that does not use a section hypothesis
  loses it as an argument, so the circle's composition case for `ty`
  takes two arguments fewer than the base's; and one error in the
  scratch script that wrote C2's product from C3's.

### (g2) a flat product

A product's types are flat, today's inductive types with the
features' constructors together. A feature states its clauses of
renaming as equations over the constructors and the final functions,
a class that the product proves by reflexivity, and proves one lemma
per constructor for each law, which the product's skeleton finds by
`eauto` in a hint database:

```coq
(* Laws.v: the statements, shared by the features and the products *)
Definition ext_P rty A := forall xi zeta, (forall n, xi n = zeta n) -> rty xi A = rty zeta A.
(* ext_Q, comp_P and comp_Q likewise *)

(* Circle.v *)
Section Circle.
Context {ty tm : Type} (TS1 : ty) (tbase : tm) (tloop : dim -> tm)
  (s1ind : ty -> tm -> tm -> tm -> tm)
  (rty : (nat -> nat) -> ty -> ty) (rtm : (nat -> nat) -> tm -> tm).
Class CircleRen := {
  r_TS1 xi : rty xi TS1 = TS1;
  r_tbase xi : rtm xi tbase = tbase;
  r_tloop xi r : rtm xi (tloop r) = tloop r;
  r_s1ind xi C b l x : rtm xi (s1ind C b l x)
    = s1ind (rty (up_ren xi) C) (rtm xi b) (rtm xi l) (rtm xi x) }.
Context `{CircleRen}.
Ltac e := unfold ext_P, ext_Q; intros; rewrite ?r_TS1, ?r_tbase, ?r_tloop, ?r_s1ind;
  f_equal; eauto using up_ren_ext.
Lemma s1ind_ext C b l x : ext_P rty C -> ext_Q rtm b -> ext_Q rtm l -> ext_Q rtm x ->
  ext_Q rtm (s1ind C b l x).
Proof. e. Qed.
(* TS1_ext, tbase_ext, tloop_ext, and the four _comp lemmas likewise *)
End Circle.
#[export] Hint Resolve TS1_ext tbase_ext tloop_ext s1ind_ext : ren_ext.

(* C3.v: the inductive types and fixpoints are today's, verbatim *)
#[local] Instance circle_ren : CircleRen TS1 tbase tloop s1ind ty_ren tm_ren.
Proof. constructor; reflexivity. Qed.
(* base_ren likewise *)
Scheme ty_mut := Induction for ty Sort Prop
  with tm_mut := Induction for tm Sort Prop.
Combined Scheme ty_tm_mut from ty_mut, tm_mut.
Lemma ren_ext_all : (forall A, ext_P ty_ren A) /\ (forall t, ext_Q tm_ren t).
Proof. apply ty_tm_mut; intros; eauto with ren_ext typeclass_instances. Qed.
```

- The product is today's `Syntax.v` with two instances, so `Scheme`,
  `Combined Scheme`, `inversion`, `destruct` and every downstream file
  see what they see today. The instances check the product's clauses
  against the features' equations: a clause that differs fails
  `reflexivity`.
- The skeleton is one line per law whatever the number of constructors
  or their order, since `eauto` picks each constructor's case from the
  features' hints. It needs `typeclass_instances`: a feature lemma takes
  every constructor of its feature and the class instance as arguments,
  and only the instance determines the constructors the conclusion does
  not mention.
- The cost is a line per constructor per law in the features, and the
  product's inductive types and fixpoints restated per rung, as today's
  `Syntax.v` is copied; a script could generate them from the features'
  constructors and equations, which the plan's (g2) foresaw.
- One failed compile: the skeleton's `eauto` without
  `typeclass_instances`.

### Measures

| Files | (g1) | (g2) |
| --- | --- | --- |
| Base feature | 102 | 98, and 7 in `Laws.v` |
| Circle feature | 59 | 34 |
| C2 product | 49 | 68, of which 51 today's |
| C3 product | 63, and 10 of tests | 79, of which 60 today's |
| Total | 273 | 286, of which 175 not today's |
| Failed compiles | 6 | 1 |

Today's slice is 151 lines. Each file compiles in under a second. The
(g1) products name four constructors by abbreviation; naming all 21
of C2 and 25 of C3, as downstream files would need, adds about 42
lines. Adding the circle to C2 edited no file of C2's in either: it
added the circle's feature and the C3 product.

Per added function or law the two cost about the same: a function is a
match of one line per constructor in (g1)'s feature, an equation of one
line per constructor in (g2)'s and the product's clause; a law is a
lemma per feature and sort with a shared tactic in (g1), and a lemma of
one line per constructor in (g2). Once per feature, (g1) needs the
`_all` predicates and their proofs, and once per product a hand-written
induction principle.

### The choice: (g2)

The batches that follow use (g2). In lines the two are within 10% on
the probe, but (g1) changes the shape of each product's types: every
downstream `destruct`, `induction` and case analysis on a type or term
would change, each product needs a hand-written induction principle,
and for the judgments of batch 3 each would be a nested indexed family
whose `inversion` goes through two layers and whose mutual induction
principle over five judgments is written by hand. (g2) keeps the
products as they are today, so batch 4's equivalence with today's C3 is
the identity for the syntax, and Rocq's own schemes serve. It also
failed less. Its open cost is the restated product, which batch 2 or 3
can have a script generate from the features if that costs less than
the products it writes.

## Batch 2: the substitutions and their laws

Under (g2), the three substitutions of C2's and C3's `Syntax.v`
(dimension substitution, renaming, substitution) as each feature's
equations, and the twelve laws by induction of `SyntaxLaws.v` and
`SubstLaws.v`, against today's files at `a3ca8804`. Files compile
against the repository's `_build` as in batch 1.

### Method

Five files and a script. `Laws.v`, shared by every feature and product,
holds the laws' motives, one per law for either sort; the statement of
a feature's cases of each law over the feature's `cases`, its premises
the laws proved before it; the lifting of a substitution under a
binder (`scons`, `up`, `dlift`) with the eight lemmas the cases at
binders use; and one tactic per law, given the feature's rewriting
tactic. A feature states its cases once, as the plan's batch 2 asked,
so a law costs one line per feature:

```coq
(* Laws.v *)
Definition rens r s (rtm : (nat -> nat) -> tm -> tm) x :=
  forall xi tau, r xi (s tau x) = s (fun n => rtm xi (tau n)) x.
Definition S_rens := (forall A, sext sty A) -> (forall t, sext stm t) ->
  (forall t, rcomp rtm t) -> (forall t, dren dtm rtm t) ->
  cases (rens rty sty rtm) (rens rtm stm rtm).
Class RVar := e_rvar : forall xi n, rtm xi (var n) = var (xi n).
(* DVar and SVar likewise: the variables' clauses *)
Lemma up_rens (rcomp_tm : forall t, rcomp rtm t) xi tau n :
  rtm (up_ren xi) (up tau n) = up (fun n => rtm xi (tau n)) n.
Ltac law_lift rw := law_start rw; auto; rw_ih; apply_ext;
  first [ apply up_rens | apply dlift_rens | apply up_dsub | apply dlift_dsub
        | apply up_scomp | apply dlift_scomp ];
  unfold rcomp, dren, sren, rens, dsub; intros; auto.

(* Circle.v: its constructors and the six functions are section variables *)
Class CircleEqs := {
  d_s1ind sigma C b l x : dtm sigma (s1ind C b l x)
    = s1ind (dty sigma C) (dtm sigma b) (dtm (dup sigma) l) (dtm sigma x);
  s_s1ind tau C b l x : stm tau (s1ind C b l x)
    = s1ind (sty (up var rtm tau) C) (stm tau b) (stm (dlift dtm tau) l) (stm tau x);
  (* and the other ten clauses *) }.
Definition circle_cases (P : ty -> Prop) (Q : tm -> Prop) : Prop :=
  P TS1 /\ Q tbase /\ (forall r, Q (tloop r)) /\
  (forall C b l x, P C -> Q b -> Q l -> Q x -> Q (s1ind C b l x)).
Ltac rw := rewrite ?d_TS1, ?d_tbase, (* ... *) ?s_s1ind.
Lemma circle_rens : S_rens circle_cases dtm rty rtm sty stm.
Proof. law_lift rw. Qed.
(* the other eleven laws likewise, a line each *)

(* C3.v: today's three files, each law's proof replaced *)
#[local] Instance circle_eqs : CircleEqs var TS1 tbase tloop s1ind ty_dsubst
  tm_dsubst ty_ren tm_ren ty_subst tm_subst.
Proof. constructor; reflexivity. Qed.
Lemma ty_tm_cases P Q : base_cases var TBool (* ... *) P Q ->
  circle_cases TS1 tbase tloop s1ind P Q -> (forall A, P A) /\ (forall t, Q t).
Lemma ren_subst_all : (* today's statement *).
Proof. apply ty_tm_cases; [eapply (B base_rens) | eapply (C circle_rens)]; prem. Qed.
```

The base is the same with C2's 20 constructors other than `var`, 60
clauses and 21 cases. `B` and `C` are local notations passing a
feature's parameters, and `prem` proves the premises from the laws
already proved, through a hint database. The products keep today's
statements, names and derived laws (the `gen` blocks over
`LibCubical.DimSubst` and `TermSubst`), so a downstream file sees what
it sees today; every law is closed under the global context.

A script of 36 lines writes a product's inductive types and its three
fixpoints from its features' constructors and clauses. Its output for
C2 and for C3 is today's text but for layout, constructors in today's
order, and both products compile with it in place of today's text. The
plan asked for it if it cost less than the text it writes, 104 lines in
C2 and 120 in C3.

### What the circle needed of the base

None of the base's text. Its cases at binders use `up` and `dlift`,
whose lemmas need the clauses of the variables, which are the base's
constructor. Those three clauses are classes of their own in `Laws.v`,
which both features take, so the circle states no assumption on the
base: a variation point decided in advance, since otherwise adding the
circle would have moved them out of the base's class.

### Measures

Lines without blank lines and comments:

| Files | Lines |
| --- | --- |
| `Laws.v` | 121 |
| Base feature | 119 |
| Circle feature | 44 |
| Generator script | 36 |
| C2 product, by hand and generated | 195 and 104 |
| C3 product, by hand and generated | 198 and 120 |
| Total by hand | 713 |

Today's three files are 335 lines in C2 and 356 in C3, 691 together.
By hand, (g2) costs 3% more for the two rungs. Each further rung with no
new former costs its product, about 198 lines against a copy of about
356; a former costs a feature like the circle's 44 lines. Of each
product's lines by hand, all but 17 of C3's (its imports, the circle's
instance and notation, the induction lemma's statement, and the twelve
proofs, each naming the circle's case) are the same in C2: today's definitions after the fixpoints (shifts,
`up`, `coe`, `fill`, contexts), the twelve statements, their
projections and the derived laws. Those are files identical but for
their names, which route (b) takes, so a product under both routes
would keep its instances and twelve one-line proofs.

Compile times: `Laws.v` 0.3 s, the base 5.4 s, the circle 0.6 s, each
product 0.5 s, 7.3 s in all, against 2.2 s for today's `SyntaxLaws.v`
and `SubstLaws.v` in both rungs. The base takes 0.3 to 0.5 s a law,
rewriting with its 63 equations twice in each of its 21 cases;
`autorewrite` over a hint database of the same equations took 7.9 s.
A further rung adds 0.5 s.

Nine failed compiles, and one in the `autorewrite` variant:

- the variables' clauses as one class of three fields: a lemma on `up`
  over it, applied by its conclusion, leaves two of the class's
  functions undetermined ("No applicable tactic"), so each clause is a
  class of its own;
- those one-field classes are definitional, and `apply` of a lemma
  taking one leaves it as a goal (twice, before the tactic closed it
  with `auto`);
- the base's tactic missing the variables' clauses;
- `rewrite ?e_rvar` matching `rtm xi (tau n)` with `var := tau`;
- in the products, a feature's lemma with its functions undetermined by
  its conclusion (the `B` and `C` notations fix it), a hint database
  not declared, the circle's cases given `var`, which they do not take,
  and two `gen` notations in one file;
- in the variant, a placeholder for the class instance.

### Against the probe

The probe's (g2) cost a line per constructor for each law. With the
cases stated once, a law costs a line per feature, and its proof is a
tactic per law shared by all features, which matched every case of the
circle and of the base unchanged: the tactics are the cases' common
shape (rewrite the clauses, rewrite with the induction hypothesis,
extensionality at the lifted substitution). What grows with the
constructors is the clauses, a line each in a feature, as in today's
fixpoints, and the cases, a line each. For batch 3 the cases of the
five judgments are the rules, so a feature's rules are stated once as
the cases of their induction, and `judg_ren` is a tactic per feature
or one shared, as here.

## Batch 3: the judgments and renaming

Under (g2) in batch 2's shape, the five judgments of C2's and C3's
`Typing.v` with each feature's rules stated once, and `judg_ren` of
`Renaming.v` as each feature's cases, against today's files at
`4814f14a`.

### Method

A feature states its rules once, as a class over ten predicates: those
its premises are read in (`Pc`, `Py`, `Pt`, `Pyq`, `Ptq`, one per
judgment) and those its conclusions are (`Qc` to `Qtq`). Taken at the
judgments for both, the class is the rules; taken at a judgment paired
with a motive for premises and the motive for conclusions, it is the
feature's cases of an induction over the judgments, its premises
carrying both the derivation and the induction hypothesis:

```coq
(* CircleJ.v: one field per rule, 10 for the circle, 77 for the base *)
Class CircleRules {ty tm : Type} (TS1 : ty) (* ... the syntax the rules name *)
  (Pc Qc : list cof -> list ty -> Prop) (* ... and the other four pairs *) := {
  r_W_s1 phi Gamma : Pc phi Gamma -> Qy phi Gamma TS1;
  r_T_s1ind phi Gamma C b l x : Py phi (TS1 :: Gamma) C ->
    Pt phi Gamma b (ty_subst1 tbase C) -> (* ... *) Pt phi Gamma x TS1 ->
    Qt phi Gamma (s1ind C b l x) (ty_subst1 x C);
  (* ... *) }.

(* JLaws.v, shared: a judgment paired with a motive, renaming's motives *)
Definition Bt (J M : list cof -> list ty -> tm -> ty -> Prop) phi Gamma t A :=
  J phi Gamma t A /\ M phi Gamma t A.
Definition Rt phi Gamma t A := forall xi Delta,
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> has_ty phi Delta (tm_ren xi t) (ty_ren xi A).

(* CircleJ.v: its cases of renaming, against stated assumptions *)
Lemma circle_ren : S_ren (CircleRules TS1 (* ... *)) rty rtm ren_ok wf_ctx wf_ty has_ty ty_eq tm_eq.
Proof using All.
  ren_start ren_ok dshift_ctx TS1; autorewrite with rnorm; intros;
  [> eapply r_W_s1 | eapply r_T_base | (* ... the circle's ten rules *) ];
  autorewrite with rnorm; eauto with ren.
Qed.

(* P3.v, the product over today's C3 modules *)
#[local] Instance circle_rules : CR wf_ctx wf_ctx wf_ty wf_ty has_ty has_ty
  ty_eq ty_eq tm_eq tm_eq := {| r_W_s1 := Typing.W_s1; (* ... *) |}.
Lemma judg_cases Mc My Mt Myq Mtq : BR (Bc wf_ctx Mc) Mc (* ... *) ->
  CR (Bc wf_ctx Mc) Mc (* ... *) -> (forall phi Gamma, wf_ctx phi Gamma -> Mc phi Gamma) /\ (* ... *).
Proof.
  intros HB HC; destruct HB, HC; apply judg_mut; intros;
  match goal with H : forall _, _ |- _ =>
    eapply H; unfold Bc, By, Bt, Byq, Btq; repeat split; eassumption end.
Qed.
Theorem judg_ren' : (* today's statement of judg_ren *).
Proof. apply judg_cases; [exact (base_ren (* ... *)) | exact (circle_ren (* ... *))]. Qed.
```

The feature's tactic is today's: instantiate the induction hypotheses at
the renaming, apply the rule, normalize the renamings, `eauto`. It
applies the rule by a list in the class's order, as today's
`judg_ren` does in the constructors' order. The rules' syntax, the
derived operations they name (`ty_subst1`, `com_pi`, `equiv` and the
others), the judgments and `ren_ok` are section variables, and what
the cases use of the rest of the rung are hypotheses: 18 for the base
(today's laws of renaming at `ty_subst1`, `com_pi` and the like, and
of `ren_ok`), 9 for the circle. A product passes today's lemmas for
them, and checks the features' rules against today's constructors by a
record of one line per rule. The products build over today's modules,
not restatements, since under (g2) a product's text is today's: the
features are checked against today's C2 and C3 unchanged, and the
products' `judg_ren'` has today's statement, about today's judgments,
and is closed under the global context.

A script of 24 lines writes a product's five inductive judgments from
its features' rule classes. For C2 its output is today's rules in
today's order but for layout. For C3 it gives today's 87 rules, but
the circle's after the base's in each judgment, where today's C3 puts
`T_base` to `T_s1ind` before `T_abort` and its equations before
`E_absurd`: a rung's constructors come in its features' order. Proofs
that list the cases in order, as today's `judg_ren` and the other
users of `judg_mut` do, then follow that order; the products'
`judg_cases` does not depend on it.

### What the circle needed of the base

None of the base's text, but three of its parts, stated as the
circle's assumptions: the base's `com`, which the rule `E_s1ind_com`
names, with its clause of renaming; and the base's rule `C_cons`, by
which the circle's cases extend a context by `TS1`. The circle also
needed `ren_ok_up` at `TS1`, a lemma of its own, as the base has one
at `TBool`. The base needed no variation point beyond batch 2's.

### Measures

The rules are one line each where today's wrap, so lines say little;
words (whitespace-separated, without comments) compare the text:

| Files | Words | Lines |
| --- | --- | --- |
| `JLaws.v` | 584 | 54 |
| Base feature, rules and renaming | 3251 and 2034 | 235 |
| Circle feature, rules and renaming | 537 and 692 | 74 |
| C2 product by hand | 1169 | 118 |
| C3 product by hand | 1370 | 132 |
| Total by hand | 9637 | 613 |

A product by hand is today's text other than the judgments and
`judg_ren`'s proof (the definitions of `com_pi`, `com_sigma` and
`com_path`, C3's `s1ind_com`, and `Renaming.v`'s other lemmas), with
its instances and `judg_cases`. Generated: the judgments, 3032 words in
C2 and 3422 in C3, and the records checking the rules, 232 and 263.
Today's `Typing.v` and `Renaming.v` are 4211 words in C2 and 4710 in C3,
8921 together: by hand (g2) costs 8% more for the two rungs, and a
further rung about 1370 words against a copy of about 4710. Of the
base's 2034 words of renaming, 686 are the 21 `Let`s that fix its
clauses of renaming for rewriting and 414 the statements of its
assumptions, which today's file takes from its imports.

Compile times: 6.0 s for `JLaws.v` (0.3), the base (4.1), the circle
(0.6) and the two products (0.5 each), against 12.3 s for today's two
`Renaming.v` (6.6 and 5.7). A further rung adds 0.5 s.

Five failed compiles, and one slow one:

- a class field as a rewrite hint, its parameters unfixed;
- the circle's cases missing `ren_ok_up` at `TS1`;
- a name in an `intros` already used by a section variable;
- in the product, two of the base's helper lemmas named as today's
  (`C_cons`) shadowing them, and today's `E_refl` shadowed by
  `Entailment.E_refl` in the records;
- the base's cases took 54 s, `autorewrite ... in *` on every
  hypothesis of each case, the section's assumptions among them;
  rewriting the induction hypotheses while they were premises of the
  goal brought it to 4 s.

## Batch 4: the extensibility test

The counts across batches 2 and 3, and the stretch product: Glue split
from the base as a feature of its own, C2 and C3 rebuilt from three
features, and a product no rung has, the base without Glue plus the
circle. Against today's files at `d1e2c5a9`.

### Adding the circle to C2

Over batches 2 and 3, adding the circle edited no file of the base:
it added the circle's two features, its syntax (`Circle.v`) and its
rules with their cases of renaming (`CircleJ.v`), and C3's products.
No module was needed for the base's interaction with the circle. The
interaction is three parts of the base that the circle's files take as
section variables and assumptions: the base's `com`, which its rule
`E_s1ind_com` names, with `com`'s clause of renaming; the base's rule
`C_cons`, by which its cases extend a context by `TS1`; and, through
`up` and `dlift`, the clauses of the variables. Two variation points
were decided in advance, in the shared files rather than the base:
the variables' clauses as classes of their own (batch 2), and the rules
as a class over the predicates their premises and conclusions are read
in, which makes them both the rules and the cases (batch 3).

### Glue split from the base

The base of batches 2 and 3 holds Glue, so Glue's split edits it: the
base's syntax loses `TGlue`, `glue` and `unglue`, their nine clauses
and three cases, and its rules lose Glue's twelve and the assumptions
only they use (on `equiv`, `equiv_fun` and `com_glue`). This is what
Glue in the base costs, where a variation point was not taken in
advance. The scripts that wrote the base in batches 2 and 3 from
today's text, given a set of constructors or rules, wrote both halves.
Glue's rules take three parts of the base as assumptions, as the
circle's do: `app`, which its rules apply to `equiv_fun f`, and `com`,
each with its clause of renaming, and the weakening of a context's
cofibrations. Its cases of renaming bind no term variable of a closed
type, so `JLaws.v` gained a variant of the tactic that starts a case
without that instance: an addition, no existing text changed. Every
feature's file built on its first compile once `JLaws.v` was rebuilt.

| Files | Words before | Words after |
| --- | --- | --- |
| Base's syntax | 1783 | 1517 |
| Glue's syntax | | 590 |
| Base's rules and renaming | 5304 | 4259 |
| Glue's rules and renaming | | 1442 |

A feature costs about 320 words of syntax and 400 of rules beyond its
clauses and rules: its section's variables, its class's header, a line
per law, and its assumptions.

C2 rebuilt from the base and Glue, and C3 from the base, Glue and the
circle, prove today's laws and today's `judg_ren` as before (batch 2's
and 3's products, with one more feature in each dispatch).

### The base without Glue plus the circle

No feature was edited. The product's syntax and laws are C3's text,
which names no Glue, with its types and fixpoints generated from the
base and the circle (306 lines, the twelve laws closed). Its judgments
are generated from the two features' rules, 75 of them (C3's 87 less
Glue's 12), with C3's definitions of the Kan operations at Π, Σ and
paths and of `s1ind_com`, and its `judg_ren'` is today's statement
with seven premises, the lemmas of files outside the slice
(`Induction.v`'s renaming of the Kan operations and of `s1ind_com`,
`ContextLaws.v`'s `ren_ok_dshift`, and the weakenings of `CofStability.v`
and `DimStability.v`), and is closed. Of its 4269 words, the
judgments (2798) and the records checking the rules (227) are
generated; the rest is C3's text and the product's dispatch. Writing
it took scripts over C3's text and no new proof but a line for
`tm_ren_up_shift`, which C3 proves in a file outside the slice.

Compile times: the base's syntax 2.8 s and rules 2.7 s, Glue's 0.5 s
and 0.5 s, the stretch product's syntax and laws 0.5 s and its
judgments 0.6 s.

Seven failed compiles, none in a feature's proofs: a literal `\n` in
lines a script wrote (three files), a pattern of a script that took
`(B :: Gamma)` for a binder (two), a definition a script wrote twice,
and Glue's rules compiled before the tactic they use was compiled into
`JLaws.v`.
