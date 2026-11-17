# Level variables for D5, by instantiation

Owner decision of 2026-11-17, relayed by another session
([decisions](../process/decisions.md)): Quince's universe-polymorphic
theorems are to be checked once each, by a variant of D5 whose
declarations bind level variables, and the first step is this
experiment. No feature is asked yet. Its setup is decided under the
reversible-decision rule (decisions.md, 2026-11-17). Like the
[inductive families](inductive-families.md) experiment, it works on
scratch files outside the repository and changes no file under
`theories/`; they are reproduced in full under "Scratch code", so that
the next batch starts from them.

## Question

Does the route by instantiation give the variant, and at what cost? A
declaration binds level variables under constraints; its judgment
holds when, for every assignment of natural numbers that meets the
constraints, its instance holds in D5 (D5-Sig for a signature). At an
assignment, a maximum is a number and a lift across a gap is that many
`cLift`s. D5, D5-Sig and `LibLogRel` stay unchanged. In particular:

- whether Stab, Safe and Norm follow from D5's and D5-Sig's at an
  instance;
- what a sound checker takes, one that accepts only when every
  instance holds, which is all the bridge that would check Quince's
  terms needs;
- what a decider would need beyond it: complete reasoning on level
  constraints, and conversion that does not depend on the value of a
  level.

Outcomes. If the route works on the small system, the variant is
planned as a feature over D5-Sig by this route. If it fails, the
experiment records where. The other route, `LibLogRel`'s levels drawn
from any well-founded order in place of `nat`, would reopen cells of
D3, D4 and D5, so it is the owner's to decide and is not started here.

What the small system leaves out, which the result therefore does not
show: D5's formers but Π, ℕ, the universes, decoding and the codes of
the universe, ℕ and Π (the others take no level, or one as `cNat`
does, and would add cases, not questions); polymorphic inductive
families, since item 8 is still being built; level inference.

Budget: six batches, from 2026-11-17. Parts, in order:

1. The specification on the fragment, over D5: levels, constraints,
   instances, judgments by instantiation; level substitution; Stab,
   Norm and Safe at an instance. Done, batch 1.
2. Declarations binding level variables in a signature over D5-Sig, a
   use of a constant naming level expressions; what an instance of a
   signature is when one axiom is used at several levels; Stab, Safe
   and Norm from D5-Sig's. Done, batch 2.
3. A sound decision of the rules' side conditions, entailment of
   `e1 ≤ e2` and `e1 < e2` by the constraints, proved sound against
   assignments. Done, batch 3.
4. A sound checker for the fragment: inference and checking with level
   expressions, conversion with the lifts' laws, accepting only
   judgments that hold at every instance. Done, batch 4.
5. What a decider needs beyond it: completeness of the entailment
   (a maximum on the right is a disjunction), and whether conversion at
   every instance is decided by one check on the polymorphic terms.
   Done, batch 5, with completeness itself unproved.
6. Verdict. Done, 2026-11-17: the route works, and the variant is
   planned (below).

## Batch 1, 2026-11-17

Scratch file `LevelVars.v` (below, 325 lines), compiled against the
built tree; no admitted step.

- Levels are variables, numbers, successor and maximum; constraints
  `<`, `≤` and `=` between level expressions. Bezem, Coquand, Dybjer
  and Escardó (arXiv 2212.03284v5, §5, p. 8) take constraints as lists
  of equations between level expressions; `≤` is such an equation
  through the maximum (`e1 ∨ e2 = e2`), so their form and this one
  express the same constraints, `<` through the successor.
- The fragment's terms are D5's but for level expressions in place of
  D5's numbers (`tSort`, `cU`, `cNat`) and a lift across a gap,
  `pLift e1 e2 a`, whose instance is `leval e2 - leval e1` `cLift`s.
  An instance commutes with renaming and with substitution, each by one
  induction on the fragment's terms (`inst_pren`, `inst_psubst`, 12
  lines), and with level substitution (`inst_plsub`, 2 lines).
- The judgments are D5's at every instance meeting the constraints.
  Level substitution, weakening by a variable and substitution of a
  term follow from D5's at the instance in one or two lines each
  (`ptyping_lsub`, `ptyping_wk1`, `ptyping_subst1`); so do
  normalization (`ptm_norm`) and canonicity at ℕ (`pnat_canonicity`).
  So Stab, Norm and Safe of the fragment follow from D5's at an
  instance, with no lemma of D5 restated.
- Each rule of the fragment is D5's at the instance (`pty_lam`,
  `pty_app`, `pty_cProd` and the others, one line each); the lift's
  rule (`pty_lift`) iterates `wfTermcLift` across the gap. The side
  conditions are semantic, `forall s, csat s C -> leval s e1 <= leval s
  e2`: a checker needs a decision of them (part 3).
- Rocq's `up@{u v | u <= v} (A : Type@{u}) : Type@{v} := A` is typed
  (`up_typed`), and its instance at `a` and `max(a, b)`, which Rocq's
  syntax refuses, follows by level substitution under no constraint
  (`up_at_max`).
- A lift's instance has a shape that depends on the assignment: across
  no gap it is the code itself. So conversions hold by the levels'
  arithmetic (`pconv_lift_refl`, `pconv_lift_lift`), and a checker
  must decide them from the constraints, not from the terms' shapes
  (parts 4 and 5).
- Normalization is per instance: each instance has a normal form, not
  the polymorphic term. Whether one normal form serves every instance
  bears on a decider (part 5).

## Batch 2, 2026-11-17

Scratch file `LevelSig.v` (below, 669 lines, 173 of them in proofs),
compiled against the built tree, beside batch 1's and not importing it;
no admitted step, and every theorem closed under the global context.

- A use of a constant, `sConst c es`, names a declaration by its index
  into the signature, in a namespace of its own that binders do not
  shift, and the levels it is used at, as level expressions. A
  declaration binds the level variables of its type and body under
  constraints (`PAx C A`, `PDef C A t`). Opaque constants are left out:
  at an instance they are axioms whose body is checked.
- An instance of a signature is taken at a list of uses: for each
  declaration, the finite list of levels it is used at. Each use is a
  declaration of D5-Sig, so an axiom used at two levels is two axioms
  (`isig_two_levels`), and a constant at levels `ls` is the position of
  `ls` among its declaration's uses. D5-Sig is unchanged.
- A judgment over a signature holds when, at every assignment meeting
  its constraints, each use in it names a declaration at levels meeting
  that declaration's constraints, and D5-Sig's judgment of its instance
  holds at every list of uses that fits the signature and covers the
  judgment. A list fits when its uses meet their declarations'
  constraints and it holds the uses each declaration makes at those
  levels. Every fitting list, not one: a constant's rule must hold
  whatever else the list holds, and weakening adds declarations.
- The condition on uses keeps the judgments from being vacuous: a use
  at levels its declaration refuses has no fitting list. With it, a
  fitting list exists (`fits_exist`): the uses closed through the
  signature, finite because a declaration uses only those before it
  (`ufrom`, 20 lines of proof).
- The instance at a fitting list is a well-formed signature of D5-Sig
  (`isig_wf`), by D5-Sig's weakening past the uses placed after each.
- A constant's rule (`psig_const`): used at levels at which the
  constraints entail its declaration's, a constant has its declared
  type at those levels, by D5-Sig's typing of constants and its
  weakening. The side condition is semantic, as batch 1's are (part 3).
- Level substitution (`psig_lsub`, 3 lines) and weakening of the
  signature by a declaration (`psig_wk`, 14 lines) follow from D5-Sig's;
  Norm (`psig_tm_norm`) and Safe (`psig_subject_reduction`) are D5-Sig's
  at the instance, two lines each. So Stab, Safe and Norm follow from
  D5-Sig's, with no lemma of D5-Sig restated.
- Two uses of a constant whose levels agree at every assignment meeting
  the constraints are one constant at each instance, so convertible by
  the levels' arithmetic (`psig_const_conv`; `T@{max(u, v)}` and
  `T@{v}` under `u ≤ v`, `T_max`), as batch 1's lifts are: a checker
  decides such conversions from the constraints (parts 4 and 5).
- What it costs. Constants are variables of D5-Sig, so the instance
  shifts them past later declarations, and the shift commutes with the
  instance only on closed terms (`inst_kren`): declarations' types and
  bodies, and the terms that `psig_wk` weakens, are closed. The
  judgments over a signature have no local context, as D5-Sig's have
  none, so a binder is D5's at the instance: the type `T@{0} → T@{1}`
  is checked at D5's level (`T_two_levels`, 24 lines). Rules over a
  signature with a local context, which a checker would follow, need
  the instance to commute with substitution in the presence of
  constants; not done here.

## Batch 3, 2026-11-17

Scratch file `LevelEntail.v` (below, 268 lines, 96 of them in proofs),
compiled against the built tree and batch 1's `LevelVars.v`, which it
imports; no admitted step, and every theorem closed under the global
context.

- A level expression is the maximum of its atoms, each a variable or
  zero plus an offset (`lnf`): every atom is below the expression and
  one attains it (`lnf_le`, `lnf_attained`).
- A constraint `e1 + k ≤ e2` whose right side is one atom gives a
  weighted edge `u ≤ v + w`, `w` an integer, from each atom of `e1`;
  `<` is `k = 1` and `=` both directions. A maximum on the right is a
  disjunction, which an edge cannot say, and gives none. Each variable
  also gets an edge `0 ≤ u`. Every edge holds at every assignment
  meeting the constraints (`gedges_valid`).
- The decision (`entails_k`) runs Bellman–Ford from each atom of `e1`
  for one round more than there are edges: it accepts when a path
  bounds every atom of `e1` by an atom of `e2`, or when a cycle has
  negative weight, so that no assignment meets the constraints. Its
  soundness (`entails_k_sound`, 18 lines; `relax_sound`, 15) needs no
  property of shortest paths: every bound a round computes is a valid
  inequality, whatever the number of rounds.
- From it, a decision of each constraint (`centails_sound`) and of
  level substitution's side condition (`lentails_dec_sound`), and the
  rules with decided side conditions (`pty_lift_dec`, `pty_cU_dec`,
  `ptyping_lsub_dec`, one line each). Batch 1's `up_typed` and
  `up_at_max` follow with their conditions closed by `reflexivity`
  (`up_typed_dec`, `up_at_max_dec`).
- Decided by computation: a path (`u ≤ v`, `v < w` give `u < w`), a
  maximum on the left, a constant against a variable, a successor, and
  inconsistent constraints (`u < u` gives `5 ≤ 0`). Refused: `u ≤
  max(v, w)` under itself (`entails_max_right_refused`), the
  disjunction part 5 asks about.
- What it costs. The decision is sound, not complete: a maximum on the
  right of a constraint is dropped, and a constant atom on the right is
  kept even where a variable atom dominates it (`max(u, 0)`), which a
  normalisation of the atoms would remove. A constraint whose right
  side is one atom says exactly what its edges say; whether the
  decision is complete for such constraints, and what a maximum on the
  right of the entailed inequality needs, are part 5's questions.

## Batch 4, 2026-11-17

Scratch file `LevelCheck.v` (below, 333 lines, about 165 of them in
proofs), compiled against the built tree beside batches 1 and 3's,
which it imports; no admitted step, and every theorem closed under the
global context.

- The checker runs on fuel, as five functions defined together: the
  type of a term, the check of a type returning its decoded form, the
  decoded form of `El a` for a code `a`, the check of a term against a
  type, and the level of a code. A call at one fuel calls the others
  at one less, since a type got by substituting into a product's
  codomain is checked again, not decoded once and for all.
- A type's decoded form applies D5's laws for decoding the codes
  (`El` of `cU`, `cNat` and `cProd`) and the lift's (`El` of a lift is
  `El` of the code, across any gap, by induction on the gap); a code
  headed by a variable or an application stays `El a`. Two types are
  convertible when their decoded forms are equal up to levels, levels
  compared by batch 3's entailment both ways. Such terms have one
  instance at every assignment meeting the constraints (`peqb_inst`),
  so their conversion at an instance is reflexivity.
- The side conditions, `j < e` for `cU e j`, `e1 ≤ e2` for a lift and
  equal levels for a product code's parts, are batch 3's decision.
- Soundness (`checker_sound`, 82 lines, one induction on the fuel over
  the five functions, a case for each rule): each answer holds at every
  instance meeting the constraints, by D5's rule at the instance. No
  lemma of D5 is restated, and no inversion of D5's typing is used,
  since each function checks the premises its rule needs. A checked
  context is well formed and a checked judgment holds
  (`pcheck_sound`); Norm and canonicity at ℕ of a checked closed term
  follow from batch 1's (`pcheck_norm`, `pcheck_nat_canonicity`, one
  line each).
- Decided by computation, at fuel 10: batch 1's `up`; the polymorphic
  identity; an element of `El (lift A)` used as one of `El A` under
  `u ≤ v`; `cNat` at `max(u, v)` as a code at `v` under `u ≤ v`; a
  product code decoded to `ℕ → ℕ`. Refused: `cU v u` under `u ≤ v`
  alone.
- What it costs and leaves out. The checker reduces no term: a
  variable of type `El ((λ a. a) (cNat u))` has type `ℕ` at every
  instance (`beta_holds`, by D5's β at the instance), and the checker
  refuses it (`beta_refused`). Codes are compared syntactically up to
  levels, so neither η nor D5's laws pushing a lift into a code
  (`cLift (cNat l) ≅ cNat (S l)`) are used, and a product code is
  accepted only when its parts' levels are equal, since no lift is
  inserted. So the checker is sound, not complete; part 5 asks what a
  decider needs beyond it: reduction of polymorphic terms whose result
  does not depend on the assignment, and complete entailment.

## Batch 5, 2026-11-17

Scratch files `LevelReduce.v` (below, 299 lines, about 150 of them in
proofs) and `LevelSplit.v` (148 lines, about 50 in proofs), compiled
against the built tree beside the earlier batches' files, which they
import; no admitted step, and every theorem closed under the global
context.

- Weak-head β-reduction of the fragment's terms, by fuel (`pwh`): at
  every assignment, its result's instance is reached from the term's by
  D5's untyped reduction (`pwh_red`, 7 lines), since an instance
  commutes with substitution (batch 1). No level enters a β-step, so
  this reduction needs no side condition.
- The checker with codes reduced: as batch 4's, but `El a`, for a code
  `a` that is no code former, is decoded from `a`'s reduct, and again
  if that is a former. Sound through D5's subject reduction
  (`subject_reduction`, `subject_reduction_raw`), whose conclusions are
  `inhabited`, so the checker's judgments are D5's inhabited at each
  instance (`qcheck_sound`; `qchecker_sound`, 97 lines against batch
  4's 82, the extra lines unpacking `inhabited`). Batch 4's refusal is
  accepted (`beta_checked`), as is a code chosen by a function of a
  type, `(λ a. cProd a a) (cNat u)` decoded to `ℕ → ℕ`; batch 4's
  examples still pass.
- A maximum on the right of a constraint, by cases (`entails_split`):
  each inequality `e1 ≤ max(a1, …, an)` is replaced, in one branch per
  `ai`, by `e1 ≤ ai` and `aj ≤ ai` for every `j`, so every branch has
  one atom on each right side; the entailment is accepted when every
  branch entails it. Sound (`entails_split_sound`) because at each
  assignment some atom attains the maximum (`branches_cover`, 14
  lines). Each branch is equivalent to the original under its choice,
  so the split loses nothing; the branches multiply, one per atom of
  each maximum. Batch 3's refusal `u ≤ max(v, w) ⊢ u ≤ max(v, w)` is
  accepted, and so is `u ≤ max(v, w), v ≤ x, w ≤ x ⊢ u ≤ x`, which
  batch 3's decision refuses.
- Batch 3's decision takes time exponential in its rounds as written:
  each round of Bellman–Ford is a function calling the round before at
  each edge into the node asked for. On the second example's two
  branches, seven constraints each, it did not finish within 90 seconds
  under `vm_compute`. Tabulating each round on the nodes before the next
  starts (`dist_tab`, `entails_t`, sound by the same proof) decides the
  example in 0.6 seconds.
- What stays open, for the verdict. Completeness of the entailment for
  constraints with one atom on each right side, the classical property
  of shortest paths over difference constraints, is not proved here, so
  neither is completeness of the split. The reduction leaves out D5's
  laws pushing a lift into a code former (`cLift (cNat l) ⤳ cNat (S
  l)` and the others) and `El` of a lifted neutral (`El (cLift n) ⤳ El
  n`). These are uniform in the gap: at every instance a lift of
  `cNat e1` across the gap to `e2` reduces to `cNat e2`, so a
  polymorphic step can take them under the decided condition `e1 ≤
  e2`. A lift of a neutral is the one form whose instance's shape
  depends on the assignment, since D5 counts a lift of a neutral as
  neutral (`whne_cLift`): it is `n` across no gap and `cLift n` across
  one. A decider would compare two such lifts by their gaps, which is
  where the entailment's completeness enters conversion.

## Verdict, 2026-11-17

The route works on the small system, at the costs below; by the
question's outcomes, D5's variant with universe-polymorphic
declarations is planned as a feature over D5-Sig by this route, in
[`../plans/d5-levels.md`](../plans/d5-levels.md). The verdict is the
sixth batch of six, and no file under `theories/` changed.

- Stab, Safe and Norm follow from D5's and D5-Sig's at an instance,
  each in one to fourteen lines, with no lemma of D5 or D5-Sig restated
  (batches 1 and 2). The instance commutes with renaming, substitution
  and level substitution by one induction on the terms each, and the
  instance of a signature at a fitting list of uses is a well-formed
  D5-Sig signature, a fitting list always existing.
- A sound checker takes: a decision of entailment between level
  constraints, sound by valid inequalities alone (batch 3), with a
  maximum on the right decided by cases on the atom attaining it
  (batch 5), and each round of the shortest-path search tabulated,
  without which it is exponential; a checker on fuel comparing decoded
  types up to levels, by that entailment (batch 4); and weak-head
  β-reduction of codes, which is D5's reduction at every instance and
  needs no side condition (batch 5). Its soundness is one induction on
  the fuel, by D5's rules and subject reduction at the instance, with
  no inversion of D5's typing. That is all the bridge to Quince's terms
  asks for.
- What a decider needs beyond it, open: completeness of the entailment
  for constraints with one atom on each right side (the classical
  property of shortest paths over difference constraints), and with it
  the split's; D5's laws pushing a lift into a code former, which are
  uniform in the gap and so a polymorphic step under the decided
  condition `e1 ≤ e2`; and the lift of a neutral code, the one form
  whose instance's shape depends on the assignment (no `cLift` across
  no gap, one across a gap), which a decider compares by the gaps, so
  that the entailment's completeness enters conversion.
- Costs the variant carries: constants are variables of D5-Sig, so the
  instance shifts them past later declarations and commutes with that
  shift only on closed terms; judgments over a signature have no local
  context, as D5-Sig's have none, and rules with a local context need
  the instance to commute with substitution in the presence of
  constants, not done here; an axiom used at two levels is two axioms
  of the instance. Left out, as the setup says: D5's formers but Π, ℕ,
  the universes and their codes, which add cases and no question;
  polymorphic inductive families; level inference.

## Scratch code

`LevelVars.v`, compiled with `rocq compile -R <the build's
theories directory> Loquat`:

```coq
From Stdlib Require Import List Lia PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties Substitution
  Normalisation Consistency.
From Loquat.MLTTTarget.TypingProperties Require Import NormalisationDefinition.
Import DeclarativeTypingData.

(** * Levels and constraints *)

Inductive lvl : Type :=
  | LVar (n : nat) | LNum (k : nat) | LSucc (e : lvl) | LMax (e1 e2 : lvl).

Fixpoint leval (s : nat -> nat) (e : lvl) : nat :=
  match e with
  | LVar n => s n
  | LNum k => k
  | LSucc e => S (leval s e)
  | LMax e1 e2 => Nat.max (leval s e1) (leval s e2)
  end.

Inductive cstr : Type := CLt (e1 e2 : lvl) | CLe (e1 e2 : lvl) | CEq (e1 e2 : lvl).

Definition csat1 (s : nat -> nat) (c : cstr) : Prop :=
  match c with
  | CLt e1 e2 => leval s e1 < leval s e2
  | CLe e1 e2 => leval s e1 <= leval s e2
  | CEq e1 e2 => leval s e1 = leval s e2
  end.

Definition csat (s : nat -> nat) (C : list cstr) : Prop := forall c, In c C -> csat1 s c.

Fixpoint lsub (th : nat -> lvl) (e : lvl) : lvl :=
  match e with
  | LVar n => th n
  | LNum k => LNum k
  | LSucc e => LSucc (lsub th e)
  | LMax e1 e2 => LMax (lsub th e1) (lsub th e2)
  end.

Definition lcomp (s : nat -> nat) (th : nat -> lvl) : nat -> nat := fun n => leval s (th n).

Arguments lcomp : simpl never.

Lemma leval_lsub s th e : leval s (lsub th e) = leval (lcomp s th) e.
Proof. induction e; cbn; try reflexivity; congruence. Qed.

Definition csub (th : nat -> lvl) (c : cstr) : cstr :=
  match c with
  | CLt e1 e2 => CLt (lsub th e1) (lsub th e2)
  | CLe e1 e2 => CLe (lsub th e1) (lsub th e2)
  | CEq e1 e2 => CEq (lsub th e1) (lsub th e2)
  end.

Lemma csat1_csub s th c : csat1 s (csub th c) <-> csat1 (lcomp s th) c.
Proof. destruct c; cbn; rewrite !leval_lsub; reflexivity. Qed.

(** * Terms with level expressions *)

Inductive pterm : Type :=
  | pRel (n : nat)
  | pSort (e : lvl)
  | pProd (A B : pterm)
  | pLambda (A t : pterm)
  | pApp (t u : pterm)
  | pNat | pZero | pSucc (t : pterm)
  | pEl (a : pterm)
  | pcU (e j : lvl)
  | pcNat (e : lvl)
  | pcProd (a b : pterm)
  | pLift (e1 e2 : lvl) (a : pterm).

(** An instance at an assignment: a lift across a gap is that many [cLift]s. *)
Fixpoint inst (s : nat -> nat) (t : pterm) : term :=
  match t with
  | pRel n => tRel n
  | pSort e => tSort (leval s e)
  | pProd A B => tProd (inst s A) (inst s B)
  | pLambda A t => tLambda (inst s A) (inst s t)
  | pApp t u => tApp (inst s t) (inst s u)
  | pNat => tNat
  | pZero => tZero
  | pSucc t => tSucc (inst s t)
  | pEl a => tEl (inst s a)
  | pcU e j => cU (leval s e) (leval s j)
  | pcNat e => cNat (leval s e)
  | pcProd a b => cProd (inst s a) (inst s b)
  | pLift e1 e2 a => Nat.iter (leval s e2 - leval s e1) cLift (inst s a)
  end.

Fixpoint plsub (th : nat -> lvl) (t : pterm) : pterm :=
  match t with
  | pRel n => pRel n
  | pSort e => pSort (lsub th e)
  | pProd A B => pProd (plsub th A) (plsub th B)
  | pLambda A t => pLambda (plsub th A) (plsub th t)
  | pApp t u => pApp (plsub th t) (plsub th u)
  | pNat => pNat
  | pZero => pZero
  | pSucc t => pSucc (plsub th t)
  | pEl a => pEl (plsub th a)
  | pcU e j => pcU (lsub th e) (lsub th j)
  | pcNat e => pcNat (lsub th e)
  | pcProd a b => pcProd (plsub th a) (plsub th b)
  | pLift e1 e2 a => pLift (lsub th e1) (lsub th e2) (plsub th a)
  end.

Lemma inst_plsub s th t : inst s (plsub th t) = inst (lcomp s th) t.
Proof. induction t; cbn; rewrite ?leval_lsub; congruence. Qed.

Fixpoint pren (xi : nat -> nat) (t : pterm) : pterm :=
  match t with
  | pRel n => pRel (xi n)
  | pSort e => pSort e
  | pProd A B => pProd (pren xi A) (pren (upRen_term_term xi) B)
  | pLambda A t => pLambda (pren xi A) (pren (upRen_term_term xi) t)
  | pApp t u => pApp (pren xi t) (pren xi u)
  | pNat => pNat
  | pZero => pZero
  | pSucc t => pSucc (pren xi t)
  | pEl a => pEl (pren xi a)
  | pcU e j => pcU e j
  | pcNat e => pcNat e
  | pcProd a b => pcProd (pren xi a) (pren (upRen_term_term xi) b)
  | pLift e1 e2 a => pLift e1 e2 (pren xi a)
  end.

Lemma iter_cLift_ren k xi a : ren_term xi (Nat.iter k cLift a) = Nat.iter k cLift (ren_term xi a).
Proof. induction k as [|k IH]; [reflexivity|]; rewrite !Nat.iter_succ; cbn [ren_term subst_term]; rewrite IH; reflexivity. Qed.

Lemma iter_cLift_subst k sg a : subst_term sg (Nat.iter k cLift a) = Nat.iter k cLift (subst_term sg a).
Proof. induction k as [|k IH]; [reflexivity|]; rewrite !Nat.iter_succ; cbn [ren_term subst_term]; rewrite IH; reflexivity. Qed.

Lemma inst_pren s xi t : inst s (pren xi t) = ren_term xi (inst s t).
Proof.
  revert xi; induction t; intros xi; cbn; rewrite ?iter_cLift_ren; congruence.
Qed.

Definition pup (tau : nat -> pterm) : nat -> pterm :=
  fun n => match n with 0 => pRel 0 | S n => pren S (tau n) end.

Fixpoint psubst (tau : nat -> pterm) (t : pterm) : pterm :=
  match t with
  | pRel n => tau n
  | pSort e => pSort e
  | pProd A B => pProd (psubst tau A) (psubst (pup tau) B)
  | pLambda A t => pLambda (psubst tau A) (psubst (pup tau) t)
  | pApp t u => pApp (psubst tau t) (psubst tau u)
  | pNat => pNat
  | pZero => pZero
  | pSucc t => pSucc (psubst tau t)
  | pEl a => pEl (psubst tau a)
  | pcU e j => pcU e j
  | pcNat e => pcNat e
  | pcProd a b => pcProd (psubst tau a) (psubst (pup tau) b)
  | pLift e1 e2 a => pLift e1 e2 (psubst tau a)
  end.

Lemma inst_psubst s tau t : inst s (psubst tau t) = subst_term (fun n => inst s (tau n)) (inst s t).
Proof.
  induction t in tau |- *; cbn; rewrite ?iter_cLift_subst; try (f_equal; auto; fail).
  all: f_equal; [auto |]; match goal with IH : forall tau, inst _ (psubst tau ?b) = _ |- context [psubst _ ?b] => rewrite IH end;
    apply ext_term; intros [|n]; cbn; [reflexivity |]; unfold funcomp; rewrite inst_pren; reflexivity.
Qed.

Definition psubst1 (u t : pterm) : pterm := psubst (fun n => match n with 0 => u | S n => pRel n end) t.

Lemma inst_psubst1 s u t : inst s (psubst1 u t) = (inst s t)[(inst s u)..].
Proof.
  unfold psubst1; rewrite inst_psubst; apply ext_term; intros [|n]; reflexivity.
Qed.

(** * Judgments by instantiation *)

Definition pctx (s : nat -> nat) (G : list pterm) : context := map (inst s) G.

Definition PWfCtx C G := forall s, csat s C -> [ |-[de] pctx s G ].
Definition PWfType C G A := forall s, csat s C -> [ pctx s G |-[de] inst s A ].
Definition PTyping C G t A := forall s, csat s C -> [ pctx s G |-[de] inst s t : inst s A ].
Definition PConvTerm C G t u A := forall s, csat s C -> [ pctx s G |-[de] inst s t ≅ inst s u : inst s A ].

(** ** Level substitution *)

Definition lentails (C' : list cstr) (th : nat -> lvl) (C : list cstr) : Prop :=
  forall s, csat s C' -> csat (lcomp s th) C.

Lemma pctx_plsub s th G : pctx s (map (plsub th) G) = pctx (lcomp s th) G.
Proof. unfold pctx; rewrite map_map; apply map_ext; intros; apply inst_plsub. Qed.

Theorem ptyping_lsub C C' th G t A : lentails C' th C -> PTyping C G t A ->
  PTyping C' (map (plsub th) G) (plsub th t) (plsub th A).
Proof. intros H D s Hs; rewrite pctx_plsub, !inst_plsub; exact (D _ (H _ Hs)). Qed.

(** ** Weakening and substitution, from D5's at each instance *)

Theorem ptyping_wk1 C G t A B : PWfCtx C G -> PWfType C G B -> PTyping C G t A ->
  PTyping C (cons B G) (pren S t) (pren S A).
Proof.
  intros HG W D s Hs; rewrite !inst_pren.
  assert (Hw : [pctx s G ,, inst s B |-[de] (inst s t)⟨@wk1 (pctx s G) (inst s B)⟩ : (inst s A)⟨@wk1 (pctx s G) (inst s B)⟩])
    by (apply typing_wk; [exact (D s Hs) | exact (concons (HG s Hs) (W s Hs))]).
  rewrite !wk1_ren_on in Hw; exact Hw.
Qed.

Theorem ptyping_subst1 C G A B t u : PTyping C (cons B G) t A -> PTyping C G u B ->
  PTyping C G (psubst1 u t) (psubst1 u A).
Proof.
  intros D Du s Hs; rewrite !inst_psubst1.
  exact (fst (snd (typing_subst1 _ _ _ (Du s Hs))) _ _ (D s Hs)).
Qed.

(** ** The rules of the fragment *)

Inductive pin_ctx : list pterm -> nat -> pterm -> Type :=
  | pin_here G d : pin_ctx (cons d G) 0 (pren S d)
  | pin_there G d d' n : pin_ctx G n d -> pin_ctx (cons d' G) (S n) (pren S d).

Lemma pin_ctx_inst s G n d : pin_ctx G n d -> in_ctx (pctx s G) n (inst s d).
Proof.
  induction 1; cbn; rewrite inst_pren; constructor; assumption.
Qed.

Lemma pwf_nil C : PWfCtx C nil.
Proof. intros s _; exact connil. Qed.

Lemma pwf_cons C G A : PWfCtx C G -> PWfType C G A -> PWfCtx C (cons A G).
Proof. intros HG HA s Hs; exact (concons (HG s Hs) (HA s Hs)). Qed.

Lemma pwf_sort C G e : PWfCtx C G -> PWfType C G (pSort e).
Proof. intros HG s Hs; exact (wfTypeU (HG s Hs)). Qed.

Lemma pwf_prod C G A B : PWfType C G A -> PWfType C (cons A G) B -> PWfType C G (pProd A B).
Proof. intros HA HB s Hs; exact (wfTypeProd (HA s Hs) (HB s Hs)). Qed.

Lemma pwf_el C G e a : PTyping C G a (pSort e) -> PWfType C G (pEl a).
Proof. intros D s Hs; exact (wfTypeEl (D s Hs)). Qed.

Lemma pty_var C G n d : PWfCtx C G -> pin_ctx G n d -> PTyping C G (pRel n) d.
Proof. intros HG Hn s Hs; exact (wfVar (HG s Hs) (pin_ctx_inst s _ _ _ Hn)). Qed.

Lemma pty_lam C G A B t : PWfType C G A -> PTyping C (cons A G) t B -> PTyping C G (pLambda A t) (pProd A B).
Proof. intros HA D s Hs; exact (wfTermLam (HA s Hs) (D s Hs)). Qed.

Lemma pty_app C G f a A B : PTyping C G f (pProd A B) -> PTyping C G a A -> PTyping C G (pApp f a) (psubst1 a B).
Proof. intros Df Da s Hs; rewrite inst_psubst1; exact (wfTermApp (Df s Hs) (Da s Hs)). Qed.

Lemma pty_cU C G e j : PWfCtx C G -> (forall s, csat s C -> leval s j < leval s e) ->
  PTyping C G (pcU e j) (pSort e).
Proof. intros HG H s Hs; exact (wfTermcU (HG s Hs) (H s Hs)). Qed.

Lemma pty_cNat C G e : PWfCtx C G -> PTyping C G (pcNat e) (pSort e).
Proof. intros HG s Hs; exact (wfTermcNat (HG s Hs)). Qed.

Lemma pty_cProd C G e a b : PTyping C G a (pSort e) -> PTyping C (cons (pEl a) G) b (pSort e) ->
  PTyping C G (pcProd a b) (pSort e).
Proof. intros Da Db s Hs; exact (wfTermcProd (Da s Hs) (Db s Hs)). Qed.

Lemma iter_lift_typed G a l k : [G |-[de] a : U l] -> [G |-[de] Nat.iter k cLift a : U (k + l)].
Proof.
  intros D; induction k as [|k IH]; [exact D |].
  rewrite Nat.iter_succ; exact (wfTermcLift IH).
Qed.

(** A lift across a gap, which the constraints keep open. *)
Lemma pty_lift C G e1 e2 a : (forall s, csat s C -> leval s e1 <= leval s e2) ->
  PTyping C G a (pSort e1) -> PTyping C G (pLift e1 e2 a) (pSort e2).
Proof.
  intros H D s Hs; cbn.
  pose proof (iter_lift_typed _ _ _ (leval s e2 - leval s e1) (D s Hs)) as D'.
  replace (leval s e2 - leval s e1 + leval s e1) with (leval s e2) in D' by (specialize (H s Hs); lia).
  exact D'.
Qed.

(** ** Conversions that hold by the levels' arithmetic *)

(** A lift across no gap is the code itself, at every instance. *)
Lemma pconv_lift_refl C G e a : PTyping C G a (pSort e) -> PConvTerm C G (pLift e e a) a (pSort e).
Proof. intros D s Hs; cbn; rewrite Nat.sub_diag; exact (TermRefl (D s Hs)). Qed.

(** Two lifts in a row are one lift across both gaps. *)
Lemma pconv_lift_lift C G e0 e1 e2 a :
  (forall s, csat s C -> leval s e0 <= leval s e1 /\ leval s e1 <= leval s e2) ->
  PTyping C G a (pSort e0) -> PConvTerm C G (pLift e1 e2 (pLift e0 e1 a)) (pLift e0 e2 a) (pSort e2).
Proof.
  intros H D s Hs; destruct (H s Hs) as (H01 & H12).
  assert (D2 : PTyping C G (pLift e0 e2 a) (pSort e2))
    by (apply pty_lift; [intros s' Hs'; destruct (H s' Hs'); lia | exact D]).
  cbn; rewrite <- Nat.iter_add.
  replace (leval s e2 - leval s e1 + (leval s e1 - leval s e0)) with (leval s e2 - leval s e0) by lia.
  exact (TermRefl (D2 s Hs)).
Qed.

(** ** Norm and Safe at each instance *)

Theorem ptm_norm C G t A : PTyping C G t A -> forall s, csat s C -> inhabited (normalising (inst s t)).
Proof. intros D s Hs; exact (tm_norm (D s Hs)). Qed.

Theorem pnat_canonicity C t : PTyping C nil t pNat -> forall s, csat s C ->
  exists n, inhabited (ConvTermDecl nil tNat (inst s t) (Nat.iter n tSucc tZero)).
Proof. intros D s Hs; exact (nat_canonicity (D s Hs)). Qed.

(** * Examples *)

(** Rocq's [up@{u v | u <= v} (A : Type@{u}) : Type@{v} := A]. *)
Definition up_body : pterm := pLambda (pSort (LVar 0)) (pLift (LVar 0) (LVar 1) (pRel 0)).
Definition up_type : pterm := pProd (pSort (LVar 0)) (pSort (LVar 1)).
Definition up_cstr : list cstr := cons (CLe (LVar 0) (LVar 1)) nil.

Example up_typed : PTyping up_cstr nil up_body up_type.
Proof.
  apply pty_lam; [apply pwf_sort, pwf_nil |].
  apply pty_lift.
  - intros s Hs; exact (Hs _ (or_introl eq_refl)).
  - apply (pty_var _ _ _ (pSort (LVar 0))); [apply pwf_cons; [apply pwf_nil | apply pwf_sort, pwf_nil] | exact (pin_here nil (pSort (LVar 0)))].
Qed.

(** Its instance at [a] and [max(a, b)], which Rocq's syntax refuses, under no
    constraint. *)
Definition up_at : nat -> lvl := fun n => match n with 0 => LVar 0 | _ => LMax (LVar 0) (LVar 1) end.

Example up_at_max : PTyping nil nil (plsub up_at up_body) (plsub up_at up_type).
Proof.
  refine (ptyping_lsub _ _ _ nil _ _ _ up_typed).
  intros s _ c [<- | []]; cbn; unfold lcomp; cbn; lia.
Qed.
```

`LevelSig.v`, batch 2, compiled the same way:

```coq
From Stdlib Require Import List Lia PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties.
From Loquat.MLTTTarget.Signature Require Import Judgments Properties Stability
  Reduction SubjectReduction Normalisation.
Import DeclarativeTypingData.

(** * Levels and constraints, as in batch 1 *)

Inductive lvl : Type :=
  | LVar (n : nat) | LNum (k : nat) | LSucc (e : lvl) | LMax (e1 e2 : lvl).

Fixpoint leval (s : nat -> nat) (e : lvl) : nat :=
  match e with
  | LVar n => s n
  | LNum k => k
  | LSucc e => S (leval s e)
  | LMax e1 e2 => Nat.max (leval s e1) (leval s e2)
  end.

Inductive cstr : Type := CLt (e1 e2 : lvl) | CLe (e1 e2 : lvl) | CEq (e1 e2 : lvl).

Definition csat1 (s : nat -> nat) (c : cstr) : Prop :=
  match c with
  | CLt e1 e2 => leval s e1 < leval s e2
  | CLe e1 e2 => leval s e1 <= leval s e2
  | CEq e1 e2 => leval s e1 = leval s e2
  end.

Definition csat (s : nat -> nat) (C : list cstr) : Prop := forall c, In c C -> csat1 s c.

Fixpoint lsub (th : nat -> lvl) (e : lvl) : lvl :=
  match e with
  | LVar n => th n
  | LNum k => LNum k
  | LSucc e => LSucc (lsub th e)
  | LMax e1 e2 => LMax (lsub th e1) (lsub th e2)
  end.

Definition lcomp (s : nat -> nat) (th : nat -> lvl) : nat -> nat := fun n => leval s (th n).

Arguments lcomp : simpl never.

Lemma leval_lsub s th e : leval s (lsub th e) = leval (lcomp s th) e.
Proof. induction e; cbn; try reflexivity; congruence. Qed.

Lemma leval_ext s s' e : (forall n, s n = s' n) -> leval s e = leval s' e.
Proof. intros H; induction e; cbn; auto. Qed.

Lemma csat_ext s s' C : (forall n, s n = s' n) -> csat s C -> csat s' C.
Proof.
  intros H HC c Hc; specialize (HC c Hc); destruct c; cbn in *; rewrite <- !(leval_ext s s');
    auto.
Qed.

Definition lentails (C' : list cstr) (th : nat -> lvl) (C : list cstr) : Prop :=
  forall s, csat s C' -> csat (lcomp s th) C.

(** * Terms with constants used at level expressions *)

(** A constant is named by its index into the signature, as in D5-Sig,
    but in a namespace of its own: binders do not shift it. A use names
    one level expression for each of the declaration's level
    variables. *)
Inductive sterm : Type :=
  | sRel (n : nat)
  | sConst (c : nat) (es : list lvl)
  | sSort (e : lvl)
  | sProd (A B : sterm)
  | sLambda (A t : sterm)
  | sApp (t u : sterm)
  | sNat | sZero | sSucc (t : sterm)
  | sEl (a : sterm)
  | scU (e j : lvl)
  | scNat (e : lvl)
  | scProd (a b : sterm)
  | sLift (e1 e2 : lvl) (a : sterm).

(** The level assignment that a use's levels give a declaration. *)
Definition tup (ls : list nat) : nat -> nat := fun n => nth n ls 0.

(** An instance: [κ c ls] is the term of D5 standing for the constant
    [c] at the levels [ls]; under a binder it is shifted. *)
Definition kup (κ : nat -> list nat -> term) : nat -> list nat -> term :=
  fun c ls => (κ c ls)⟨↑⟩.

Definition kren (ρ : nat -> nat) (κ : nat -> list nat -> term) : nat -> list nat -> term :=
  fun c ls => ren_term ρ (κ c ls).

Fixpoint inst (s : nat -> nat) (κ : nat -> list nat -> term) (t : sterm) : term :=
  match t with
  | sRel n => tRel n
  | sConst c es => κ c (map (leval s) es)
  | sSort e => tSort (leval s e)
  | sProd A B => tProd (inst s κ A) (inst s (kup κ) B)
  | sLambda A t => tLambda (inst s κ A) (inst s (kup κ) t)
  | sApp t u => tApp (inst s κ t) (inst s κ u)
  | sNat => tNat
  | sZero => tZero
  | sSucc t => tSucc (inst s κ t)
  | sEl a => tEl (inst s κ a)
  | scU e j => cU (leval s e) (leval s j)
  | scNat e => cNat (leval s e)
  | scProd a b => cProd (inst s κ a) (inst s (kup κ) b)
  | sLift e1 e2 a => Nat.iter (leval s e2 - leval s e1) cLift (inst s κ a)
  end.

Lemma inst_ext s s' κ κ' t : (forall n, s n = s' n) -> (forall c ls, κ c ls = κ' c ls) ->
  inst s κ t = inst s' κ' t.
Proof.
  intros Hs; induction t in κ, κ' |- *; intros Hk; cbn;
    rewrite ?(leval_ext s s'), ?(leval_ext s s' e1), ?(leval_ext s s' e2) by exact Hs;
    try (f_equal; auto; fail).
  all: try (rewrite Hk; f_equal; apply map_ext; intros; apply leval_ext, Hs).
  all: f_equal; auto; apply IHt2; intros; unfold kup; rewrite Hk; reflexivity.
Qed.

(** ** Level substitution *)

Fixpoint plsub (th : nat -> lvl) (t : sterm) : sterm :=
  match t with
  | sRel n => sRel n
  | sConst c es => sConst c (map (lsub th) es)
  | sSort e => sSort (lsub th e)
  | sProd A B => sProd (plsub th A) (plsub th B)
  | sLambda A t => sLambda (plsub th A) (plsub th t)
  | sApp t u => sApp (plsub th t) (plsub th u)
  | sNat => sNat
  | sZero => sZero
  | sSucc t => sSucc (plsub th t)
  | sEl a => sEl (plsub th a)
  | scU e j => scU (lsub th e) (lsub th j)
  | scNat e => scNat (lsub th e)
  | scProd a b => scProd (plsub th a) (plsub th b)
  | sLift e1 e2 a => sLift (lsub th e1) (lsub th e2) (plsub th a)
  end.

Lemma inst_plsub s κ th t : inst s κ (plsub th t) = inst (lcomp s th) κ t.
Proof.
  induction t in κ |- *; cbn; rewrite ?leval_lsub; try congruence.
  rewrite map_map; f_equal; apply map_ext; intros; apply leval_lsub.
Qed.

(** ** Renaming the constants *)

Fixpoint pcren (f : nat -> nat) (t : sterm) : sterm :=
  match t with
  | sRel n => sRel n
  | sConst c es => sConst (f c) es
  | sSort e => sSort e
  | sProd A B => sProd (pcren f A) (pcren f B)
  | sLambda A t => sLambda (pcren f A) (pcren f t)
  | sApp t u => sApp (pcren f t) (pcren f u)
  | sNat => sNat
  | sZero => sZero
  | sSucc t => sSucc (pcren f t)
  | sEl a => sEl (pcren f a)
  | scU e j => scU e j
  | scNat e => scNat e
  | scProd a b => scProd (pcren f a) (pcren f b)
  | sLift e1 e2 a => sLift e1 e2 (pcren f a)
  end.

Lemma inst_pcren s κ f t : inst s κ (pcren f t) = inst s (fun c => κ (f c)) t.
Proof. induction t in κ |- *; cbn; rewrite ?IHt, ?IHt1, ?IHt2; reflexivity. Qed.

(** ** Closed terms *)

Fixpoint sclosed (d : nat) (t : sterm) : Prop :=
  match t with
  | sRel n => n < d
  | sConst _ _ | sSort _ | sNat | sZero | scU _ _ | scNat _ => True
  | sProd A B | sLambda A B | scProd A B => sclosed d A /\ sclosed (S d) B
  | sApp t u => sclosed d t /\ sclosed d u
  | sSucc t | sEl t | sLift _ _ t => sclosed d t
  end.

Lemma iter_cLift_ren k xi a : ren_term xi (Nat.iter k cLift a) = Nat.iter k cLift (ren_term xi a).
Proof. induction k as [|k IH]; [reflexivity|]; rewrite !Nat.iter_succ; cbn [ren_term]; rewrite IH; reflexivity. Qed.

(** A renaming that fixes the bound variables moves only the constants. *)
Lemma inst_kren s κ ρ d t : sclosed d t -> (forall n, n < d -> ρ n = n) ->
  ren_term ρ (inst s κ t) = inst s (kren ρ κ) t.
Proof.
  induction t in κ, ρ, d |- *; cbn; intros Hc Hr; rewrite ?iter_cLift_ren;
    try reflexivity.
  1: now rewrite Hr.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: f_equal; eauto.
  all: erewrite IHt2; [| eassumption | intros [|n] Hn; [reflexivity | cbn; unfold funcomp; rewrite Hr by lia; reflexivity]].
  all: apply inst_ext; [reflexivity | intros; unfold kup, kren; now asimpl].
Qed.

(** * Signatures whose declarations bind level variables *)

(** A declaration binds the level variables of its type and body, under
    constraints between them. *)
Inductive pentry : Type :=
  | PAx (C : list cstr) (A : sterm)
  | PDef (C : list cstr) (A t : sterm).

Definition psig := list pentry.

Definition ecstr (e : pentry) : list cstr := match e with PAx C _ | PDef C _ _ => C end.
Definition etype (e : pentry) : sterm := match e with PAx _ A | PDef _ A _ => A end.

(** ** Uses *)

(** The uses a term makes of constants, at an assignment: a constant and
    its levels. *)
Fixpoint uses (s : nat -> nat) (t : sterm) : list (nat × list nat) :=
  match t with
  | sConst c es => cons (c, map (leval s) es) nil
  | sRel _ | sSort _ | sNat | sZero | scU _ _ | scNat _ => nil
  | sProd A B | sLambda A B | scProd A B | sApp A B => uses s A ++ uses s B
  | sSucc t | sEl t | sLift _ _ t => uses s t
  end.

Definition euses (s : nat -> nat) (e : pentry) : list (nat × list nat) :=
  match e with PAx _ A => uses s A | PDef _ A t => uses s A ++ uses s t end.

(** A list of uses of a signature: for each declaration, the levels it
    is used at. *)
Definition puses := list (list (list nat)).

Definition covers (s : nat -> nat) (V : puses) (t : sterm) : Prop :=
  forall c ls, In (c, ls) (uses s t) -> In ls (nth c V nil).

(** Each use names a declaration, at levels meeting its constraints. *)
Definition uses_ok (Σ : psig) (s : nat -> nat) (t : sterm) : Prop :=
  forall c ls, In (c, ls) (uses s t) ->
    exists e, nth_error Σ c = Some e /\ csat (tup ls) (ecstr e).

(** [V] fits [Σ]: its uses of a declaration meet the declaration's
    constraints, and the uses that the declaration makes at those levels
    are in [V]. *)
Fixpoint uok (Σ : psig) (V : puses) : Prop :=
  match Σ, V with
  | nil, nil => True
  | cons e Σ', cons us V' => uok Σ' V' /\
      forall ls, In ls us -> csat (tup ls) (ecstr e) /\
        forall c ls', In (c, ls') (euses (tup ls) e) -> In ls' (nth c V' nil)
  | _, _ => False
  end.

(** ** The instance of a signature at a list of uses *)

(** Each use of a declaration is a declaration of D5-Sig: one axiom
    used at several levels is several axioms. A constant at levels
    [ls] is the position of the first [ls] among its uses. *)
Fixpoint index (ls : list nat) (us : list (list nat)) : nat :=
  match us with
  | nil => 0
  | cons ls' us' => if list_eq_dec Nat.eq_dec ls ls' then 0 else S (index ls us')
  end.

Fixpoint upos (V : puses) (c : nat) (ls : list nat) : nat :=
  match V, c with
  | nil, _ => 0
  | cons us _, 0 => index ls us
  | cons us V', S c' => length us + upos V' c' ls
  end.

Definition kappa (V : puses) : nat -> list nat -> term := fun c ls => tRel (upos V c ls).

Definition ientry (e : pentry) (κ : nat -> list nat -> term) (ls : list nat) : sig_entry :=
  match e with
  | PAx _ A => SigAxiom (inst (tup ls) κ A)
  | PDef _ A t => SigDef (inst (tup ls) κ A) (inst (tup ls) κ t)
  end.

(** The uses of one declaration, the first last, each past those after it. *)
Fixpoint ientries (e : pentry) (κ : nat -> list nat -> term) (us : list (list nat)) : signature :=
  match us with
  | nil => nil
  | cons ls us' => cons (ientry e (kren (Nat.add (length us')) κ) ls) (ientries e κ us')
  end.

Fixpoint isig (Σ : psig) (V : puses) : signature :=
  match Σ, V with
  | cons e Σ', cons us V' => ientries e (kappa V') us ++ isig Σ' V'
  | _, _ => nil
  end.

Lemma ientries_length e κ us : length (ientries e κ us) = length us.
Proof. induction us; cbn; congruence. Qed.

(** An axiom used at two levels is two axioms. *)
Example isig_two_levels :
  isig (cons (PAx nil (sSort (LVar 0))) nil) (cons (cons (cons 1 nil) (cons (cons 0 nil) nil)) nil)
  = cons (SigAxiom (tSort 1)) (cons (SigAxiom (tSort 0)) nil).
Proof. reflexivity. Qed.

(** ** Judgments over a signature, by instantiation *)

(** A judgment holds at every assignment meeting the constraints, its
    uses meeting their declarations' constraints, and at every list of
    uses that fits the signature and covers them, in D5-Sig. *)
Definition PSigWfType (Σ : psig) (C : list cstr) (A : sterm) : Type :=
  forall s, csat s C -> uses_ok Σ s A /\
    forall V, uok Σ V -> covers s V A -> inhabited (SigWfType (isig Σ V) (inst s (kappa V) A)).

Definition PSigTyping (Σ : psig) (C : list cstr) (t A : sterm) : Type :=
  forall s, csat s C -> uses_ok Σ s t /\ uses_ok Σ s A /\
    forall V, uok Σ V -> covers s V t -> covers s V A ->
      inhabited (SigTyping (isig Σ V) (inst s (kappa V) t) (inst s (kappa V) A)).

Definition PSigConvTerm (Σ : psig) (C : list cstr) (t u A : sterm) : Type :=
  forall s, csat s C -> uses_ok Σ s t /\ uses_ok Σ s u /\ uses_ok Σ s A /\
    forall V, uok Σ V -> covers s V t -> covers s V u -> covers s V A ->
      inhabited (SigConvTerm (isig Σ V) (inst s (kappa V) t) (inst s (kappa V) u) (inst s (kappa V) A)).

Inductive PWfSig : psig -> Type :=
  | pwfNil : PWfSig nil
  | pwfAx {Σ C A} : PWfSig Σ -> sclosed 0 A -> PSigWfType Σ C A -> PWfSig (cons (PAx C A) Σ)
  | pwfDef {Σ C A t} : PWfSig Σ -> sclosed 0 A -> sclosed 0 t -> PSigWfType Σ C A ->
      PSigTyping Σ C t A ->
      PWfSig (cons (PDef C A t) Σ).

(** ** Weakening of D5-Sig past several declarations *)

Lemma sig_wk_app P T : WfSig (P ++ T) ->
  (forall A, SigWfType T A -> SigWfType (P ++ T) (ren_term (Nat.add (length P)) A)) ×
  (forall t A, SigTyping T t A ->
    SigTyping (P ++ T) (ren_term (Nat.add (length P)) t) (ren_term (Nat.add (length P)) A)).
Proof.
  induction P as [|e P IH]; cbn; intros H.
  - split; intros; asimpl; assumption.
  - destruct (IH (WfSig_tail H)) as (IH1 & IH2).
    destruct (sig_wk H) as (W1 & W2 & _).
    split; intros.
    + pose proof (W1 _ (IH1 _ X)) as K; asimpl in K; asimpl; exact K.
    + pose proof (W2 _ _ (IH2 _ _ X)) as K; asimpl in K; asimpl; exact K.
Qed.

(** ** The instance is a well-formed signature of D5-Sig *)

Lemma kren_add_S n κ c ls : ren_term ↑ (kren (Nat.add n) κ c ls) = kren (Nat.add (S n)) κ c ls.
Proof. unfold kren; now asimpl. Qed.

Lemma entry_type_ientry e κ ls : entry_type (ientry e κ ls) = inst (tup ls) κ (etype e).
Proof. now destruct e. Qed.

Definition eclosed (e : pentry) : Prop :=
  match e with PAx _ A => sclosed 0 A | PDef _ A t => sclosed 0 A /\ sclosed 0 t end.

Definition echeck (T : signature) (κ : nat -> list nat -> term) (e : pentry) (ls : list nat) : Prop :=
  match e with
  | PAx _ A => inhabited (SigWfType T (inst (tup ls) κ A))
  | PDef _ A t => inhabited (SigWfType T (inst (tup ls) κ A)) /\
      inhabited (SigTyping T (inst (tup ls) κ t) (inst (tup ls) κ A))
  end.

Lemma ientries_wf e κ us T : eclosed e -> WfSig T -> (forall ls, In ls us -> echeck T κ e ls) ->
  inhabited (WfSig (ientries e κ us ++ T)).
Proof.
  intros Hc HT; induction us as [|ls us IH]; intros Hus; [now constructor |].
  destruct IH as [H]; [intros; apply Hus; now right |].
  destruct (sig_wk_app _ _ H) as (W1 & W2); rewrite ientries_length in W1, W2.
  specialize (Hus ls (or_introl eq_refl)).
  destruct e as [C A|C A t]; cbn in Hc, Hus |- *.
  - destruct Hus as [HA]; constructor; apply wfSigAxiom; [exact H |].
    rewrite <- inst_kren with (d := 0) by (auto || lia); exact (W1 _ HA).
  - destruct Hc as (HcA & Hct); destruct Hus as ([HA] & [Ht]); constructor;
      apply wfSigDef; [exact H | |].
    + rewrite <- inst_kren with (d := 0) by (auto || lia); exact (W1 _ HA).
    + rewrite <- !inst_kren with (d := 0) by (auto || lia); exact (W2 _ _ Ht).
Qed.

Lemma covers_app s V A t : (forall c ls, In (c, ls) (uses s A ++ uses s t) -> In ls (nth c V nil)) ->
  covers s V A /\ covers s V t.
Proof. intros H; split; intros c ls Hin; apply H, in_or_app; auto. Qed.

Theorem isig_wf Σ V : PWfSig Σ -> uok Σ V -> inhabited (WfSig (isig Σ V)).
Proof.
  intros HΣ; induction HΣ as [|Σ C A HΣ IH Hc HA|Σ C A t HΣ IH HcA Hct HA Ht] in V |- *.
  1: destruct V; cbn; [constructor; constructor | easy].
  all: destruct V as [|us V]; cbn; [easy |]; intros (HU & Hus).
  all: destruct (IH V HU) as [H]; apply ientries_wf; cbn; auto.
  - intros ls Hls; destruct (Hus ls Hls) as (Hs & Hcov).
    exact (proj2 (HA _ Hs) V HU Hcov).
  - intros ls Hls; destruct (Hus ls Hls) as (Hs & Hcov).
    destruct (covers_app _ _ _ _ Hcov) as (HcovA & Hcovt); split.
    + exact (proj2 (HA _ Hs) V HU HcovA).
    + exact (proj2 (proj2 (Ht _ Hs)) V HU Hcovt HcovA).
Qed.

(** ** A constant used at levels has its declared type at them *)

Lemma pwf_tail e Σ : PWfSig (cons e Σ) -> PWfSig Σ.
Proof. now inversion 1. Qed.

Lemma WfSig_app_r P T : WfSig (P ++ T) -> WfSig T.
Proof. induction P; cbn; auto; intros H; exact (IHP (WfSig_tail H)). Qed.

Lemma pwf_nth Σ c e : PWfSig Σ -> nth_error Σ c = Some e -> eclosed e /\
  forall s, csat s (ecstr e) -> forall c' ls, In (c', ls) (uses s (etype e)) ->
    exists e', nth_error Σ (S c + c') = Some e' /\ csat (tup ls) (ecstr e').
Proof.
  intros HΣ; induction HΣ as [|Σ C A HΣ IH Hc HA|Σ C A t HΣ IH HcA Hct HA Ht] in c |- *;
    destruct c; cbn; intros Hn; try discriminate; try (exact (IH _ Hn)).
  all: injection Hn as <-; split; cbn; auto.
  all: intros s Hs; exact (proj1 (HA s Hs)).
Qed.

Lemma ientries_const e κ us T ls : sclosed 0 (etype e) -> WfSig (ientries e κ us ++ T) -> In ls us ->
  inhabited (SigTyping (ientries e κ us ++ T) (tRel (index ls us))
    (inst (tup ls) (kren (Nat.add (length us)) κ) (etype e))).
Proof.
  intros Hc; induction us as [|ls0 us IH]; cbn; intros H Hin; [easy |].
  rewrite (inst_ext (tup ls) (tup ls) (kren (Nat.add (S (length us))) κ)
    (kren ↑ (kren (Nat.add (length us)) κ))) by (reflexivity || (intros; symmetry; apply kren_add_S)).
  rewrite <- inst_kren with (d := 0) by (auto || lia).
  destruct (list_eq_dec Nat.eq_dec ls ls0) as [<-|Hne].
  - constructor; pose proof (sig_const_typed H (in_sig_here _ _)) as K.
    rewrite entry_type_ientry, inst_kren with (d := 0) in K by (auto || lia).
    rewrite <- inst_kren with (d := 0) in K by (auto || lia); exact K.
  - destruct Hin as [->|Hin]; [contradiction |].
    destruct (IH (WfSig_tail H) Hin) as [K]; constructor.
    exact (fst (snd (sig_wk H)) _ _ K).
Qed.

Lemma iconst Σ V c e ls : PWfSig Σ -> uok Σ V -> WfSig (isig Σ V) -> nth_error Σ c = Some e ->
  In ls (nth c V nil) ->
  inhabited (SigTyping (isig Σ V) (tRel (upos V c ls))
    (inst (tup ls) (fun c' => kappa V (S c + c')) (etype e))).
Proof.
  induction Σ as [|e0 Σ IH] in V, c |- *; intros HΣ HV HW Hn Hin; [destruct c; discriminate |].
  destruct V as [|us V]; [cbn in HV; contradiction |]; destruct HV as (HV & _); cbn in HW.
  destruct c as [|c]; cbn in Hn, Hin |- *.
  - injection Hn as <-.
    assert (Hc : sclosed 0 (etype e0))
      by (destruct (pwf_nth _ 0 _ HΣ eq_refl) as (Hc & _); destruct e0; cbn in *; tauto).
    exact (ientries_const _ _ _ _ _ Hc HW Hin).
  - assert (Hc : sclosed 0 (etype e))
      by (destruct (pwf_nth _ (S c) _ HΣ Hn) as (Hc & _); destruct e; cbn in *; tauto).
    destruct (IH V c (pwf_tail _ _ HΣ) HV (WfSig_app_r _ _ HW) Hn Hin) as [K].
    pose proof (snd (sig_wk_app _ _ HW) _ _ K) as K'.
    rewrite inst_kren with (d := 0), ientries_length in K' by (auto || lia).
    constructor; exact K'.
Qed.

Lemma uses_plsub s th t : uses s (plsub th t) = uses (lcomp s th) t.
Proof.
  induction t; cbn; try congruence.
  rewrite map_map; erewrite map_ext; [reflexivity | intros; apply leval_lsub].
Qed.

Lemma uses_pcren s f t : uses s (pcren f t) = map (fun p => (f (fst p), snd p)) (uses s t).
Proof. induction t; cbn; rewrite ?map_app; congruence. Qed.

(** The levels of a use, as a level substitution. *)
Definition tupl (es : list lvl) : nat -> lvl := fun n => nth n es (LNum 0).

Lemma lcomp_tupl s es n : lcomp s (tupl es) n = tup (map (leval s) es) n.
Proof.
  unfold lcomp, tupl, tup; change 0 with (leval s (LNum 0)) at 2; now rewrite map_nth.
Qed.

(** The rule of a constant: used at levels meeting its constraints, it
    has its declared type at them, its constants past it. *)
Theorem psig_const Σ C c e es : PWfSig Σ -> nth_error Σ c = Some e ->
  (forall s, csat s C -> csat (lcomp s (tupl es)) (ecstr e)) ->
  PSigTyping Σ C (sConst c es) (pcren (Nat.add (S c)) (plsub (tupl es) (etype e))).
Proof.
  intros HΣ Hn Hes s Hs.
  pose proof (csat_ext _ _ _ (lcomp_tupl s es) (Hes s Hs)) as Hes'.
  destruct (pwf_nth _ _ _ HΣ Hn) as (_ & Hty).
  split; [| split].
  - intros c' ls [[= <- <-] | []]; eauto.
  - intros c' ls Hin; rewrite uses_pcren, uses_plsub, in_map_iff in Hin.
    destruct Hin as ([c'' ls'] & [= <- <-] & Hin); cbn.
    exact (Hty _ (Hes s Hs) _ _ Hin).
  - intros V HV Hct _; destruct (isig_wf _ _ HΣ HV) as [HW].
    destruct (iconst _ _ _ _ (map (leval s) es) HΣ HV HW Hn (Hct _ _ (or_introl eq_refl))) as [K].
    constructor; cbn; rewrite inst_pcren, inst_plsub.
    erewrite inst_ext; [exact K | apply lcomp_tupl | reflexivity].
Qed.

(** ** Stab: level substitution and weakening of the signature *)

Theorem psig_lsub Σ C C' th t A : lentails C' th C -> PSigTyping Σ C t A ->
  PSigTyping Σ C' (plsub th t) (plsub th A).
Proof.
  intros H D s Hs; destruct (D _ (H _ Hs)) as (H1 & H2 & H3).
  unfold uses_ok, covers in *; rewrite !uses_plsub; split; [| split]; auto.
  intros V HV Ht HA; rewrite !inst_plsub; apply H3; auto.
Qed.

Theorem psig_wk Σ e C t A : PWfSig (cons e Σ) -> sclosed 0 t -> sclosed 0 A ->
  PSigTyping Σ C t A -> PSigTyping (cons e Σ) C (pcren S t) (pcren S A).
Proof.
  intros HΣ Hct HcA D s Hs; destruct (D s Hs) as (H1 & H2 & H3).
  assert (Hok : forall u, uses_ok Σ s u -> uses_ok (cons e Σ) s (pcren S u)).
  { intros u Hu c ls Hin; rewrite uses_pcren, in_map_iff in Hin.
    destruct Hin as ([c' ls'] & [= <- <-] & Hin); exact (Hu _ _ Hin). }
  assert (Hcov : forall us V u, covers s (cons us V) (pcren S u) -> covers s V u).
  { intros us V u H c ls Hin; apply (H (S c)); rewrite uses_pcren, in_map_iff.
    exists (c, ls); auto. }
  split; [| split]; auto.
  intros [|us V] HV Ht HA; [cbn in HV; contradiction |].
  destruct (isig_wf _ _ HΣ HV) as [HW]; cbn in HW; destruct HV as (HV & _).
  destruct (H3 V HV (Hcov _ _ _ Ht) (Hcov _ _ _ HA)) as [K].
  pose proof (snd (sig_wk_app _ _ HW) _ _ K) as K'.
  rewrite !inst_kren with (d := 0), ientries_length in K' by (auto || lia).
  constructor; cbn; rewrite !inst_pcren; exact K'.
Qed.

(** ** Norm and Safe, from D5-Sig's at an instance *)

Theorem psig_tm_norm Σ C t A s V : PSigTyping Σ C t A -> csat s C -> uok Σ V ->
  covers s V t -> covers s V A ->
  inhabited {u : term & SigRedStar (isig Σ V) (inst s (kappa V) t) u × sig_whnf (isig Σ V) u}.
Proof.
  intros D Hs HV Ht HA; destruct (proj2 (proj2 (D s Hs)) V HV Ht HA) as [K].
  exact (sig_tm_norm K).
Qed.

Theorem psig_subject_reduction Σ C t A s V u : PSigTyping Σ C t A -> csat s C -> uok Σ V ->
  covers s V t -> covers s V A -> SigRedStar (isig Σ V) (inst s (kappa V) t) u ->
  inhabited (SigConvTerm (isig Σ V) (inst s (kappa V) t) u (inst s (kappa V) A)).
Proof.
  intros D Hs HV Ht HA Hr; destruct (proj2 (proj2 (D s Hs)) V HV Ht HA) as [K].
  exact (sig_subject_reduction K Hr).
Qed.

(** ** A list of uses that fits exists *)

(** The uses of a signature that a list of uses needs: the uses of the
    last declaration are those of the list, and the declarations before
    it are used by the list and by the last declaration at its uses. So
    the judgments above are not vacuous. *)
Definition pick0 (p : nat × list nat) : list (list nat) :=
  let '(c, ls) := p in match c with 0 => cons ls nil | S _ => nil end.

Definition pickS (p : nat × list nat) : list (nat × list nat) :=
  let '(c, ls) := p in match c with 0 => nil | S c => cons (c, ls) nil end.

Fixpoint ufrom (Σ : psig) (L : list (nat × list nat)) : puses :=
  match Σ with
  | nil => nil
  | cons e Σ' => let us := flat_map pick0 L in
      cons us (ufrom Σ' (flat_map pickS L ++ flat_map (fun ls => euses (tup ls) e) us))
  end.

Lemma in_pick0 L ls : In ls (flat_map pick0 L) <-> In (0, ls) L.
Proof.
  rewrite in_flat_map; split.
  - intros ([[|c] ls'] & Hin & H); cbn in H; [destruct H as [<- | []]; exact Hin | easy].
  - intros Hin; exists (0, ls); split; [exact Hin | now left].
Qed.

Lemma in_pickS L c ls : In (c, ls) (flat_map pickS L) <-> In (S c, ls) L.
Proof.
  rewrite in_flat_map; split.
  - intros ([[|c'] ls'] & Hin & H); cbn in H; [easy | destruct H as [[= <- <-] | []]; exact Hin].
  - intros Hin; exists (S c, ls); split; [exact Hin | now left].
Qed.

Lemma ufrom_fits Σ L : PWfSig Σ ->
  (forall c ls, In (c, ls) L -> exists e, nth_error Σ c = Some e /\ csat (tup ls) (ecstr e)) ->
  uok Σ (ufrom Σ L) /\ forall c ls, In (c, ls) L -> In ls (nth c (ufrom Σ L) nil).
Proof.
  intros HΣ; induction HΣ as [|Σ C A HΣ IH Hc HA|Σ C A t HΣ IH HcA Hct HA Ht] in L |- *; intros HL.
  1: split; [exact I |]; intros c ls Hin; destruct (HL c ls Hin) as (e & He & _);
       destruct c; discriminate.
  all: cbn [ufrom]; match goal with |- context [ufrom ?S ?L2] => set (Σ' := S) in *; set (L' := L2) end.
  all: assert (HL' : forall c ls, In (c, ls) L' -> exists e, nth_error Σ' c = Some e /\ csat (tup ls) (ecstr e)).
  all: try (intros c ls Hin; apply in_app_or in Hin; destruct Hin as [Hin | Hin];
    [apply in_pickS in Hin; exact (HL _ _ Hin) |];
    apply in_flat_map in Hin as (ls0 & Hls0 & Hin); apply in_pick0 in Hls0;
    destruct (HL _ _ Hls0) as (e & He & Hs); cbn in He; injection He as <-; cbn in Hs, Hin).
  1: exact (proj1 (HA _ Hs) _ _ Hin).
  2: apply in_app_or in Hin as [Hin | Hin];
       [exact (proj1 (HA _ Hs) _ _ Hin) | exact (proj1 (Ht _ Hs) _ _ Hin)].
  all: destruct (IH L' HL') as (IH1 & IH2); split; [split; [exact IH1 |] |].
  all: try (intros ls Hls; pose proof Hls as Hls'; apply in_pick0 in Hls;
    destruct (HL _ _ Hls) as (e & He & Hs); cbn in He; injection He as <-; split; [exact Hs |];
    intros c ls' Hin; apply IH2, in_or_app; right; apply in_flat_map; exists ls; split; assumption).
  all: intros [|c] ls Hin; cbn; [apply in_pick0; exact Hin | apply IH2, in_or_app; left; apply in_pickS; exact Hin].
Qed.

(** Every term whose uses meet their declarations' constraints has a
    list of uses that fits the signature and covers it. *)
Corollary fits_exist Σ s t A : PWfSig Σ -> uses_ok Σ s t -> uses_ok Σ s A ->
  exists V, uok Σ V /\ covers s V t /\ covers s V A.
Proof.
  intros HΣ Ht HA; destruct (ufrom_fits Σ (uses s t ++ uses s A) HΣ) as (H1 & H2).
  - intros c ls Hin; apply in_app_or in Hin as [Hin | Hin]; auto.
  - exists (ufrom Σ (uses s t ++ uses s A)); split; [exact H1 | split];
      intros c ls Hin; apply H2, in_or_app; auto.
Qed.

(** * Example: an axiom used at two levels *)

(** [T@{u} : U u]. *)
Definition sigT : psig := cons (PAx nil (sSort (LVar 0))) nil.

Lemma sigT_wf : PWfSig sigT.
Proof.
  constructor; [constructor | exact I |].
  intros s _; split; [intros c ls [] |].
  intros V _ _; constructor; unfold SigWfType; cbn; apply wfTypeU, connil.
Qed.

Lemma T_at k : PSigTyping sigT nil (sConst 0 (cons (LNum k) nil))
  (pcren (Nat.add 1) (plsub (tupl (cons (LNum k) nil)) (sSort (LVar 0)))).
Proof.
  exact (psig_const sigT nil 0 (PAx nil (sSort (LVar 0))) _ sigT_wf eq_refl
    (fun s _ c H => match H with end)).
Qed.

(** [T@{0} -> T@{1}], whose instance holds two axioms. *)
Example T_two_levels : PSigWfType sigT nil
  (sProd (sEl (sConst 0 (cons (LNum 0) nil))) (sEl (sConst 0 (cons (LNum 1) nil)))).
Proof.
  intros s _; split.
  - intros c ls Hin; cbn in Hin.
    destruct Hin as [[= <- <-] | [[= <- <-] | []]]; eexists; split; [reflexivity | intros ? [] | reflexivity | intros ? []].
  - intros V HV Hcov.
    assert (Hc0 : covers s V (sConst 0 (cons (LNum 0) nil)))
      by (intros c ls [[= <- <-] | []]; apply Hcov; cbn; auto).
    assert (Hc1 : covers s V (sConst 0 (cons (LNum 1) nil)))
      by (intros c ls [[= <- <-] | []]; apply Hcov; cbn; auto).
    assert (Hn : forall k, covers s V (pcren (Nat.add 1) (plsub (tupl (cons (LNum k) nil)) (sSort (LVar 0)))))
      by (intros k c ls []).
    destruct (proj2 (proj2 (T_at 0 s ltac:(intros ? []))) V HV Hc0 (Hn 0)) as [K0].
    destruct (proj2 (proj2 (T_at 1 s ltac:(intros ? []))) V HV Hc1 (Hn 1)) as [K1].
    destruct (isig_wf _ _ sigT_wf HV) as [HW]; pose proof (wf_sig_ctx HW) as HΓ.
    unfold SigWfType, SigTyping in *.
    set (σ := sig_subst (isig sigT V)) in *; set (Γ := sig_ctx (isig sigT V)) in *.
    set (p0 := upos V 0 (cons 0 nil)) in *; set (p1 := upos V 0 (cons 1 nil)) in *.
    change [Γ |-[de] σ p0 : U 0] in K0; change [Γ |-[de] σ p1 : U 1] in K1.
    assert (E : (inst s (kappa V) (sProd (sEl (sConst 0 (cons (LNum 0) nil)))
      (sEl (sConst 0 (cons (LNum 1) nil)))))[σ] = tProd (tEl (σ p0)) (tEl (σ p1)⟨↑⟩))
      by (cbn; unfold kup, kappa; now asimpl).
    rewrite E; constructor; apply wfTypeProd; [exact (wfTypeEl K0) |].
    assert (Hw : [Γ ,, tEl (σ p0) |-[de] (σ p1)⟨@wk1 Γ (tEl (σ p0))⟩ : (U 1)⟨@wk1 Γ (tEl (σ p0))⟩])
      by (apply typing_wk; [exact K1 | exact (concons HΓ (wfTypeEl K0))]).
    rewrite !wk1_ren_on in Hw; exact (wfTypeEl Hw).
Qed.

(** * Conversion of uses at levels that agree *)

(** Two uses of a constant whose levels agree at every assignment meeting
    the constraints are one constant at each instance: convertible by
    the levels' arithmetic, as lifts are in batch 1. *)
Theorem psig_const_conv Σ C c es es' A : PSigTyping Σ C (sConst c es) A ->
  (forall s, csat s C -> map (leval s) es = map (leval s) es') ->
  PSigConvTerm Σ C (sConst c es) (sConst c es') A.
Proof.
  intros D Hes s Hs; destruct (D s Hs) as (H1 & H2 & H3).
  assert (Hu : uses s (sConst c es') = uses s (sConst c es)) by (cbn; now rewrite (Hes s Hs)).
  unfold uses_ok, covers in *; rewrite Hu; split; [| split; [| split]]; auto.
  intros V HV Ht _ HA; destruct (H3 V HV Ht HA) as [K]; constructor.
  unfold SigConvTerm, SigTyping in *; cbn in *; rewrite <- (Hes s Hs); exact (TermRefl K).
Qed.

(** [T@{max(u, v)}] is [T@{v}] when [u <= v]. *)
Example T_max : PSigConvTerm sigT (cons (CLe (LVar 0) (LVar 1)) nil)
  (sConst 0 (cons (LMax (LVar 0) (LVar 1)) nil)) (sConst 0 (cons (LVar 1) nil))
  (pcren (Nat.add 1) (plsub (tupl (cons (LMax (LVar 0) (LVar 1)) nil)) (sSort (LVar 0)))).
Proof.
  apply psig_const_conv.
  - exact (psig_const sigT _ 0 (PAx nil (sSort (LVar 0))) _ sigT_wf eq_refl
      (fun s _ c H => match H with end)).
  - intros s Hs; specialize (Hs _ (or_introl eq_refl)); cbn in *; f_equal; lia.
Qed.
```

`LevelEntail.v`, batch 3, compiled the same way with `-R <its directory> LV`
beside `LevelVars.v`:

```coq
From Stdlib Require Import List Lia PeanoNat ZArith Bool.
From LV Require Import LevelVars.

(** * Level expressions as maxima of atoms *)

(** A node is a level variable or the constant zero; an atom is a node
    plus an offset, and a level expression is the maximum of its atoms. *)
Definition node : Type := option nat.
Definition atom : Type := (node * nat)%type.

Definition nval (s : nat -> nat) (u : node) : nat := match u with None => 0 | Some x => s x end.
Definition aval (s : nat -> nat) (a : atom) : nat := nval s (fst a) + snd a.

Fixpoint lnf (e : lvl) : list atom :=
  match e with
  | LVar n => cons (Some n, 0) nil
  | LNum k => cons (None, k) nil
  | LSucc e => map (fun a => (fst a, S (snd a))) (lnf e)
  | LMax e1 e2 => lnf e1 ++ lnf e2
  end.

Lemma lnf_le s e a : In a (lnf e) -> aval s a <= leval s e.
Proof.
  revert a; induction e as [n | k | e IH | e1 IH1 e2 IH2]; cbn; intros a Ha.
  - destruct Ha as [<- | []]; unfold aval; cbn; lia.
  - destruct Ha as [<- | []]; unfold aval; cbn; lia.
  - apply in_map_iff in Ha as (b & <- & Hb); specialize (IH _ Hb); unfold aval in *; cbn; lia.
  - apply in_app_or in Ha as [Ha | Ha]; [specialize (IH1 _ Ha) | specialize (IH2 _ Ha)]; lia.
Qed.

Lemma lnf_attained s e : exists a, In a (lnf e) /\ aval s a = leval s e.
Proof.
  induction e as [n | k | e IH | e1 IH1 e2 IH2]; cbn.
  - exists (Some n, 0); split; [left; reflexivity | unfold aval; cbn; lia].
  - exists (None, k); split; [left; reflexivity | reflexivity].
  - destruct IH as (a & Ha & E); exists (fst a, S (snd a)); split; [apply (in_map (fun a => (fst a, S (snd a))) _ _ Ha) |].
    unfold aval in *; cbn; lia.
  - destruct IH1 as (a1 & H1 & E1), IH2 as (a2 & H2 & E2).
    destruct (Nat.le_ge_cases (leval s e1) (leval s e2)).
    + exists a2; split; [apply in_or_app; right; exact H2 | lia].
    + exists a1; split; [apply in_or_app; left; exact H1 | lia].
Qed.

(** * Constraints as weighted edges *)

(** An edge [(u, v, w)] says [u ≤ v + w], with [w] an integer. *)
Definition edge : Type := (node * node * Z)%type.

Definition evalid (s : nat -> nat) (ed : edge) : Prop :=
  let '(u, v, w) := ed in (Z.of_nat (nval s u) <= Z.of_nat (nval s v) + w)%Z.

(** [a + k ≤ b] for atoms. *)
Definition aedge (k : nat) (a b : atom) : edge :=
  (fst a, fst b, (Z.of_nat (snd b) - Z.of_nat (snd a) - Z.of_nat k)%Z).

(** [e1 + k ≤ e2] gives an edge from each atom of [e1] when [e2] is one
    atom. A maximum on the right is a disjunction, which edges cannot
    say, and such a constraint gives none. *)
Definition le_edges (k : nat) (e1 e2 : lvl) : list edge :=
  match lnf e2 with
  | cons b nil => map (fun a => aedge k a b) (lnf e1)
  | _ => nil
  end.

Lemma le_edges_valid s k e1 e2 : leval s e1 + k <= leval s e2 ->
  forall ed, In ed (le_edges k e1 e2) -> evalid s ed.
Proof.
  intros H ed; unfold le_edges.
  destruct (lnf_attained s e2) as (b' & Hb' & Eb).
  destruct (lnf e2) as [| b [| b2 l]]; [intros [] | | intros []].
  destruct Hb' as [<- | []]; intros Hin; apply in_map_iff in Hin as (a & <- & Ha).
  pose proof (lnf_le s _ _ Ha); unfold evalid, aedge, aval in *; lia.
Qed.

Definition cedges (c : cstr) : list edge :=
  match c with
  | CLt e1 e2 => le_edges 1 e1 e2
  | CLe e1 e2 => le_edges 0 e1 e2
  | CEq e1 e2 => le_edges 0 e1 e2 ++ le_edges 0 e2 e1
  end.

Lemma cedges_valid s c : csat1 s c -> forall ed, In ed (cedges c) -> evalid s ed.
Proof.
  destruct c; cbn; intros H ed Hin.
  - apply (le_edges_valid _ 1 e1 e2); [lia | exact Hin].
  - apply (le_edges_valid _ 0 e1 e2); [lia | exact Hin].
  - apply in_app_or in Hin as [Hin | Hin]; [apply (le_edges_valid _ 0 e1 e2) | apply (le_edges_valid _ 0 e2 e1)];
      (lia || exact Hin).
Qed.

Definition enodes (E : list edge) : list node :=
  flat_map (fun ed => let '(u, v, _) := ed in cons u (cons v nil)) E.

(** The constraints' edges, and [0 ≤ u] for each node of them and of
    [us]. *)
Definition gedges (C : list cstr) (us : list node) : list edge :=
  let E := flat_map cedges C in E ++ map (fun u => (None, u, 0%Z)) (us ++ enodes E).

Lemma gedges_valid s C us : csat s C -> forall ed, In ed (gedges C us) -> evalid s ed.
Proof.
  intros Hs ed Hin; apply in_app_or in Hin as [Hin | Hin].
  - apply in_flat_map in Hin as (c & Hc & Hin); exact (cedges_valid _ _ (Hs _ Hc) _ Hin).
  - apply in_map_iff in Hin as (u & <- & _); cbn; lia.
Qed.

(** * Shortest paths *)

Definition node_eqb (u v : node) : bool :=
  match u, v with
  | None, None => true
  | Some x, Some y => Nat.eqb x y
  | _, _ => false
  end.

Lemma node_eqb_eq u v : node_eqb u v = true -> u = v.
Proof. destruct u, v; cbn; try discriminate; [intros E; apply Nat.eqb_eq in E; subst |]; reflexivity. Qed.

Definition omin (o : option Z) (z : Z) : option Z :=
  match o with Some y => Some (Z.min y z) | None => Some z end.

(** One round of Bellman–Ford: [d v] bounds [u ≤ v + d v] for a fixed
    source [u]. *)
Definition relax (E : list edge) (d : node -> option Z) (v : node) : option Z :=
  fold_left (fun acc ed => let '(a, b, w) := ed in
    if node_eqb b v then match d a with Some z => omin acc (z + w) | None => acc end else acc)
    E (d v).

Definition dist (E : list edge) (n : nat) (u : node) : node -> option Z :=
  Nat.iter n (relax E) (fun v => if node_eqb v u then Some 0%Z else None).

Definition fuel (E : list edge) : nat := S (length E).

Definition sound_from (s : nat -> nat) (u : node) (d : node -> option Z) : Prop :=
  forall v z, d v = Some z -> (Z.of_nat (nval s u) <= Z.of_nat (nval s v) + z)%Z.

Lemma relax_sound s E d u : (forall ed, In ed E -> evalid s ed) -> sound_from s u d ->
  sound_from s u (relax E d).
Proof.
  intros HE Hd v; unfold relax.
  enough (G : forall L acc, (forall ed, In ed L -> evalid s ed) ->
    (forall z, acc = Some z -> (Z.of_nat (nval s u) <= Z.of_nat (nval s v) + z)%Z) ->
    forall z, fold_left (fun acc ed => let '(a, b, w) := ed in
      if node_eqb b v then match d a with Some z => omin acc (z + w) | None => acc end else acc) L acc = Some z ->
    (Z.of_nat (nval s u) <= Z.of_nat (nval s v) + z)%Z) by exact (G E (d v) HE (Hd v)).
  induction L as [| [[a b] w] L IH]; cbn; intros acc HL Hacc; [exact Hacc |].
  apply IH; [intros ed Hed; apply HL; right; exact Hed |].
  destruct (node_eqb b v) eqn:Eb; [apply node_eqb_eq in Eb; subst b | exact Hacc].
  destruct (d a) as [z0 |] eqn:Ea; [| exact Hacc].
  pose proof (Hd _ _ Ea) as H1; pose proof (HL _ (or_introl eq_refl)) as H2; cbn in H2.
  intros z Hz; destruct acc as [y |]; cbn in Hz; injection Hz as <-; [specialize (Hacc y eq_refl) |]; lia.
Qed.

Lemma dist_sound s E n u : (forall ed, In ed E -> evalid s ed) -> sound_from s u (dist E n u).
Proof.
  intros HE; induction n as [| n IH]; [| exact (relax_sound _ _ _ _ HE IH)].
  intros v z; cbn; destruct (node_eqb v u) eqn:Ev; [| discriminate].
  apply node_eqb_eq in Ev; subst v; intros [= <-]; lia.
Qed.

(** * The decision *)

(** [a + k ≤ b] along a path. *)
Definition aentails (E : list edge) (k : nat) (a b : atom) : bool :=
  match dist E (fuel E) (fst a) (fst b) with
  | Some z => Z.leb (z + Z.of_nat (snd a) + Z.of_nat k) (Z.of_nat (snd b))
  | None => false
  end.

(** A cycle of negative weight: no assignment meets the constraints. *)
Definition incons (E : list edge) : bool :=
  existsb (fun u => match dist E (fuel E) u u with Some z => Z.ltb z 0 | None => false end) (enodes E).

(** [e1 + k ≤ e2] under [C]: the constraints are inconsistent, or each
    atom of [e1] plus [k] is below some atom of [e2] along a path. *)
Definition entails_k (C : list cstr) (k : nat) (e1 e2 : lvl) : bool :=
  let E := gedges C (map fst (lnf e1 ++ lnf e2)) in
  incons E || forallb (fun a => existsb (fun b => aentails E k a b) (lnf e2)) (lnf e1).

Theorem entails_k_sound C k e1 e2 : entails_k C k e1 e2 = true ->
  forall s, csat s C -> leval s e1 + k <= leval s e2.
Proof.
  unfold entails_k; set (E := gedges _ _); intros H s Hs.
  pose proof (gedges_valid s C (map fst (lnf e1 ++ lnf e2)) Hs) as HE; fold E in HE.
  apply orb_true_iff in H as [H | H].
  - exfalso; apply existsb_exists in H as (u & _ & Hu).
    destruct (dist E (fuel E) u u) as [z |] eqn:Ez; [| discriminate].
    apply Z.ltb_lt in Hu; pose proof (dist_sound _ _ (fuel E) u HE u z Ez); lia.
  - destruct (lnf_attained s e1) as (a & Ha & Ea).
    rewrite forallb_forall in H; specialize (H a Ha).
    apply existsb_exists in H as (b & Hb & Hab); pose proof (lnf_le s _ _ Hb).
    unfold aentails in Hab; destruct (dist E (fuel E) (fst a) (fst b)) as [z |] eqn:Ez; [| discriminate].
    apply Z.leb_le in Hab; pose proof (dist_sound _ _ (fuel E) _ HE _ z Ez).
    unfold aval in *; lia.
Qed.

Definition centails (C : list cstr) (c : cstr) : bool :=
  match c with
  | CLt e1 e2 => entails_k C 1 e1 e2
  | CLe e1 e2 => entails_k C 0 e1 e2
  | CEq e1 e2 => entails_k C 0 e1 e2 && entails_k C 0 e2 e1
  end.

Theorem centails_sound C c : centails C c = true -> forall s, csat s C -> csat1 s c.
Proof.
  destruct c; cbn; intros H s Hs.
  - pose proof (entails_k_sound _ _ _ _ H s Hs); lia.
  - pose proof (entails_k_sound _ _ _ _ H s Hs); lia.
  - apply andb_true_iff in H as [H1 H2].
    pose proof (entails_k_sound _ _ _ _ H1 s Hs); pose proof (entails_k_sound _ _ _ _ H2 s Hs); lia.
Qed.

(** The side condition of level substitution. *)
Definition lentails_dec (C' : list cstr) (th : nat -> lvl) (C : list cstr) : bool :=
  forallb (fun c => centails C' (csub th c)) C.

Theorem lentails_dec_sound C' th C : lentails_dec C' th C = true -> lentails C' th C.
Proof.
  intros H s Hs c Hc; apply csat1_csub.
  unfold lentails_dec in H; rewrite forallb_forall in H; exact (centails_sound _ _ (H c Hc) s Hs).
Qed.

(** * The rules with decided side conditions *)

Lemma pty_lift_dec C G e1 e2 a : entails_k C 0 e1 e2 = true ->
  PTyping C G a (pSort e1) -> PTyping C G (pLift e1 e2 a) (pSort e2).
Proof. intros H; apply pty_lift; intros s Hs; pose proof (entails_k_sound _ _ _ _ H s Hs); lia. Qed.

Lemma pty_cU_dec C G e j : PWfCtx C G -> entails_k C 1 j e = true -> PTyping C G (pcU e j) (pSort e).
Proof. intros HG H; apply pty_cU; [exact HG |]; intros s Hs; pose proof (entails_k_sound _ _ _ _ H s Hs); lia. Qed.

Theorem ptyping_lsub_dec C C' th G t A : lentails_dec C' th C = true -> PTyping C G t A ->
  PTyping C' (map (plsub th) G) (plsub th t) (plsub th A).
Proof. intros H; apply ptyping_lsub, lentails_dec_sound, H. Qed.

(** * Examples *)

(** [up], its side condition decided. *)
Example up_typed_dec : PTyping up_cstr nil up_body up_type.
Proof.
  apply pty_lam; [apply pwf_sort, pwf_nil |].
  apply pty_lift_dec; [reflexivity |].
  apply (pty_var _ _ _ (pSort (LVar 0))); [apply pwf_cons; [apply pwf_nil | apply pwf_sort, pwf_nil] | exact (pin_here nil (pSort (LVar 0)))].
Qed.

(** Its instance at [a] and [max(a, b)], the condition decided. *)
Example up_at_max_dec : PTyping nil nil (plsub up_at up_body) (plsub up_at up_type).
Proof. exact (ptyping_lsub_dec up_cstr nil up_at _ _ _ eq_refl up_typed_dec). Qed.

(** Along a path, through a maximum on the left, from a constant, under a
    successor, and from inconsistent constraints. *)
Example entails_path : entails_k (cons (CLe (LVar 0) (LVar 1)) (cons (CLt (LVar 1) (LVar 2)) nil)) 1 (LVar 0) (LVar 2) = true.
Proof. reflexivity. Qed.

Example entails_max_left : entails_k (cons (CLe (LVar 0) (LVar 2)) (cons (CLe (LVar 1) (LVar 2)) nil)) 0 (LMax (LVar 0) (LVar 1)) (LVar 2) = true.
Proof. reflexivity. Qed.

Example entails_const : entails_k nil 1 (LNum 0) (LSucc (LVar 0)) = true.
Proof. reflexivity. Qed.

Example entails_incons : entails_k (cons (CLt (LVar 0) (LVar 0)) nil) 0 (LNum 5) (LNum 0) = true.
Proof. reflexivity. Qed.

(** Refused: a maximum on the right of a constraint gives no edge, so
    [u ≤ max(v, w)] does not follow from itself. Complete reasoning
    needs its disjunction (part 5). *)
Example entails_max_right_refused :
  entails_k (cons (CLe (LVar 0) (LMax (LVar 1) (LVar 2))) nil) 0 (LVar 0) (LMax (LVar 1) (LVar 2)) = false.
Proof. reflexivity. Qed.
```

`LevelCheck.v`, batch 4, compiled the same way with `-R <its directory> LV`
beside `LevelVars.v` and `LevelEntail.v`:

```coq
From Stdlib Require Import List Lia PeanoNat ZArith Bool.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import NormalisationDefinition.
From LV Require Import LevelVars LevelEntail.
Import DeclarativeTypingData.

(** * Levels compared by entailment *)

Definition leqv (C : list cstr) (e e' : lvl) : bool := entails_k C 0 e e' && entails_k C 0 e' e.

Lemma leqv_sound C e e' : leqv C e e' = true -> forall s, csat s C -> leval s e = leval s e'.
Proof.
  unfold leqv; intros H s Hs; apply andb_prop in H as (H1 & H2).
  pose proof (entails_k_sound _ _ _ _ H1 s Hs); pose proof (entails_k_sound _ _ _ _ H2 s Hs); lia.
Qed.

(** Syntactic equality up to levels the constraints make equal. *)
Fixpoint peqb (C : list cstr) (t u : pterm) : bool :=
  match t, u with
  | pRel n, pRel m => Nat.eqb n m
  | pSort e, pSort e' => leqv C e e'
  | pProd A B, pProd A' B' => peqb C A A' && peqb C B B'
  | pLambda A t, pLambda A' t' => peqb C A A' && peqb C t t'
  | pApp t u, pApp t' u' => peqb C t t' && peqb C u u'
  | pNat, pNat | pZero, pZero => true
  | pSucc t, pSucc t' => peqb C t t'
  | pEl a, pEl a' => peqb C a a'
  | pcU e j, pcU e' j' => leqv C e e' && leqv C j j'
  | pcNat e, pcNat e' => leqv C e e'
  | pcProd a b, pcProd a' b' => peqb C a a' && peqb C b b'
  | pLift e1 e2 a, pLift e1' e2' a' => leqv C e1 e1' && leqv C e2 e2' && peqb C a a'
  | _, _ => false
  end.

(** Such terms have one instance at every assignment meeting the constraints. *)
Lemma peqb_inst C t u : peqb C t u = true -> forall s, csat s C -> inst s t = inst s u.
Proof.
  revert u; induction t; intros [] H s Hs; cbn in H |- *; try discriminate;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    repeat match goal with H : leqv _ _ _ = true |- _ => rewrite (leqv_sound _ _ _ H s Hs); clear H end;
    try (f_equal; eauto; fail); try reflexivity.
  now apply Nat.eqb_eq in H as ->.
Qed.

(** * Context lookup *)

Fixpoint plookup (G : list pterm) (n : nat) : option pterm :=
  match G, n with
  | nil, _ => None
  | cons d _, 0 => Some (pren S d)
  | cons _ G, S n => option_map (pren S) (plookup G n)
  end.

Lemma plookup_in G n d : plookup G n = Some d -> pin_ctx G n d.
Proof.
  revert n d; induction G as [|d' G IH]; intros [|n] d H; cbn in H; try discriminate.
  - injection H as <-; constructor.
  - destruct (plookup G n) as [d''|] eqn:E; cbn in H; [|discriminate].
    injection H as <-; constructor; exact (IH _ _ E).
Qed.

(** * The checker

    By fuel: [pinfer] infers a term's type, [pwty] checks a type and returns
    its decoded form, [pdecode] the decoded form of [El a] for a code [a],
    [pcheck] checks a term against a type, and [pcode] infers the level of a
    code. Two types are convertible when their decoded forms are equal up to
    levels; there is no reduction of terms. *)

Fixpoint pinfer (n : nat) (C : list cstr) (G : list pterm) (t : pterm) {struct n} : option pterm :=
  match n with 0 => None | S n =>
  match t with
  | pRel x => plookup G x
  | pLambda A b =>
      match pwty n C G A, pinfer n C (cons A G) b with
      | Some _, Some B => Some (pProd A B) | _, _ => None end
  | pApp f a =>
      match pinfer n C G f with
      | Some T => match pwty n C G T with
                  | Some (pProd A B) => if pcheck n C G a A then Some (psubst1 a B) else None
                  | _ => None end
      | None => None end
  | pZero => Some pNat
  | pSucc t => if pcheck n C G t pNat then Some pNat else None
  | pcU e j => if entails_k C 1 j e then Some (pSort e) else None
  | pcNat e => Some (pSort e)
  | pcProd a b =>
      match pcode n C G a, pcode n C (cons (pEl a) G) b with
      | Some e1, Some e2 => if leqv C e1 e2 then Some (pSort e1) else None
      | _, _ => None end
  | pLift e1 e2 a =>
      match pcode n C G a with
      | Some e => if leqv C e e1 && entails_k C 0 e1 e2 then Some (pSort e2) else None
      | None => None end
  | _ => None
  end end
with pwty (n : nat) (C : list cstr) (G : list pterm) (T : pterm) {struct n} : option pterm :=
  match n with 0 => None | S n =>
  match T with
  | pSort e => Some (pSort e)
  | pNat => Some pNat
  | pProd A B =>
      match pwty n C G A, pwty n C (cons A G) B with
      | Some A', Some B' => Some (pProd A' B') | _, _ => None end
  | pEl a => match pcode n C G a with Some _ => pdecode n C G a | None => None end
  | _ => None
  end end
with pdecode (n : nat) (C : list cstr) (G : list pterm) (a : pterm) {struct n} : option pterm :=
  match n with 0 => None | S n =>
  match a with
  | pcU e j => if entails_k C 1 j e then Some (pSort j) else None
  | pcNat _ => Some pNat
  | pcProd a1 b1 =>
      match pcode n C G a1, pcode n C (cons (pEl a1) G) b1 with
      | Some e1, Some e2 =>
          if leqv C e1 e2 then
            match pwty n C G (pEl a1), pwty n C (cons (pEl a1) G) (pEl b1) with
            | Some A', Some B' => Some (pProd A' B') | _, _ => None end
          else None
      | _, _ => None end
  | pLift _ _ a1 => match pcode n C G a1 with Some _ => pwty n C G (pEl a1) | None => None end
  | _ => Some (pEl a)
  end end
with pcheck (n : nat) (C : list cstr) (G : list pterm) (t A : pterm) {struct n} : bool :=
  match n with 0 => false | S n =>
  match pinfer n C G t, pwty n C G A with
  | Some B, Some A' => match pwty n C G B with Some B' => peqb C B' A' | None => false end
  | _, _ => false
  end end
with pcode (n : nat) (C : list cstr) (G : list pterm) (a : pterm) {struct n} : option lvl :=
  match n with 0 => None | S n =>
  match pinfer n C G a with
  | Some T => match pwty n C G T with Some (pSort e) => Some e | _ => None end
  | None => None
  end end.

(** * Soundness *)

Definition PConvType C G A B := forall s, csat s C -> [ pctx s G |-[de] inst s A ≅ inst s B ].

Lemma pty_conv C G t A B : PTyping C G t A -> PConvType C G A B -> PTyping C G t B.
Proof. intros D H s Hs; exact (wfTermConv (D s Hs) (H s Hs)). Qed.

Lemma pty_sort_eq C G a e e' : leqv C e e' = true -> PTyping C G a (pSort e) -> PTyping C G a (pSort e').
Proof. intros H D s Hs; cbn; rewrite <- (leqv_sound _ _ _ H s Hs); exact (D s Hs). Qed.

Lemma el_iter_lift G a l k : [G |-[de] a : U l] -> [G |-[de] tEl (Nat.iter k cLift a) ≅ tEl a].
Proof.
  intros D; induction k as [|k IH]; [exact (TypeRefl (wfTypeEl D)) |].
  rewrite Nat.iter_succ; exact (TypeTrans (TypeElLift (iter_lift_typed _ _ _ k D)) IH).
Qed.

Definition SInfer n := forall C G t A, PWfCtx C G -> pinfer n C G t = Some A -> PTyping C G t A.
Definition SWty n := forall C G T T', PWfCtx C G -> pwty n C G T = Some T' ->
  PWfType C G T × PConvType C G T T'.
Definition SDecode n := forall C G a e T', PWfCtx C G -> PTyping C G a (pSort e) ->
  pdecode n C G a = Some T' -> PConvType C G (pEl a) T'.
Definition SCheck n := forall C G t A, PWfCtx C G -> pcheck n C G t A = true -> PTyping C G t A.
Definition SCode n := forall C G a e, PWfCtx C G -> pcode n C G a = Some e -> PTyping C G a (pSort e).

Theorem checker_sound n : SInfer n × SWty n × SDecode n × SCheck n × SCode n.
Proof.
  induction n as [|n IH].
  { repeat split; intros until 1; cbn; discriminate. }
  destruct IH as (Hi & Hw & Hd & Hc & Hk).
  assert (Hpi : SInfer (S n)).
  { intros C G t A HG E; destruct t; cbn in E; try discriminate.
    - intros s Hs; exact (wfVar (HG s Hs) (pin_ctx_inst s _ _ _ (plookup_in _ _ _ E))).
    - destruct (pwty n C G t1) as [A'|] eqn:E1; [|discriminate].
      destruct (pinfer n C (cons t1 G) t2) as [B|] eqn:E2; [|discriminate].
      injection E as <-; destruct (Hw _ _ _ _ HG E1) as (W & _).
      exact (pty_lam _ _ _ _ _ W (Hi _ _ _ _ (pwf_cons _ _ _ HG W) E2)).
    - destruct (pinfer n C G t1) as [T|] eqn:E1; [|discriminate].
      destruct (pwty n C G T) as [[]|] eqn:E2; try discriminate.
      destruct (pcheck n C G t2 _) eqn:E3; [|discriminate].
      injection E as <-; destruct (Hw _ _ _ _ HG E2) as (_ & Cv).
      exact (pty_app _ _ _ _ _ _ (pty_conv _ _ _ _ _ (Hi _ _ _ _ HG E1) Cv) (Hc _ _ _ _ HG E3)).
    - injection E as <-; intros s Hs; exact (wfTermZero (HG s Hs)).
    - destruct (pcheck n C G t pNat) eqn:E1; [|discriminate].
      injection E as <-; intros s Hs; exact (wfTermSucc (Hc _ _ _ _ HG E1 s Hs)).
    - destruct (entails_k C 1 j e) eqn:E1; [|discriminate].
      injection E as <-; exact (pty_cU_dec _ _ _ _ HG E1).
    - injection E as <-; exact (pty_cNat _ _ _ HG).
    - destruct (pcode n C G t1) as [e1|] eqn:E1; [|discriminate].
      destruct (pcode n C (cons (pEl t1) G) t2) as [e2|] eqn:E2; [|discriminate].
      destruct (leqv C e1 e2) eqn:E3; [|discriminate].
      injection E as <-; pose proof (Hk _ _ _ _ HG E1) as Da.
      pose proof (Hk _ _ _ _ (pwf_cons _ _ _ HG (pwf_el _ _ _ _ Da)) E2) as Db.
      apply pty_cProd; [exact Da |].
      refine (pty_sort_eq _ _ _ _ _ _ Db); unfold leqv in *; apply andb_true_iff; apply andb_prop in E3; tauto.
    - destruct (pcode n C G t) as [e|] eqn:E1; [|discriminate].
      destruct (leqv C e e1 && entails_k C 0 e1 e2) eqn:E2; [|discriminate].
      apply andb_prop in E2 as (E2 & E3); injection E as <-.
      exact (pty_lift_dec _ _ _ _ _ E3 (pty_sort_eq _ _ _ _ _ E2 (Hk _ _ _ _ HG E1))). }
  assert (Hpk : SCode (S n)).
  { intros C G a e HG E; cbn in E.
    destruct (pinfer n C G a) as [T|] eqn:E1; [|discriminate].
    destruct (pwty n C G T) as [[]|] eqn:E2; try discriminate.
    injection E as <-; destruct (Hw _ _ _ _ HG E2) as (_ & Cv).
    exact (pty_conv _ _ _ _ _ (Hi _ _ _ _ HG E1) Cv). }
  assert (Hpd : SDecode (S n)).
  { intros C G a e T' HG Da E; destruct a as [n'|e'|A B|A t|t u| | |t|a0|e0 j|e0|a1 b|e1 e2 a1]; cbn in E.
    all: try (injection E as <-; intros s Hs; exact (TypeRefl (wfTypeEl (Da s Hs)))).
    - destruct (entails_k C 1 j e0) eqn:E1; [|discriminate].
      injection E as <-; intros s Hs; pose proof (entails_k_sound _ _ _ _ E1 s Hs).
      refine (TypeElU (HG s Hs) _); lia.
    - injection E as <-; intros s Hs; exact (TypeElNat (HG s Hs)).
    - destruct (pcode n C G a1) as [e1|] eqn:E1; [|discriminate].
      destruct (pcode n C (cons (pEl a1) G) b) as [e2|] eqn:E2; [|discriminate].
      destruct (leqv C e1 e2) eqn:E3; [|discriminate].
      destruct (pwty n C G (pEl a1)) as [A'|] eqn:E4; [|discriminate].
      destruct (pwty n C (cons (pEl a1) G) (pEl b)) as [B'|] eqn:E5; [|discriminate].
      injection E as <-; pose proof (Hk _ _ _ _ HG E1) as Da1.
      assert (HG' : PWfCtx C (cons (pEl a1) G)) by exact (pwf_cons _ _ _ HG (pwf_el _ _ _ _ Da1)).
      pose proof (Hk _ _ _ _ HG' E2) as Db.
      assert (Db' : PTyping C (cons (pEl a1) G) b (pSort e1)).
      { refine (pty_sort_eq _ _ _ _ _ _ Db); unfold leqv in *; apply andb_true_iff; apply andb_prop in E3; tauto. }
      destruct (Hw _ _ _ _ HG E4) as (WA & CA); destruct (Hw _ _ _ _ HG' E5) as (_ & CB).
      intros s Hs; exact (TypeTrans (TypeElProd (Da1 s Hs) (Db' s Hs)) (TypePiCong (WA s Hs) (CA s Hs) (CB s Hs))).
    - destruct (pcode n C G a1) as [e3|] eqn:E1; [|discriminate].
      destruct (Hw _ _ _ _ HG E) as (_ & CA); pose proof (Hk _ _ _ _ HG E1) as Da1.
      intros s Hs; cbn; exact (TypeTrans (el_iter_lift _ _ _ _ (Da1 s Hs)) (CA s Hs)). }
  assert (Hpw : SWty (S n)).
  { intros C G T T' HG E; destruct T as [n'|e'|T1 T2|A t|t u| | |t|a|e0 j|e0|a1 b|e1 e2 a1]; cbn in E; try discriminate.
    - injection E as <-; split; [exact (pwf_sort _ _ _ HG) | intros s Hs; exact (TypeRefl (wfTypeU (HG s Hs)))].
    - destruct (pwty n C G T1) as [A'|] eqn:E1; [|discriminate].
      destruct (pwty n C (cons T1 G) T2) as [B'|] eqn:E2; [|discriminate].
      injection E as <-; destruct (Hw _ _ _ _ HG E1) as (WA & CA).
      destruct (Hw _ _ _ _ (pwf_cons _ _ _ HG WA) E2) as (WB & CB).
      split; [exact (pwf_prod _ _ _ _ WA WB) | intros s Hs; exact (TypePiCong (WA s Hs) (CA s Hs) (CB s Hs))].
    - injection E as <-; split; intros s Hs; [exact (wfTypeNat (HG s Hs)) | exact (TypeRefl (wfTypeNat (HG s Hs)))].
    - destruct (pcode n C G a) as [e|] eqn:E1; [|discriminate].
      pose proof (Hk _ _ _ _ HG E1) as Da.
      split; [exact (pwf_el _ _ _ _ Da) | exact (Hd _ _ _ _ _ HG Da E)]. }
  assert (Hpc : SCheck (S n)).
  { intros C G t A HG E; cbn in E.
    destruct (pinfer n C G t) as [B|] eqn:E1; [|discriminate].
    destruct (pwty n C G A) as [A'|] eqn:E2; [|discriminate].
    destruct (pwty n C G B) as [B'|] eqn:E3; [|discriminate].
    destruct (Hw _ _ _ _ HG E2) as (_ & CA); destruct (Hw _ _ _ _ HG E3) as (_ & CB).
    refine (pty_conv _ _ _ _ _ (Hi _ _ _ _ HG E1) _); intros s Hs.
    pose proof (CB s Hs) as CB'; rewrite (peqb_inst _ _ _ E s Hs) in CB'.
    exact (TypeTrans CB' (TypeSym (CA s Hs))). }
  exact (Hpi, (Hpw, (Hpd, (Hpc, Hpk)))).
Qed.

(** * The checker's interface *)

Fixpoint pwctx (n : nat) (C : list cstr) (G : list pterm) : bool :=
  match G with
  | nil => true
  | cons A G => pwctx n C G && match pwty n C G A with Some _ => true | None => false end
  end.

Lemma pwctx_sound n C G : pwctx n C G = true -> PWfCtx C G.
Proof.
  induction G as [|A G IH]; cbn; intros H; [exact (pwf_nil C) |].
  apply andb_prop in H as (H1 & H2).
  destruct (pwty n C G A) as [A'|] eqn:E; [|discriminate].
  pose proof (IH H1) as HG; exact (pwf_cons _ _ _ HG (fst (fst (snd (checker_sound n)) _ _ _ _ HG E))).
Qed.

(** A checked judgment holds at every instance meeting the constraints. *)
Theorem pcheck_sound n C G t A : pwctx n C G = true -> pcheck n C G t A = true -> PTyping C G t A.
Proof.
  intros H1 H2; exact (fst (snd (snd (snd (checker_sound n)))) _ _ _ _ (pwctx_sound _ _ _ H1) H2).
Qed.

(** Norm and canonicity of a checked closed term, from D5's at each instance. *)
Corollary pcheck_norm n C t A : pcheck n C nil t A = true ->
  forall s, csat s C -> inhabited (normalising (inst s t)).
Proof. intros H; exact (ptm_norm _ _ _ _ (pcheck_sound n C nil t A eq_refl H)). Qed.

Corollary pcheck_nat_canonicity n C t : pcheck n C nil t pNat = true -> forall s, csat s C ->
  exists k, inhabited (ConvTermDecl nil tNat (inst s t) (Nat.iter k tSucc tZero)).
Proof. intros H; exact (pnat_canonicity _ _ (pcheck_sound n C nil t pNat eq_refl H)). Qed.

(** * Examples, each decided by computation *)

Definition u := LVar 0.
Definition v := LVar 1.

(** Rocq's [up@{u v | u <= v}], batch 1's [up_typed], now by the checker. *)
Example up_checked : pcheck 10 up_cstr nil up_body up_type = true.
Proof. reflexivity. Qed.

(** The polymorphic identity [fun (A : Type@{u}) (x : A) => x], under no constraint. *)
Example id_checked : pcheck 10 nil nil (pLambda (pSort u) (pLambda (pEl (pRel 0)) (pRel 0)))
  (pProd (pSort u) (pProd (pEl (pRel 0)) (pEl (pRel 1)))) = true.
Proof. reflexivity. Qed.

(** An element of a lifted code is one of the code: [El (lift A) ≅ El A]. *)
Example el_lift_checked : pcheck 10 up_cstr nil
  (pLambda (pSort u) (pLambda (pEl (pLift u v (pRel 0))) (pRel 0)))
  (pProd (pSort u) (pProd (pEl (pLift u v (pRel 0))) (pEl (pRel 1)))) = true.
Proof. reflexivity. Qed.

(** Levels equal under the constraints: [cNat] at [max(u, v)] is a code at [v]
    when [u ≤ v]. *)
Example max_level_checked : pcheck 10 up_cstr nil (pcNat (LMax u v)) (pSort v) = true.
Proof. reflexivity. Qed.

(** Decoding a product code: [El (cProd ℕ ℕ)] is [ℕ → ℕ]. *)
Example el_prod_checked : pcheck 10 nil nil
  (pLambda (pEl (pcProd (pcNat u) (pcNat u))) (pRel 0))
  (pProd (pEl (pcProd (pcNat u) (pcNat u))) (pProd pNat pNat)) = true.
Proof. reflexivity. Qed.

(** A level the constraints do not fix is refused: [cU v u] needs [u < v]. *)
Example cU_refused : pcheck 10 up_cstr nil (pcU v u) (pSort v) = false.
Proof. reflexivity. Qed.

(** Refused although it holds at every instance: the code [(fun a => a) (cNat u)]
    decodes to [ℕ] only after a β-step, and the checker reduces no term. *)
Definition beta_code : pterm := pApp (pLambda (pSort u) (pRel 0)) (pcNat u).

Example beta_refused : pcheck 10 nil nil (pLambda (pEl beta_code) (pRel 0)) (pProd (pEl beta_code) pNat) = false.
Proof. reflexivity. Qed.

Lemma beta_holds : PTyping nil nil (pLambda (pEl beta_code) (pRel 0)) (pProd (pEl beta_code) pNat).
Proof.
  assert (Dc : PTyping nil nil beta_code (pSort u)).
  { refine (pcheck_sound 10 nil nil _ _ eq_refl _); reflexivity. }
  refine (pty_lam _ _ _ _ _ (pwf_el _ _ _ _ Dc) _).
  intros s Hs; pose proof (wfTypeEl (Dc s Hs)) as W; cbn in W |- *.
  pose proof (concons connil W) as HG.
  assert (Db : [ε ,, tEl (tApp (tLambda (U (s 0)) (tRel 0)) (cNat (s 0))) |-[de]
                tApp (tLambda (U (s 0)) (tRel 0)) (cNat (s 0)) ≅ cNat (s 0) : U (s 0)])
    by exact (TermBRed (wfTypeU HG) (wfVar (concons HG (wfTypeU HG)) (in_here _ _)) (wfTermcNat HG)).
  refine (wfTermConv (wfVar HG (in_here _ _)) _).
  exact (TypeTrans (TypeElCong Db) (TypeElNat HG)).
Qed.
```

`LevelReduce.v`, batch 5, compiled the same way with `-R <its directory> LV`
beside the files above:

```coq
From Stdlib Require Import List Lia PeanoNat ZArith Bool.
From Loquat.MLTTTarget.Syntax Require Import All UntypedReductionLemmas.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import SubjectReductionSteps.
From Loquat.LibLogRel Require GenericJudgments.
From LV Require Import LevelVars LevelEntail LevelCheck.
Import DeclarativeTypingData.

(** * Weak-head β-reduction of the fragment's terms *)

Fixpoint pwh (n : nat) (t : pterm) : pterm :=
  match n with 0 => t | S n =>
  match t with
  | pApp f a => match pwh n f with pLambda _ b => pwh n (psubst1 a b) | f' => pApp f' a end
  | _ => t
  end end.

Lemma redalg_trans t u w : RedClosureAlg t u -> RedClosureAlg u w -> RedClosureAlg t w.
Proof. intros R1 R2; induction R1 as [|? ? ? o _ IH]; [exact R2 | exact (redSuccAlg o (IH R2))]. Qed.

(** One polymorphic step is D5's reduction at every instance. *)
Lemma pwh_red n t s : RedClosureAlg (inst s t) (inst s (pwh n t)).
Proof.
  induction n as [|n IH] in t |- *; [constructor |].
  destruct t; cbn [pwh]; try constructor.
  pose proof (IH t1) as R; destruct (pwh n t1); cbn [inst] in R |- *; try exact (redalg_app R).
  refine (redalg_trans _ _ _ (redalg_app R) (redSuccAlg BRed _)).
  rewrite <- inst_psubst1; exact (IH _).
Qed.

(** * Judgments as D5's subject reduction gives them: inhabited at each instance *)

Definition QWfCtx C G := forall s, csat s C -> inhabited (WfContextDecl (pctx s G)).
Definition QWfType C G A := forall s, csat s C -> inhabited (WfTypeDecl (pctx s G) (inst s A)).
Definition QTyping C G t A := forall s, csat s C -> inhabited (TypingDecl (pctx s G) (inst s A) (inst s t)).
Definition QConvType C G A B := forall s, csat s C -> inhabited (ConvTypeDecl (pctx s G) (inst s A) (inst s B)).

Lemma qwf_cons C G A : QWfCtx C G -> QWfType C G A -> QWfCtx C (cons A G).
Proof. intros HG HA s Hs; destruct (HG s Hs) as [g], (HA s Hs) as [w]; constructor; exact (concons g w). Qed.

Lemma qwf_el C G a e : QTyping C G a (pSort e) -> QWfType C G (pEl a).
Proof. intros D s Hs; destruct (D s Hs) as [d]; constructor; exact (wfTypeEl d). Qed.

Lemma qty_conv C G t A B : QTyping C G t A -> QConvType C G A B -> QTyping C G t B.
Proof. intros D H s Hs; destruct (D s Hs) as [d], (H s Hs) as [h]; constructor; exact (wfTermConv d h). Qed.

Lemma qty_sort_eq C G a e e' : leqv C e e' = true -> QTyping C G a (pSort e) -> QTyping C G a (pSort e').
Proof. intros H D s Hs; cbn; rewrite <- (leqv_sound _ _ _ H s Hs); exact (D s Hs). Qed.

Lemma leqv_sym C e e' : leqv C e e' = true -> leqv C e' e = true.
Proof. unfold leqv; rewrite andb_comm; exact id. Qed.

(** A code reduced by [pwh] is convertible with it, and typed at its level. *)
Lemma qcode_red n C G a e : QTyping C G a (pSort e) ->
  QTyping C G (pwh n a) (pSort e) × (forall s, csat s C ->
    inhabited (ConvTermDecl (pctx s G) (inst s (pSort e)) (inst s a) (inst s (pwh n a)))).
Proof.
  intros D; split; intros s Hs; destruct (D s Hs) as [d].
  - exact (subject_reduction_raw d (pwh_red n a s)).
  - destruct (subject_reduction d (pwh_red n a s)) as [r]; constructor; exact (GenericJudgments.reddecl_conv _ _ _ _ r).
Qed.

(** * The checker, with codes reduced before they are decoded

    As batch 4's, but for the decoded form of [El a] when [a] is no code
    former: [a] is reduced by [pwh], and decoded again if that gives one. *)

Definition qdecode_ne (n : nat) (rec : pterm -> option pterm) (a : pterm) : option pterm :=
  match pwh n a with
  | (pcU _ _ | pcNat _ | pcProd _ _ | pLift _ _ _) as a' => rec a'
  | a' => Some (pEl a')
  end.

Fixpoint qinfer (n : nat) (C : list cstr) (G : list pterm) (t : pterm) {struct n} : option pterm :=
  match n with 0 => None | S n =>
  match t with
  | pRel x => plookup G x
  | pLambda A b =>
      match qwty n C G A, qinfer n C (cons A G) b with
      | Some _, Some B => Some (pProd A B) | _, _ => None end
  | pApp f a =>
      match qinfer n C G f with
      | Some T => match qwty n C G T with
                  | Some (pProd A B) => if qcheck n C G a A then Some (psubst1 a B) else None
                  | _ => None end
      | None => None end
  | pZero => Some pNat
  | pSucc t => if qcheck n C G t pNat then Some pNat else None
  | pcU e j => if entails_k C 1 j e then Some (pSort e) else None
  | pcNat e => Some (pSort e)
  | pcProd a b =>
      match qcode n C G a, qcode n C (cons (pEl a) G) b with
      | Some e1, Some e2 => if leqv C e1 e2 then Some (pSort e1) else None
      | _, _ => None end
  | pLift e1 e2 a =>
      match qcode n C G a with
      | Some e => if leqv C e e1 && entails_k C 0 e1 e2 then Some (pSort e2) else None
      | None => None end
  | _ => None
  end end
with qwty (n : nat) (C : list cstr) (G : list pterm) (T : pterm) {struct n} : option pterm :=
  match n with 0 => None | S n =>
  match T with
  | pSort e => Some (pSort e)
  | pNat => Some pNat
  | pProd A B =>
      match qwty n C G A, qwty n C (cons A G) B with
      | Some A', Some B' => Some (pProd A' B') | _, _ => None end
  | pEl a => match qcode n C G a with Some _ => qdecode n C G a | None => None end
  | _ => None
  end end
with qdecode (n : nat) (C : list cstr) (G : list pterm) (a : pterm) {struct n} : option pterm :=
  match n with 0 => None | S n =>
  match a with
  | pcU e j => if entails_k C 1 j e then Some (pSort j) else None
  | pcNat _ => Some pNat
  | pcProd a1 b1 =>
      match qcode n C G a1, qcode n C (cons (pEl a1) G) b1 with
      | Some e1, Some e2 =>
          if leqv C e1 e2 then
            match qwty n C G (pEl a1), qwty n C (cons (pEl a1) G) (pEl b1) with
            | Some A', Some B' => Some (pProd A' B') | _, _ => None end
          else None
      | _, _ => None end
  | pLift _ _ a1 => match qcode n C G a1 with Some _ => qwty n C G (pEl a1) | None => None end
  | _ => qdecode_ne n (qdecode n C G) a
  end end
with qcheck (n : nat) (C : list cstr) (G : list pterm) (t A : pterm) {struct n} : bool :=
  match n with 0 => false | S n =>
  match qinfer n C G t, qwty n C G A with
  | Some B, Some A' => match qwty n C G B with Some B' => peqb C B' A' | None => false end
  | _, _ => false
  end end
with qcode (n : nat) (C : list cstr) (G : list pterm) (a : pterm) {struct n} : option lvl :=
  match n with 0 => None | S n =>
  match qinfer n C G a with
  | Some T => match qwty n C G T with Some (pSort e) => Some e | _ => None end
  | None => None
  end end.

(** * Soundness *)

Lemma qdecode_ne_sound n rec C G a e T' : QTyping C G a (pSort e) ->
  (forall a' T', QTyping C G a' (pSort e) -> rec a' = Some T' -> QConvType C G (pEl a') T') ->
  qdecode_ne n rec a = Some T' -> QConvType C G (pEl a) T'.
Proof.
  intros Da Hrec E; unfold qdecode_ne in E.
  destruct (qcode_red n _ _ _ _ Da) as (Da' & Cv).
  assert (Hel : QConvType C G (pEl a) (pEl (pwh n a)))
    by (intros s Hs; destruct (Cv s Hs) as [c]; constructor; exact (TypeElCong c)).
  destruct (pwh n a) eqn:Ew;
    try (injection E as <-; exact Hel);
    (intros s Hs; destruct (Hel s Hs) as [h], (Hrec _ _ Da' E s Hs) as [h']; constructor; exact (TypeTrans h h')).
Qed.

Definition QSInfer n := forall C G t A, QWfCtx C G -> qinfer n C G t = Some A -> QTyping C G t A.
Definition QSWty n := forall C G T T', QWfCtx C G -> qwty n C G T = Some T' ->
  QWfType C G T × QConvType C G T T'.
Definition QSDecode n := forall C G a e T', QWfCtx C G -> QTyping C G a (pSort e) ->
  qdecode n C G a = Some T' -> QConvType C G (pEl a) T'.
Definition QSCheck n := forall C G t A, QWfCtx C G -> qcheck n C G t A = true -> QTyping C G t A.
Definition QSCode n := forall C G a e, QWfCtx C G -> qcode n C G a = Some e -> QTyping C G a (pSort e).

Theorem qchecker_sound n : QSInfer n × QSWty n × QSDecode n × QSCheck n × QSCode n.
Proof.
  induction n as [|n IH].
  { refine (_, (_, (_, (_, _)))); unfold QSInfer, QSWty, QSDecode, QSCheck, QSCode; intros;
    match goal with E : _ = _ |- _ => cbn in E; discriminate end. }
  destruct IH as (Hi & Hw & Hd & Hc & Hk).
  assert (Hpi : QSInfer (S n)).
  { intros C G t A HG E; destruct t as [x|e'|A0 B0|A0 b|f a| | |t|a|e j|e|a b|e1 e2 a]; cbn in E; try discriminate.
    - intros s Hs; destruct (HG s Hs) as [g]; constructor.
      exact (wfVar g (pin_ctx_inst s _ _ _ (plookup_in _ _ _ E))).
    - destruct (qwty n C G A0) as [A'|] eqn:E1; [|discriminate].
      destruct (qinfer n C (cons A0 G) b) as [B|] eqn:E2; [|discriminate].
      injection E as <-; destruct (Hw _ _ _ _ HG E1) as (W & _).
      pose proof (Hi _ _ _ _ (qwf_cons _ _ _ HG W) E2) as D.
      intros s Hs; destruct (W s Hs) as [w], (D s Hs) as [d]; constructor; exact (wfTermLam w d).
    - destruct (qinfer n C G f) as [T|] eqn:E1; [|discriminate].
      destruct (qwty n C G T) as [[]|] eqn:E2; try discriminate.
      destruct (qcheck n C G a _) eqn:E3; [|discriminate].
      injection E as <-; destruct (Hw _ _ _ _ HG E2) as (_ & Cv).
      pose proof (qty_conv _ _ _ _ _ (Hi _ _ _ _ HG E1) Cv) as Df; pose proof (Hc _ _ _ _ HG E3) as Da.
      intros s Hs; destruct (Df s Hs) as [df], (Da s Hs) as [da]; constructor.
      rewrite inst_psubst1; exact (wfTermApp df da).
    - injection E as <-; intros s Hs; destruct (HG s Hs) as [g]; constructor; exact (wfTermZero g).
    - destruct (qcheck n C G t pNat) eqn:E1; [|discriminate].
      injection E as <-; intros s Hs; destruct (Hc _ _ _ _ HG E1 s Hs) as [d]; constructor; exact (wfTermSucc d).
    - destruct (entails_k C 1 j e) eqn:E1; [|discriminate].
      injection E as <-; intros s Hs; destruct (HG s Hs) as [g]; constructor.
      pose proof (entails_k_sound _ _ _ _ E1 s Hs); refine (wfTermcU g _); lia.
    - injection E as <-; intros s Hs; destruct (HG s Hs) as [g]; constructor; exact (wfTermcNat g).
    - destruct (qcode n C G a) as [e1|] eqn:E1; [|discriminate].
      destruct (qcode n C (cons (pEl a) G) b) as [e2|] eqn:E2; [|discriminate].
      destruct (leqv C e1 e2) eqn:E3; [|discriminate].
      injection E as <-; pose proof (Hk _ _ _ _ HG E1) as Da.
      pose proof (qty_sort_eq _ _ _ _ _ (leqv_sym _ _ _ E3) (Hk _ _ _ _ (qwf_cons _ _ _ HG (qwf_el _ _ _ _ Da)) E2)) as Db.
      intros s Hs; destruct (Da s Hs) as [da], (Db s Hs) as [db]; constructor; exact (wfTermcProd da db).
    - destruct (qcode n C G a) as [e|] eqn:E1; [|discriminate].
      destruct (leqv C e e1 && entails_k C 0 e1 e2) eqn:E2; [|discriminate].
      apply andb_prop in E2 as (E2 & E3); injection E as <-.
      pose proof (qty_sort_eq _ _ _ _ _ E2 (Hk _ _ _ _ HG E1)) as Da.
      intros s Hs; destruct (Da s Hs) as [da]; constructor; cbn.
      pose proof (iter_lift_typed _ _ _ (leval s e2 - leval s e1) da) as D'.
      pose proof (entails_k_sound _ _ _ _ E3 s Hs).
      replace (leval s e2 - leval s e1 + leval s e1) with (leval s e2) in D' by lia.
      exact D'. }
  assert (Hpk : QSCode (S n)).
  { intros C G a e HG E; cbn in E.
    destruct (qinfer n C G a) as [T|] eqn:E1; [|discriminate].
    destruct (qwty n C G T) as [[]|] eqn:E2; try discriminate.
    injection E as <-; destruct (Hw _ _ _ _ HG E2) as (_ & Cv).
    exact (qty_conv _ _ _ _ _ (Hi _ _ _ _ HG E1) Cv). }
  assert (Hpd : QSDecode (S n)).
  { intros C G a e T' HG Da E; destruct a as [x|e'|A B|A t|t u| | |t|a0|e0 j|e0|a1 b|e1 e2 a1]; cbn in E.
    all: try exact (qdecode_ne_sound n _ _ _ _ _ _ Da (fun a' T'' Da' => Hd _ _ _ _ _ HG Da') E).
    - destruct (entails_k C 1 j e0) eqn:E1; [|discriminate].
      injection E as <-; intros s Hs; destruct (HG s Hs) as [g]; constructor.
      pose proof (entails_k_sound _ _ _ _ E1 s Hs); refine (TypeElU g _); lia.
    - injection E as <-; intros s Hs; destruct (HG s Hs) as [g]; constructor; exact (TypeElNat g).
    - destruct (qcode n C G a1) as [e1|] eqn:E1; [|discriminate].
      destruct (qcode n C (cons (pEl a1) G) b) as [e2|] eqn:E2; [|discriminate].
      destruct (leqv C e1 e2) eqn:E3; [|discriminate].
      destruct (qwty n C G (pEl a1)) as [A'|] eqn:E4; [|discriminate].
      destruct (qwty n C (cons (pEl a1) G) (pEl b)) as [B'|] eqn:E5; [|discriminate].
      injection E as <-; pose proof (Hk _ _ _ _ HG E1) as Da1.
      pose proof (qwf_cons _ _ _ HG (qwf_el _ _ _ _ Da1)) as HG'.
      pose proof (qty_sort_eq _ _ _ _ _ (leqv_sym _ _ _ E3) (Hk _ _ _ _ HG' E2)) as Db.
      destruct (Hw _ _ _ _ HG E4) as (WA & CA); destruct (Hw _ _ _ _ HG' E5) as (_ & CB).
      intros s Hs; destruct (Da1 s Hs) as [da], (Db s Hs) as [db], (WA s Hs) as [wa], (CA s Hs) as [ca], (CB s Hs) as [cb].
      constructor; exact (TypeTrans (TypeElProd da db) (TypePiCong wa ca cb)).
    - destruct (qcode n C G a1) as [e3|] eqn:E1; [|discriminate].
      destruct (Hw _ _ _ _ HG E) as (_ & CA); pose proof (Hk _ _ _ _ HG E1) as Da1.
      intros s Hs; destruct (Da1 s Hs) as [da], (CA s Hs) as [ca]; constructor; cbn.
      exact (TypeTrans (el_iter_lift _ _ _ _ da) ca). }
  assert (Hpw : QSWty (S n)).
  { intros C G T T' HG E; destruct T as [x|e'|T1 T2|A t|t u| | |t|a|e0 j|e0|a1 b|e1 e2 a1]; cbn in E; try discriminate.
    - injection E as <-; split; intros s Hs; destruct (HG s Hs) as [g]; constructor;
        [exact (wfTypeU g) | exact (TypeRefl (wfTypeU g))].
    - destruct (qwty n C G T1) as [A'|] eqn:E1; [|discriminate].
      destruct (qwty n C (cons T1 G) T2) as [B'|] eqn:E2; [|discriminate].
      injection E as <-; destruct (Hw _ _ _ _ HG E1) as (WA & CA).
      destruct (Hw _ _ _ _ (qwf_cons _ _ _ HG WA) E2) as (WB & CB).
      split; intros s Hs; destruct (WA s Hs) as [wa], (WB s Hs) as [wb], (CA s Hs) as [ca], (CB s Hs) as [cb];
        constructor; [exact (wfTypeProd wa wb) | exact (TypePiCong wa ca cb)].
    - injection E as <-; split; intros s Hs; destruct (HG s Hs) as [g]; constructor;
        [exact (wfTypeNat g) | exact (TypeRefl (wfTypeNat g))].
    - destruct (qcode n C G a) as [e|] eqn:E1; [|discriminate].
      pose proof (Hk _ _ _ _ HG E1) as Da.
      split; [exact (qwf_el _ _ _ _ Da) | exact (Hd _ _ _ _ _ HG Da E)]. }
  assert (Hpc : QSCheck (S n)).
  { intros C G t A HG E; cbn in E.
    destruct (qinfer n C G t) as [B|] eqn:E1; [|discriminate].
    destruct (qwty n C G A) as [A'|] eqn:E2; [|discriminate].
    destruct (qwty n C G B) as [B'|] eqn:E3; [|discriminate].
    destruct (Hw _ _ _ _ HG E2) as (_ & CA); destruct (Hw _ _ _ _ HG E3) as (_ & CB).
    refine (qty_conv _ _ _ _ _ (Hi _ _ _ _ HG E1) _); intros s Hs.
    destruct (CA s Hs) as [ca], (CB s Hs) as [cb]; constructor.
    rewrite (peqb_inst _ _ _ E s Hs) in cb; exact (TypeTrans cb (TypeSym ca)). }
  exact (Hpi, (Hpw, (Hpd, (Hpc, Hpk)))).
Qed.

Fixpoint qwctx (n : nat) (C : list cstr) (G : list pterm) : bool :=
  match G with
  | nil => true
  | cons A G => qwctx n C G && match qwty n C G A with Some _ => true | None => false end
  end.

Lemma qwctx_sound n C G : qwctx n C G = true -> QWfCtx C G.
Proof.
  induction G as [|A G IH]; cbn; intros H; [intros s _; constructor; exact connil |].
  apply andb_prop in H as (H1 & H2).
  destruct (qwty n C G A) as [A'|] eqn:E; [|discriminate].
  pose proof (IH H1) as HG; exact (qwf_cons _ _ _ HG (fst (fst (snd (qchecker_sound n)) _ _ _ _ HG E))).
Qed.

Theorem qcheck_sound n C G t A : qwctx n C G = true -> qcheck n C G t A = true -> QTyping C G t A.
Proof.
  intros H1 H2; exact (fst (snd (snd (snd (qchecker_sound n)))) _ _ _ _ (qwctx_sound _ _ _ H1) H2).
Qed.

(** Batch 4's refusal is now accepted, and its examples still are. *)
Example beta_checked : qcheck 10 nil nil (pLambda (pEl beta_code) (pRel 0)) (pProd (pEl beta_code) pNat) = true.
Proof. vm_compute. reflexivity. Qed.

Example examples_still_checked :
  qcheck 10 up_cstr nil up_body up_type = true /\
  qcheck 10 up_cstr nil (pLambda (pSort u) (pLambda (pEl (pLift u v (pRel 0))) (pRel 0)))
    (pProd (pSort u) (pProd (pEl (pLift u v (pRel 0))) (pEl (pRel 1)))) = true /\
  qcheck 10 nil nil (pLambda (pEl (pcProd (pcNat u) (pcNat u))) (pRel 0))
    (pProd (pEl (pcProd (pcNat u) (pcNat u))) (pProd pNat pNat)) = true.
Proof. repeat split. Qed.

(** A code chosen by a function of a type: [(fun a => cProd a a) (cNat u)]
    decodes to [ℕ → ℕ]. *)
Example beta_prod_checked : qcheck 10 nil nil
  (pLambda (pEl (pApp (pLambda (pSort u) (pcProd (pRel 0) (pRel 1))) (pcNat u))) (pRel 0))
  (pProd (pEl (pApp (pLambda (pSort u) (pcProd (pRel 0) (pRel 1))) (pcNat u))) (pProd pNat pNat)) = true.
Proof. vm_compute. reflexivity. Qed.
```

`LevelSplit.v`, batch 5, compiled the same way beside `LevelVars.v` and
`LevelEntail.v`:

```coq
From Stdlib Require Import List Lia PeanoNat ZArith Bool.
From LV Require Import LevelVars LevelEntail.

(** * Bellman–Ford with each round tabulated

    Batch 3's [dist] leaves each round a function that calls the round before
    at every edge, so evaluating it takes time exponential in the rounds.
    Here each round is tabulated on the nodes before the next one starts. *)

Definition tab (V : list node) (f : node -> option Z) : node -> option Z :=
  let l := map (fun v => (v, f v)) V in
  fun v => match find (fun p => node_eqb (fst p) v) l with Some p => snd p | None => None end.

Lemma tab_sound s u V f : sound_from s u f -> sound_from s u (tab V f).
Proof.
  intros H v z; unfold tab.
  destruct (find _ _) as [[v' o]|] eqn:E; [| discriminate].
  apply find_some in E as (Hin & Heq); apply in_map_iff in Hin as (v'' & Hv & _).
  injection Hv as H1 H2; subst; cbn in Heq; apply node_eqb_eq in Heq as ->; exact (H v z).
Qed.

Definition dist_tab (E : list edge) (n : nat) (u : node) : node -> option Z :=
  Nat.iter n (fun d => tab (cons u (enodes E)) (relax E d)) (fun v => if node_eqb v u then Some 0%Z else None).

Lemma dist_tab_sound s E n u : (forall ed, In ed E -> evalid s ed) -> sound_from s u (dist_tab E n u).
Proof.
  intros HE; induction n as [| n IH]; [| exact (tab_sound _ _ _ _ (relax_sound _ _ _ _ HE IH))].
  intros v z; cbn; destruct (node_eqb v u) eqn:Ev; [| discriminate].
  apply node_eqb_eq in Ev; subst v; intros [= <-]; lia.
Qed.

Definition aentails_tab (E : list edge) (k : nat) (a b : atom) : bool :=
  match dist_tab E (fuel E) (fst a) (fst b) with
  | Some z => Z.leb (z + Z.of_nat (snd a) + Z.of_nat k) (Z.of_nat (snd b))
  | None => false
  end.

Definition incons_tab (E : list edge) : bool :=
  existsb (fun u => match dist_tab E (fuel E) u u with Some z => Z.ltb z 0 | None => false end) (enodes E).

(** Batch 3's [entails_k], with the tabulated rounds. *)
Definition entails_t (C : list cstr) (k : nat) (e1 e2 : lvl) : bool :=
  let E := gedges C (map fst (lnf e1 ++ lnf e2)) in
  incons_tab E || forallb (fun a => existsb (fun b => aentails_tab E k a b) (lnf e2)) (lnf e1).

Theorem entails_t_sound C k e1 e2 : entails_t C k e1 e2 = true ->
  forall s, csat s C -> leval s e1 + k <= leval s e2.
Proof.
  unfold entails_t; set (E := gedges _ _); intros H s Hs.
  pose proof (gedges_valid s C (map fst (lnf e1 ++ lnf e2)) Hs) as HE; fold E in HE.
  apply orb_true_iff in H as [H | H].
  - exfalso; apply existsb_exists in H as (u & _ & Hu).
    destruct (dist_tab E (fuel E) u u) as [z |] eqn:Ez; [| discriminate].
    apply Z.ltb_lt in Hu; pose proof (dist_tab_sound _ _ (fuel E) u HE u z Ez); lia.
  - destruct (lnf_attained s e1) as (a & Ha & Ea).
    rewrite forallb_forall in H; specialize (H a Ha).
    apply existsb_exists in H as (b & Hb & Hab); pose proof (lnf_le s _ _ Hb).
    unfold aentails_tab in Hab; destruct (dist_tab E (fuel E) (fst a) (fst b)) as [z |] eqn:Ez; [| discriminate].
    apply Z.leb_le in Hab; pose proof (dist_tab_sound _ _ (fuel E) _ HE _ z Ez).
    unfold aval in *; lia.
Qed.

(** * A maximum on the right of a constraint, by cases on the atom attaining it *)

Definition alvl (a : atom) : lvl :=
  match fst a with None => LNum (snd a) | Some x => Nat.iter (snd a) LSucc (LVar x) end.

Lemma leval_alvl s a : leval s (alvl a) = aval s a.
Proof.
  destruct a as [[x|] k]; unfold alvl, aval; cbn [fst snd nval]; [|cbn; lia].
  induction k as [|k IH]; [cbn; lia | rewrite Nat.iter_succ; cbn [leval]; rewrite IH; lia].
Qed.

(** Constraints as inequalities [e1 ≤ e2]. *)
Definition cles (c : cstr) : list (lvl * lvl) :=
  match c with
  | CLt e1 e2 => cons (LSucc e1, e2) nil
  | CLe e1 e2 => cons (e1, e2) nil
  | CEq e1 e2 => cons (e1, e2) (cons (e2, e1) nil)
  end.

Definition psat (s : nat -> nat) (P : list (lvl * lvl)) : Prop :=
  forall q, In q P -> leval s (fst q) <= leval s (snd q).

Lemma cles_sat s C : csat s C -> psat s (flat_map cles C).
Proof.
  intros H q Hq; apply in_flat_map in Hq as (c & Hc & Hq); specialize (H c Hc).
  destruct c; cbn in H, Hq; repeat destruct Hq as [<- | Hq]; cbn; try lia; contradiction.
Qed.

(** One branch per choice, for each inequality, of the atom of its right side
    that attains the maximum: the left side is below that atom, and so is every
    other atom of the right side. *)
Definition branch1 (p : lvl * lvl) (a : atom) : list (lvl * lvl) :=
  cons (fst p, alvl a) (map (fun b => (alvl b, alvl a)) (lnf (snd p))).

Definition branches (P : list (lvl * lvl)) : list (list (lvl * lvl)) :=
  fold_right (fun p Bs => flat_map (fun a => map (fun B => branch1 p a ++ B) Bs) (lnf (snd p))) (cons nil nil) P.

Lemma branches_cover s P : psat s P -> exists B, In B (branches P) /\ psat s B.
Proof.
  induction P as [|p P IH]; intros H.
  { exists nil; split; [left; reflexivity | intros q []]. }
  destruct IH as (B & HB & HsB); [intros q Hq; apply H; right; exact Hq |].
  destruct (lnf_attained s (snd p)) as (a & Ha & Hav).
  exists (branch1 p a ++ B); split.
  - apply in_flat_map; exists a; split; [exact Ha | apply in_map; exact HB].
  - intros q Hq; apply in_app_or in Hq as [Hq | Hq]; [| exact (HsB q Hq)].
    pose proof (H p (or_introl eq_refl)) as Hp.
    destruct Hq as [<- | Hq]; cbn [fst snd]; rewrite ?leval_alvl; [lia |].
    apply in_map_iff in Hq as (b & <- & Hb); cbn [fst snd]; rewrite !leval_alvl.
    pose proof (lnf_le s _ _ Hb); lia.
Qed.

Definition pcstr (B : list (lvl * lvl)) : list cstr := map (fun q => CLe (fst q) (snd q)) B.

Definition entails_split (C : list cstr) (k : nat) (e1 e2 : lvl) : bool :=
  forallb (fun B => entails_t (pcstr B) k e1 e2) (branches (flat_map cles C)).

Theorem entails_split_sound C k e1 e2 : entails_split C k e1 e2 = true ->
  forall s, csat s C -> leval s e1 + k <= leval s e2.
Proof.
  intros H s Hs; destruct (branches_cover s _ (cles_sat s C Hs)) as (B & HB & HsB).
  unfold entails_split in H; rewrite forallb_forall in H.
  refine (entails_t_sound _ _ _ _ (H B HB) s _).
  intros c Hc; apply in_map_iff in Hc as (q & <- & Hq); exact (HsB q Hq).
Qed.

(** * Examples, by [vm_compute] *)

Definition u := LVar 0.
Definition v := LVar 1.
Definition w := LVar 2.
Definition x := LVar 3.

(** Batch 3's refusal, accepted. *)
Example entails_max_right_split : entails_split (cons (CLe u (LMax v w)) nil) 0 u (LMax v w) = true.
Proof. vm_compute; reflexivity. Qed.

(** An entailment that needs the cases: [u ≤ max(v, w)], [v ≤ x] and [w ≤ x]
    give [u ≤ x], which batch 3's decision refuses. *)
Definition Cmax : list cstr := cons (CLe u (LMax v w)) (cons (CLe v x) (cons (CLe w x) nil)).

Example entails_cases_split : entails_split Cmax 0 u x = true.
Proof. vm_compute; reflexivity. Qed.

Example entails_cases_refused : entails_t Cmax 0 u x = false.
Proof. vm_compute; reflexivity. Qed.
```
