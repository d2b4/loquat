# Pitfalls

Dated lines for traps met while writing proofs or running tools, so
that a later session avoids them. They are grouped by tool or subject.
A pitfall goes here, not in [backlog.md](backlog.md), which holds only
open work, defects in the repository's scripts still to fix among it
(owner decisions of 2026-10-21 and 2026-10-23); decisions go in
[decisions.md](decisions.md). A pitfall that holds for the whole
repository also goes into its standards.

## Rocq tactics

- 2026-11-05, in C4's `NbeAbsEquiv.v`. NbePerExt.v's `reg` does not
  fail on a goal it cannot finish: `cereg (fun k => F (S k))`, the
  environment a renaming by `S` reads (`cclo_sim_ren_r`), matches none
  of its lemmas, so `[reg | reg | ...]` leaves it open and the error
  comes later, as "This proof is focused, but cannot be unfocused this
  way" at the closing brace. NbeAbsKripke.v's `regd` applies
  `cereg_drop` first.
- 2026-11-05, in C4's `NbeKanRightRead.v`. A statement of the form
  `let D := dcomp dvar delta in ...` puts `D` in the context as a
  local definition after `intros`, and `rewrite` with a lemma stated on
  `dcomp sigma delta` (`faces_subst`, `el_dim`) then finds no subterm,
  since keyed matching does not unfold `D`: `unfold D in H` (or in the
  goal) before such a rewrite; `exact` and `apply` still see through it.
- 2026-11-05, in C4's `NbePerLower.v`. `ltac:(reg)` (NbePerExt.v's
  regularity tactic) given as an argument before the argument that
  fixes its environment meets the goal `cereg ?ρ`, which its
  `apply cereg_ren` and `apply cereg_shift` refine without end: the
  compile ran out of memory. Give such arguments as terms
  (`cereg_code _ _ (creg_eval _ _ _ G)`), or order the lemma so the
  derivation comes first. Likewise `eauto` over a context of
  derivations of `teq` searched past every limit; name the hypothesis,
  or bound the search (`eapply H; eauto 1`).
- 2026-11-05, in C4's `teq_` laws. A new relation binder on a
  constructor (`teq_glue`'s `RE`, placed after `R`) makes
  `apply (teq_glue _ … RB0 RB RT RT2)` fail with "Unable to find an
  instance for the variable RE": pass it (`… RT2 _ RE`). `inversion …
  as [… RB0 RB RT RT2 ? …]` and named `induction 1 as [… RT2 R Ha …]`
  patterns need a slot for it. Two premises appended last, one a
  derivation, add three names to an induction case (the premise, its
  hypothesis, the other premise), so the names of an `inversion` made
  inside the case shift by three from the first name after the case's
  own.
- 2026-11-05, in C4's `NbePerLower.v`. `induction 1` on `teq_` names a
  premise under no binder `IHteq_` (numbered, `IHteq_1`, when there
  are several) and places it after the `H`s, so the `H`s of a
  constructor with such a premise shift from those of `teq_pi`. List
  the names with `all: (idtac "--"; try (match reverse goal with H : _
  |- _ => idtac H; fail end))` in a scratch copy. `intros D; induction
  D` names them otherwise again; `unfold teq at 1; induction 1` keeps
  them.

- 2026-11-04, in C4's `NbeKanUFun.v`. A premise `Semantics.sat _ cbot`
  is an equation of two distinct dimensions, not `False`: `match F
  with end` fails ("Non exhaustive pattern-matching"); discharge
  `ckan_at`'s tube premises at a coercion (`coe` is `com` at `cbot`)
  with `ltac:(intros ? ? F; discriminate F)`.
- 2026-11-04, in `LibLogRel/ValidityIntroPi.v`. `rewrite <- (U_subst σ)`
  fails to infer the class's other formers (`Nat`, `Zero`, ...) from
  `U` alone; name the instance, `U_subst (BaseFormerLaws := BLaws) σ`.
  And `tea` is `try eassumption`, so a typing premise it leaves stays a
  goal: list the goals with `all: match goal with |- ?g => idtac g
  end; fail` in a dune build rather than an MCP state, whose output
  prints the whole section context for every goal.

- 2026-11-04, in `LibLogRel/ValidityIntroVar.v`. `rewrite wk1_ren_on in
  h` found no subterm in a hypothesis from `wk1ValidTm`, though the
  printed term was `(Rel n)⟨wk1 d⟩`: the hypothesis reaches the
  renaming through another instance path. Rewrite the goal instead,
  `replace (Rel (S n)) with (Rel n)⟨@wk1 _ _ _ Γ d⟩ by (...)`, and let
  unification close the difference by conversion.

- 2026-11-04, in D2's and D2-W's `Validity/Introductions/Empty.v` and
  `Nat.v`. Once `UValid` is `LibLogRel`'s, its reducibility at a
  substitution is built at `U[σ]` through `U_subst`, so a row's
  `eapply emptyTermRed`, stated at `LRU_ (redUOneCtx wfΔ)`, no longer
  unifies with it; relate the two by `eapply irrLREq; [reflexivity |
  exact (emptyTermRed wfΔ)]`, giving `wfΔ`, which nothing else fixes.

- 2026-11-04, in `LibLogRel/LogRelWeakening.v` and
  `LogRelWeakeningLemmas.v`. A class field applied with `@` and every
  argument (`@U_ren term U Nat Zero Succ Empty RenT BLaws ρ`) breaks
  when the class gains a parameter (`BaseFormerLaws`'s `SubstT`); grep
  for `@<field>` across `theories/` when extending a class, and write
  `_` for the new argument.

- 2026-11-04, in `LibLogRel/ValidityProperties.v` and
  `ValidityEscape.v`. Generic over the terms, `rewrite ren_as_subst`
  finds no `t⟨ρ⟩` when ρ is a well-formed weakening (`Γ ≤ Δ`), whose
  renaming goes through the instance `Ren1_well_wk`; reach it by
  conversion, `transitivity (t[ρ >> ids]); [exact (ren_as_subst _ _)|]`,
  or under a context by `f_equal`. `eapply var0` on a goal
  `[Γ ,, A ||-<l> ids var_zero : _ | _]` leaves its instances shelved
  and unsolvable, since unifying `Rel 0` with `ids var_zero` fixes no
  former; `rewrite <- (Rel_ids (Rel := Rel) var_zero)` first. And
  `rewrite up_subst_fun_eq` fails, its law being pointwise: rewrite
  `(up_subst_fun_eq (SubstFunctionLaws := FLaws) _ _)` at a variable.

- 2026-11-02, in D4's and D5's `AxiomsTyping.v`. `apply (ty_var0 (A
  := U l))`, once `ty_var0` is `LibLogRel.SigIdGenericDerived`'s, whose
  conclusion `[Γ ,, A |- Rel 0 : A⟨↑⟩]` names the variable and the
  judgment through instance resolution, fails on a goal `[Γ ,, U l |-
  tRel 0 : U ?l]` left by `eapply wft_el`: "Unable to unify ?Typing0 …
  (U l)⟨↑⟩ (?Rel 0)". `refine (ty_var0 (A := U l) _)` resolves the
  instances first and succeeds.
- 2026-11-02, in D3's and D5's `LogicalRelation/NeutralParam.v`.
  `apply convtm_eta`, a field of a `LibLogRel` class whose conclusion
  names Π through instance resolution, fails on a goal whose type is
  `outTy … tProd Γ A` with "Unable to unify ?Prod with @outTy …": Rocq
  tries to take the unfolding function for the former. Give the former,
  `apply (convtm_eta (Prod := tProd))`, and likewise `(Sig := tSig)`.
- 2026-11-04, in D2's and D2-W's `Validity/Introductions/Id.v`.
  `eapply IdRed`, a `LibLogRel` lemma whose conclusion names `Id A t u`
  through instance resolution, fails on a goal `(tId A x y)[σ] ≅ …`
  with "Unable to unify @subst1 … with tId", where the rows' own lemma
  unified by computing the substitution. Give the former, `eapply (IdRed
  (Id := tId))`, or `cbn` first.
- 2026-11-04, in `LibLogRel/LogRelIntroId.v`. In a section whose
  context names the universe instance `U : HasU term`, a statement
  `[LogRel l | Γ ||- U ≅ U]` reads `U` as that variable, so Rocq takes
  `HasU term` for the terms and leaves evars such as `HasRel (HasU
  term)`. Write `(U : term) ≅ U`; after a colon, `: U]`, the expected
  type already fixes it.
- 2026-11-02, in D3's and D5's `GenericTypingBundle.v`. A field of a
  `LibLogRel` class whose conclusion names a term former found by
  instance resolution (`ty_app`, conclusion `[Γ |- App f a : …]`) must
  not be a `Hint Resolve` in `gen_typing`: the hint matches any
  application, and `GenericDerivedComp.v` of both systems ran past ten
  minutes. Register it under a pattern, `Hint Extern 2 [ _ |- tApp _ _
  : _ ] => simple eapply ty_app`, as D2's bundle does.
- 2026-11-02, in C2-Plain's `CheckerGlue.v` and `Checker.v`. In a
  decider ended by `Defined`, whose goal is a `sumbool` or `sumor`,
  `destruct` of a lemma's `exists` (`wf_glue_inv_any … as (f & g & -> &
  _)`) fails with "Incorrect elimination in the inductive type ex".
  Take the witness from a view in `Type` (`qeqv_view`) and use the
  `Prop` lemma only to refute the other branch. And `exact (by_mode _ _
  c (infer_untyped phi _ eq_refl))` fails, since `eq_refl` is checked
  before the goal fixes the term `_`: `apply by_mode, infer_untyped;
  reflexivity` works.
- 2026-11-01, in C4's `NbeElPrem.v`. `refine (lemma … ?_ ?_ …)` does
  not parse there ("[ident] expected after LEFTQMARK"), and `eapply`
  of the same term with `_` for the Prop arguments it cannot infer
  shelves them, so the next bullet reports "No more goals". Build the
  argument proofs inline (`seq_sym _ _ (seq_sim_cons _ _ _ _ …)`) and
  `exact` the whole term, or `apply` with them given.
- 2026-10-23, in C2's `Uniqueness.v`. `ltac:(eassumption)` as an
  argument runs when Rocq reaches it, before later arguments fix its
  evars, so with two hypotheses of the shape it may pick the wrong one;
  put the premise it fills last in the statement, after those that fix
  its terms. And `..` may appear only once in a list of goal
  selectors; repeat the tactic for each further range.
- 2026-10-23, in C2's `GluingPiSigma.v`. For the same reason, an
  `ltac:(...)` argument whose tactic is `repeat rewrite ?lemma` can
  loop on a goal of evars, each rewrite instantiating them further,
  until the memory cap kills the build. Give such side conditions as a
  lemma applied to holes (`shape_skel_os1 _ _ _ _`), which unifies
  once, or close them after a `refine` that fixes the evars.
- 2026-10-31, in C4's `NbePerSim.v`. The same holds of a tactic of
  `repeat first [apply ...]` such as `reg` (`NbePerExt.v`): as
  `ltac:(reg)` at an argument whose type is still `creg ?c`, each
  `apply creg_ren`, `creg_shift`, ... instantiates the evar further,
  and the build grows until the memory cap stops it. Give the
  computations explicitly, or call `reg` as a tactic after `apply`.
  C4's `cregs` (`NbeKanFill.v`), on `cereg ?rho`, loops the same way
  (2026-11-01, `NbeKanSigma.v`). The evar need not show: in
  `cereg_mono _ ltac:(reg)`, or in a `refine (lemma _ ... ltac:(reg))`
  whose `_` only the goal fixes, the arguments are elaborated before
  the result meets the expected type, so `reg` still sees `cereg ?rho`
  (2026-11-01, C4's `NbeAbsSlots.v` and `NbeElPoints.v`); name the
  fact with `assert (G : cereg ...) by reg` first.
- 2026-11-01, in C4's `NbeKanPiLaws.v`. C4's `cregs` (`NbeKanFill.v`)
  applies only `cereg_shift`, where C3's also applies `cereg_ren` and
  `cereg_ccons`, so a C3 proof's `by cregs` at a renamed or extended
  environment fails in C4 with "Proof is not complete"; use `reg`
  (`NbePerExt.v`) on such concrete goals.
- 2026-10-23, in C2's `Gluing.v`. `cbn` and `simpl` unfold
  `decide [] c` inside a definition's `if`, so a later
  `destruct (decide [] c)` or `rewrite` of it no longer matches; write
  `cbn [f]` for the definition `f` alone.
- 2026-10-21, in C1c's `Fuel.v`. `erewrite (L _ _ E)` whose
  placeholders are proofs leaves them shelved, and the bullets after
  it then miscount; write `unshelve erewrite`, whose shelved goals
  come first. And `apply L, H` fails when `L`'s premise is a
  definition that unfolds to a `forall` (`seq`, `env_le`): Rocq tries
  to unify `H`'s conclusion with the unfolded body; write
  `apply L; exact H`.
- 2026-10-21, in C1c's `EvalSimilar.v` and `Computations.v`. `simpl`
  unfolds a relation defined by `Fixpoint` on its first reading
  (`rsim`, `rle`) once that reading is a constructor, so
  `apply rsim_refl` then fails on the equation left; a local
  `first [apply rsim_refl | reflexivity]` covers both. In
  `t1; t2; [a | b]` the selector counts every goal that `t1; t2`
  leaves, not those of `t2` on one goal; parenthesize `(t2; [a | b])`.
  And `ltac:(lia)` as an argument runs before the placeholders around
  it are unified, so give the bound it proves explicitly.
- 2026-10-21, in C1c's `NbePer.v`. `apply H, P` where `H` concludes a
  conjunction (as `claws`, an iff and two laws) tries each conjunct in
  turn and may take one whose conclusion unifies but whose premise is
  not `P`; the error then names the later step. Name the conjunct:
  `apply (proj1 (H x)), P`.
- 2026-10-21, in C1c's `NbeSemForm.v`. `apply IH` fails to unify a
  goal `cenv_per Γ δ (ctl (cenv_shift τ ρ)) …` with the conclusion
  `cenv_per Γ δ (cenv_shift τ (ctl ρ)) …`, though the two are
  convertible through the `Fixpoint`; `exact (IH _ _ G H)` succeeds.
- 2026-10-21, in C1c's `NbeSemIfStage.v`. `repeat split` on a goal
  with `cereg` conjuncts splits them down to `cmono` goals; split
  explicitly.

- 2026-10-21, in NumFuzz's `Bounds.v`. Importing `Qcanon` opens
  `Qc_scope`, so `x < n` on naturals and literals such as `2` in a
  rational expression are read in `Qc`; open `nat_scope` for the
  natural-number part and write rational expressions as `(...)%Q`.
  `lra` and `nra` do not see through `Qc`: unfold `Qcle` and `Qclt`,
  rewrite `this (x + y)` and `this (x * y)` by `Qred_correct`, and
  name a quotient with its product as a hypothesis, since `nra` treats
  `/ x` as an atom (the `to_q` tactic there does this).
- 2026-10-21, in NumFuzz's `BoundedTypes.v`. A `Fixpoint` over two
  inductive arguments whose body matches on the second picks the first
  as its structural argument when both are guarded, and then a branch
  that ignores the first (`bin T (bexact A)`) does not reduce, so
  `apply` and `exact` of its unfolding fail. Give `{struct B}`, and
  check the choice with `Print`.
- 2026-10-21. `destruct (dec _ _)` does not find the arguments in the
  goal; match `context [dec ?a ?b]` and destruct that.
- 2026-10-21, in C1c's `NbeKanPath.v`. A `refine` term with many
  placeholders and an argument `ltac:(cregs)` (or any `ltac:` that
  searches) can loop in elaboration until the build is killed for
  memory; prove the side facts first with `assert ... by cregs` and
  pass their names, and refine with placeholders for the goals that
  remain.
- 2026-10-21, in C1c's `NbeKanPath.v`. `apply (L _ ...) in H` with
  `L` an iff whose two sides differ only by a type transform
  (`cper_swap`: `ty_dsubst dswap Y` against `Y`) may match `H` with
  the other side, taking `Y` to be `H`'s type, and rewrite in the
  wrong direction; give `Y` explicitly.
- 2026-10-22, in C2's `ModelPer.v`. `IH _ ltac:(size_le)`, with the
  type left to unification, runs `lia` on an evar and does not
  terminate; name the type, `IH (ty_dsubst sigma A) ltac:(size_le)`.
- 2026-10-22, in C2's `ComGlueTyping.v`. In a `rewrite <- (lemma a)`
  whose right side is the variable `a`, every `a` in the goal is
  rewritten; state the instance with `pose proof` instead
  (`entails_all_shift`, now in C1a's `NormalEquiv.v`).
- 2026-10-22, in C4's `is_equiv_subst1`. `rewrite <- !L` with an
  `L : f x = g (f' x)` whose left side `f x` names a definition that
  also unfolds inside `g (f' x)` (`is_equiv` appears on both sides)
  rewrites forever, and the compile hangs rather than failing; rewrite
  once per instance, naming its arguments.

- 2026-10-23, in `LibCert`'s `PropDeciders.v`. A record with
  parameters `{ctx ty tm : Type}` and a parameter whose type applies a
  template-polymorphic record to them (`ConvTyIn WfTy -> Prop`) has
  `ctx` and `ty` minimized to `Prop`, even with
  `#[universes(template=no)]` or explicit `@` arguments; a later use at
  a type in `Type` fails with "cannot ensure that Type is a subtype of
  Prop". Keep such a record out of the parameters: take the predicate
  on its components (`ctx -> ty -> ty -> Prop`) and apply it in the
  field.
- 2026-10-23, in `Certificates/DecGlue.v`. The cubical certificates'
  `decide` fields (C1c's, C2's) do not reduce to a boolean under
  `vm_compute` on a closed input: the checkers match on conjunctions
  that opaque lemmas return (C2's `CheckerCases.whd_ok`), and C1c's
  output runs to millions of characters. Test a certificate's
  correctness, not its computation.
- 2026-10-23, in C3's `NbeS1indStuckSrc.v`. Inside a section, a
  hypothesis that a `Let` (here `PS := s1v_parts_stuck ... PX ...`)
  mentions cannot be destructed ("This variable is used in
  conclusion"): `pose proof PX as P0; destruct P0` instead. And a
  named argument (`(c' := ...)`) fails with "Wrong argument name" when
  the lemma's binder is named differently from what `Check` prints for
  a product; pass the argument by position.

- 2026-10-24, in C3's Dec part (d4c3e4b2). `pose proof (proj1 P)` of
  a `csub_per` at a context `A :: Gamma` gives the tail with its type
  the unfolded fixpoint, and a later `apply L in H` with `L` about
  `csub_per` fails to unify. State the tail's type:
  `assert (H : csub_per Gamma ...) by exact (proj1 P)`. In a file
  without `From Stdlib Require Import List`, `_ :: _` in a tactic
  fails with "Unknown interpretation", though goals print it.

- 2026-10-31, writing C3's `NbeSemFill.v`. `DimStability.v`'s
  `dnorm` rewrites every hypothesis as well as the goal: premises
  brought in before it, already in the form a rule asks
  (`cshift_ctx (map (csubst zeta) phi)`), come out in the normal form
  (`map (csubst (dup zeta)) (cshift_ctx phi)`), and `refine (rule ...
  K ...)` then fails to unify. Run `dnorm` on the goal first, then
  bring the premises in. A rule that asks the first form of a premise
  `dnorm` has normalised (`csem_s1ind`'s branch at `loop`, in
  `NbeSemS1indRhs.v`) takes it after `rewrite <- cshift_ctx_dsubst,
  <- dshift_ctx_dsubst in H`, run after `dnorm`, since `dnorm` undoes
  it (2026-10-31).

- 2026-10-31, writing C3's `NfOfInv.v`. A definition by a match with
  a nested pattern on a constructor's argument (`| com TS1 ... => P |
  _ => Q`) does not reduce after `destruct` of the term alone: the
  `com` case keeps `match t with TS1 => P | _ => Q end` on its type
  argument `t`. Destruct that argument as well (`match goal with T :
  ty |- _ => destruct T end`), and state a head predicate that the
  inversion reads (`ne_head`) with the same nested pattern, so that
  the cases it excludes are contradictions.

- 2026-10-31, in C3's `GluingS1indFill.v`. `apply L with (x := _)`
  on a goal `glued s Δ T u v` unfolds `glued` and `rglued` before
  unifying and fails; give `L` all its arguments with `refine`. And a
  `destruct n` inside an `ltac:(...)` argument destructs the `n` of the
  whole goal, so case on the fuel in a separate `assert`.

- 2026-10-31, in C3's Dec part (d6d4b3d2b). In
  `refine (rglued_conv _ _ ... HE)`, discharging the shape goals with
  `rewrite` instantiated the shape argument to the rewritten type's
  shape, and the remaining goal no longer unified. Give the shapes
  explicitly (`rglued_conv (shape_of C) (shape_of C) ...`).

- 2026-10-31: in C4's `teq_`, the parameters `l` and `U` count among
  a constructor's explicit arguments, so `apply (teq_glue _ … RB0 …)`
  needs fourteen underscores before the relations, not twelve; a wrong
  count fails with a type error that prints the whole context.
- 2026-10-31: in an induction on C4's `teq_` that must rebuild the
  current derivation (as `teq_fold_r` in `NbePerTrans.v` does), keep a
  copy first (`pose proof K as K'; revert K'; induction K`) and
  rebuild with `exact K'`: `econstructor; eassumption` does not
  rebuild the Π, Σ, path and Glue cases.
- 2026-10-31: C4's `mono` tactic (`NbePerIrrel.v`) is a `repeat` over
  `apply cenv_mono_ren`, `cenv_mono_shift` and the like, so on a goal
  `cenv_mono ?e` whose environment is still an evar it never stops and
  grows until a memory cap kills it (status 137). This happens to
  `ltac:(mono)` placed before the argument that fixes the environment,
  as in `teq_irrel_x … ltac:(mono) ltac:(mono) ltac:(mono) D D'`: take
  the derivations first (`fun h1 h2 h3 => teq_irrel_x … h1 h2 h3 D D'`,
  then `specialize`), or `refine` with `_` and run `mono` after.

- 2026-10-31, in C4's `NbePerShift.v`. `induction D` on `teq_` names
  a constructor's premise that is itself a `teq_` derivation `D`, with
  its hypothesis `IHD`, and only the premises under a quantifier `H`,
  `H0` and so on, so names copied from a case with no such premise
  (from Π to Σ) are off by one; read the case's names with the MCP
  before writing its script.

- 2026-11-01, in C4's `NbeGluePath.v`. A lemma stated at an endpoint
  chosen by a boolean (`ceval (tend b a0 a1) rho delta`) cannot infer
  the endpoint it does not choose from a premise at the one it does:
  `tend false a0 a1` reduces to `a0`, so `a1` is left an evar, and the
  application fails with "Cannot infer this placeholder of type tm".
  Give the endpoints explicitly (`cend false A a0 a1 rho delta …`).
- 2026-11-01, in C4's `NbeSemUnglue.v`. A section lemma takes as
  parameters only the section variables and hypotheses its statement
  or proof uses, so its positional arguments outside the section skip
  the others: NbeSemGlueTy.v's `csem_glue_stage` does not use `B'`,
  `lB` or `HB`, and a call passing them fails with a type error at the
  next argument. Read its arity with `About` before applying it
  positionally, or name the arguments.
- 2026-11-01, in C4's `NbeSemGlue.v`. Re-packing a destructed `cper`
  as `ex_intro _ l (ex_intro _ R (conj D H))` leaves the predicates of
  the `ex_intro`s to infer, and `pose proof` of it fails with "Cannot
  infer this placeholder of type crel -> Prop". Keep the hypothesis
  and destruct a copy: `pose proof P as (l & R & D & _)`.
- 2026-11-01, in C4's `NbeKanWglue.v`. `apply (L ...) in H` with an
  iff `L` whose two sides both unify with `H`'s type may take the
  backward direction: with C4's `cper_dshift B E D r c c'`, which
  reads `cper (ty_dshift B) … <-> cper B …`, a hypothesis at
  `ty_dshift (ty_ren S B)` became one at `ty_dshift (ty_dshift …)`,
  and a dimension left as `_` could not be inferred. Name the
  direction and the type: `apply (proj1 (cper_dshift (ty_ren S B) _ D
  r c c' G)) in H`.
- 2026-11-01, in C2-Plain's `GluingReifyTy.v`. After `destruct (rbsys
  _ _) as [f0 |] eqn:Ef` on a hypothesis holding two `rbsys` terms, a
  second `destruct (rbsys _ _) eqn:Eg` matched the first again (now
  `Ef`'s left side), leaving `Ef : Some g0 = Some f0` and the second
  `rbsys` untouched, so the `None` branch's `discriminate` failed with
  "No primitive equality found". Give each pattern its distinguishing
  head: `destruct (rbsys (fun p => readback_open n A1 B' f' _ _) _)`.
- 2026-11-01, in C3's `GluingComAtGlue.v`. `refine (glued_tm_eq _ _ _ _
  _ _ _ (glued_conv _ _ _ _ _ _ _ _ _ _ E) …)`, leaving `glued_conv`'s
  glued premise as a hole, leaves its source shape an evar, so the
  shape side goals that `refine` returns name `?s` and `assumption`
  finds nothing. Give the shape (`glued_conv (SGlue c0 s1 s2) _ …`),
  and solve shape side conditions after the `refine`, not as
  `ltac:(rewrite …)` arguments (the 2026-10-21 entry above).
- 2026-11-02, in C4-SNe's `NormalForms.v`. `repeat constructor` on a
  goal `nf (cbool 0)` takes the first constructor that unifies,
  `nf_ne`, whose premise `ne (cbool 0)` has no proof, and does not
  backtrack: an inductive with a catch-all constructor (any neutral is
  normal) needs the constructor named, `apply nf_cbool`.
- 2026-11-02, in C4-SNe's `ModelRules.v`. `simpl` unfolds `rif (RNf b)
  …` into a `match b`, after which a rewrite by `rif_ne` finds no
  `rif`: rewrite before `simpl`, or keep `simpl` to the goals whose
  scrutinee is a constant.
- 2026-11-02, in the rows' files taken from `LibCubical`. The body of
  a `Local Notation gen x := (x …)` is resolved where the notation is
  declared, so every row lemma it passes to the library must come
  before it: a row lemma declared below the notation fails as "not
  found". Put such lemmas first, then the notation, then the
  statements it proves.
- 2026-11-02, in C2's `WeakGlueTyping.v`. A binder named `x` inside
  the body of `Local Notation gen x := (x …)`, as in `(fun psi Gamma B
  x y u H _ => …)`, is the notation's variable: the library lemma
  passed as `x` lands in the binder, and the use fails as "Unknown
  constructor". Name the body's binders anything but `x`.
- 2026-11-02, in `LibCubical/ComGlueTyping.v`. A row's `inc` (`intros
  ? ?; simpl in *; tauto`) closes inclusions between contexts named by
  `set`, since `simpl` computes the row's `cshift_ctx` through them;
  in a library, where `cshift_ctx` is a variable rewritten by
  `cshift_ctx_cons`, the rewrite does not see through the `set` name
  and `tauto` fails. A tactic cannot `unfold psi` either, since `Ltac`
  resolves the name where it is declared. Substitute the named contexts
  first: `repeat match goal with x := _ : list cof |- _ => subst x
  end`.
- 2026-11-02, in `LibCubical/OpenTypeEq.v`. A row proves `scons u tau
  (S n) = tau n` by computation, but in a library, where `scons` is a
  variable with the hypothesis `scons_S`, `apply scons_S` fails on the
  goal `scons (tau 0) (fun m => tau (S m)) (S n) = tau (S n)` with
  "Unable to unify S n with n": the hypothesis's right side `?tau ?n`
  matches `tau (S n)` first. Give the arguments: `exact (scons_S _ _
  n)`.
- 2026-11-02, in `LibCubical/OpenKanSigma.v`. A row folds both
  components of a family with `fold (ty_dsubst1 r' A) (ty_dsubst1 r' B)
  in H1, H2, H3`; in a library, where `ty_dsubst1` is a variable with
  the hypothesis `ty_dsubst1_def`, `rewrite <- !ty_dsubst1_def in H1,
  H2, H3` folds only `A`'s instance in `H2` and `H3` and leaves `B`'s,
  and the mismatch shows only where they are used. Fold each instance
  by name: `rewrite <- (ty_dsubst1_def r' A) in H1, H2, H3; rewrite <-
  (ty_dsubst1_def r' B) in H2, H3`.
- 2026-11-04, in `LibCubical/OpenKanGlue.v`. A row's `kan_ok` does
  not mention its `r'`, so a row's proof may apply a hypothesis at one
  `r'` and use it at another, by conversion; in a library, where
  `kan_ok` is a variable with the hypothesis `kan_ok_def`, that fails
  with "cannot unify". Restate it at the wanted dimension: `rewrite
  kan_ok_def, <- (kan_ok_def _ _ _ _ s) in H`.

- 2026-11-04, in `LibLogRel/SigIdGenericEta.v`. `rewrite Prod_ren`
  (a field of `LibLogRel.Syntax.PiLaws`, over a renaming `nat -> nat`)
  finds no subterm in `(Prod A B)⟨ρ⟩` when `ρ : Δ ≤ Γ` is a well-formed
  weakening, whose renaming goes through the instance `Ren1_well_wk`,
  though the two are convertible. State the equation at the weakening
  and prove it by conversion, `assert (E : (Prod A B)⟨ρ⟩ = Prod A⟨ρ⟩
  B⟨wk_up A ρ⟩) by exact (Prod_ren _ _ _)`, then rewrite with `E`. In a
  library file, `ρ >> ids` with `ρ : Δ ≤ Γ` needs the coercion of
  `LibLogRel.Syntax.RawWeakening`, which importing `WellWeakening` alone
  does not bring.
- 2026-11-04, in `LibLogRel/SigIdGenericComp.v`. `eapply convtm_exp
  with (t' := t) (u' := t')` fails with "No such bound variable t'":
  the names are implicit arguments of a class field, so give them as
  `eapply (convtm_exp (t' := t) (u' := t'))`.
- 2026-11-04, in `LibLogRel/LogRelWeakeningLemmas.v`. A section
  variable `{whnf : term -> Type}` adds its universe to every
  definition of the polymorphic section, used or not, so `wkStmt@{i j
  k l}` became `wkStmt@{u u0 u1 i j k l}` and a later file's
  `wkStmt@{h i j k}` failed with "Universe instance length". Define
  what is written with explicit universes in a section of its own whose
  variables live in `Set`.
- 2026-11-04, in the same file. Over generic terms `(Pair A B a b)⟨ρ⟩`
  does not compute, so `econstructor` on `isLRPair _ (Pair ..)⟨ρ⟩`
  silently picks the neutral constructor and the next step fails far
  away; `rewrite <-?wk_pair` first, as for `wk_lam` and `wk_refl`.
  `change U with U⟨ρ⟩` fails for the same reason: rewrite with the
  field of `BaseFormerLaws`, stated at a weakening `ρ : Δ ≤ Γ` so that
  it matches the goal's renaming instance.
- 2026-11-04, in D2's `LogicalRelation/WeakeningLemmas.v`. A row file
  that restates a library lemma by `exact` must import the row's files
  that export the instances the library section takes (`WhTypeLaws`,
  `TypeHeadLaws`, ...), not only `LogicalRelation`; otherwise every
  instance is reported missing at once.
- 2026-11-04, in `LibLogRel/LogRelNeutral.v`. A library lemma whose
  conclusion names the variable `Rel 0` of `HasRel` is applied in the
  rows by `eapply` at goals whose variable is still `(tRel 0 .: σ) 0`:
  unification solves the instance as `?Rel := tRel 0 .: σ` and then
  fails at the other side ("Unable to unify ... σ' ... σ"). Restate
  such lemmas in the row at `tRel 0`, as D2's `LogicalRelation/
  Neutral.v` does for `var0` and `var0conv`. Likewise, the library's
  `URedTy`, `URedTm`, `PiRedTm` and `SigRedTm` take the universe,
  `isType`, `Lam` or `Pair` as plain implicit arguments, not instances:
  give them by name (`URedTm (term := term) (U := U) (isType := isType)`).
- 2026-11-04, in `LibLogRel/LogRelIntroPoly.v`. A section whose
  context lacks one class that a called library lemma takes
  (`ConvNeuProperties` for `instKripkeFam`) is reported as another,
  present instance not found ("Cannot infer the implicit parameter
  SILaws"); compare the class names of the two sections' contexts.
- 2026-11-04, in `LibLogRel/LogRelIntroEmpty.v`. At the relation of a
  reducible type let-bound in a section's `Context` (`RN := LREmpty_ _
  NN`), `urefl` shelves and `symmetry` fails to find `PER (LRPack.eqTm
  RN)`, though `apply perLRTm` proves it: add `#[local] Hint Extern 1
  (PER (LRPack.eqTm _)) => apply perLRTm : typeclass_instances.`
- 2026-11-04, in `LibLogRel/LogRelIntroSigma.v`. A row's `erewrite
  <-wk_id_ren_on` that turns `tSnd t` into `(tSnd t)⟨wk_id⟩` relies on
  renaming computing to `tSnd t⟨wk_id⟩`; over generic terms it does
  not, so rewrite under the former: `rewrite <-(wk_id_ren_on Δ t)`.
- 2026-11-04, in D2's `LogicalRelation/Introductions/SigmaPair.v`. An
  audit file prints a module's theorem after `Require`-ing another
  module that imported it (`Sigma.sndRed` through `SigmaPair`), so
  dropping that import from a row file breaks `audit/Dependent.v` only
  at `make verify`; grep the audit files for the module's name first.
- 2026-11-04, in `LibLogRel/LogRelIntroNat.v`. Naming a former's
  implicit argument alone, `NatPropEq (Nat := Nat) ...`, where `Nat :
  HasNat term`, makes Rocq take `term` to be `HasNat term`, and the
  statement fails with undefined evars for `Typing (HasNat term)`; give
  `(term := term)` too, as `LogRelTransitivity.v` does.
- 2026-11-04, in `LibLogRel/LogRelIntroNat.v`. A class field whose
  class parameter is a function, `elimSuccHypTy_eq P : elimSuccHypTy P
  = ...`, rewrites with the parameter an evar, so `rewrite` matches
  the first application in the goal (`subst1 n..`) and fails on
  unresolved instances; abbreviate the field at the section's function
  (`Local Definition ESeq := elimSuccHypTy_eq (elimSuccHypTy :=
  elimSuccHypTy)`). To rewrite it in hypotheses that depend on each
  other (`RPQs` and `Rhs`), `generalize RPQs Rhs; rewrite ESeq; intros`.
- 2026-11-04, in `LibLogRel/LogRelIntroNat.v`. `apply` with a combined
  scheme (`NatRedTmEq._NatRedEqInduction`) does not unify its product
  with a goal written with `×`, even given the motives; use `unshelve
  epose proof (h := scheme motives _ _ _ _)`, prove the premises, then
  `destruct h; split; assumption`, and `cbv beta` the premises first,
  since `intros` does not introduce under the motive's β-redex.
- 2026-11-04, in `LibLogRel/ValidityIntroLambda.v`. A substitution
  renamed by a well-formed weakening, `σ⟨ρ⟩ n`, is `Ren1_subst` inside
  `Ren1_well_wk`, and `ren1` reduces only on a constructor (`!_`), so
  neither `cbn` nor `rewrite ren_as_subst` reaches the term `σ n`
  under it; rewrite first with a lemma `(σ⟨ρ⟩ : nat -> term) n = ((σ
  n)⟨ρ⟩ : term)` proved by `reflexivity` (the casts fix the instance,
  which resolution cannot find without them).
- 2026-11-04, in `LibLogRel/ValidityIntroLambda.v`. In a goal `[R | Δ
  ||- t ≅ u : A]` whose `R` is an `eq_rect_r` of a reducibility by an
  equation of `A`, `rewrite !up_single_subst` rewrote one side and
  left the other, and `now` then failed; move the goal to an `R'` without the cast first, `eapply
  (irrLREq R'); [now rewrite eq|]`, then rewrite the terms.
- 2026-11-04, in `LibLogRel/ValidityIntroLambda.v`. A generic term
  former of `PiRedTm` and `isLRFun` (`Lam`) is not determined by their
  other arguments; write `PiRedTm (Lam := Lam)` in a statement, or
  elaboration fails on an unresolved `?Lam`. Injectivity of a generic
  former is `Prod_inj` of `TermFormerLaws`, where the rows used an
  injection pattern `[= e3 e4]`.
- 2026-11-04, in `LibLogRel/ValidityIntroEta.v`. Where a row's
  `(tApp f⟨ρ⟩ (tRel 0))[up_term_term σ]` computed to `tApp
  f⟨ρ⟩[up_term_term σ] (tRel 0)`, the generic `(App f⟨ρ⟩ (Rel
  0))[up_subst_fun σ]` does not, so the hypotheses `instValid` and
  `escape` produce keep the substitution outside; state helper lemmas
  with the term substituted whole and rewrite with `App_subst` and the
  variable's law only where a reduction needs the application form.
- 2026-11-04, in `LibLogRel/ValidityIntroEta.v`. After `eapply` of a
  lemma with a let-bound binder (`(ρ := @wk1 _ _ _ Γ F)`), the new goal
  holds `wk1 F` where the current lemma's own `ρ` is a local
  definition, so `rewrite` with an equation stated at `ρ` finds no
  subterm; `fold ρ` first.

- 2026-11-05, in C4's Norm part (n3d8h3c4b). `destruct a, b` on readings
  names the constructors' arguments `s`, `t`, `r`; a later `intros s`
  fails with "s is already used", and inside `first [...]` that shows
  only as "No applicable tactic". Use `intros ?` after such a `destruct`.
- 2026-11-05: an `apply (lemma R) with (b := ...)` fails with "No such
  bound variable b" when `R`'s instance ignores `b`: after instantiation
  the product no longer depends on it. Give it by position, with `refine`.
  And an `Example` with a binder its statement never uses fails with
  "Cannot infer the type of b".

- 2026-11-05, in C4's Norm part (n3d8h3c6c). `repeat split` on a goal
  ending in `csub_per Gamma ...` also splits the `csub_per`, a
  fixpoint on `Gamma`, once the context is a cons or the term is
  unfolded, and `assumption` then fails with "No such assumption". Give
  the conjunction as a term (`conj Hs (conj G (conj G E))`).

- 2026-11-05, in C4's Norm part (n4a2). When a goal or hypothesis holds
  two instances of one function, `destruct (rbsys _ _) eqn:E0` followed
  by a second `destruct (rbsys _ _) eqn:E2` matches the first instance
  again, inside the hypothesis `E0` the first one made, so the second
  instance stays, and a later `discriminate` fails with "No primitive
  equality found". `rewrite (rbsys_ext _ f)` likewise rewrites the first
  instance twice. Give the pattern under its binder:
  `destruct (rbsys (fun e => readback _ _ _ _ _) _) eqn:E2`.
- 2026-11-05: `t1; t2; split; [a | b]` dispatches `[a | b]` over every goal of the
  whole chain, so it fails with "expected 4 tactics" when `t1` leaves two goals; write
  `t1; t2; (split; [a | b])`. A goal selector is not the cause.
- 2026-11-05: `repeat split` goes through a transparent `forall .. <->` definition such as `gty_same`, and through `apply`-unfolded definitions, and destroys the goal; use nested `split; [assumption | ...]`.
- 2026-11-05: `first [ intros r; apply lemma | ... ]` can take the first branch on the wrong goal when `apply` unfolds a `forall`-valued definition, leaving evar goals of types such as `list ty`; use `exact (lemma _)` in such branches.

## Exports and shadowing

- 2026-11-05, splitting C2's and C3's `NormalForms.v`. A re-export keeps a
  moved declaration's short name but not its qualified one: files that wrote
  `NormalForms.ty_size` to get past a shadowing name stop building, with
  "reference not found", though every plain import still works. Before moving
  declarations out of a file, list what is named through it:
  `git grep -ohE '\bNormalForms\.[a-z_]+' -- theories audit scripts`, reading
  past the `.v` mentions in comments; a filter that drops lines containing `.v`
  drops every match, since each line starts with its path.
- 2026-11-05, drafting C4's `NbeFundS1.v` from a scratch copy of the
  changed `NbeFundMotive.v`. A scratch module `Scratch.NbeFundMotive`
  imported before a repository file that itself exports the repository's
  `NbeFundMotive` is shadowed by it: the error then shows the old
  definition's shape, here `cv_typing` one conjunct short. Once a draft
  imports anything that builds on the module changed, edit the module
  in `theories/` and build with dune instead.
- 2026-11-04, in C4's `NbeUnatStages.v`. A plan that uses a lemma in a
  file low in the import graph can meet a cycle: `NbeElUniv.v`
  imported `NbePerLeft.v`, which reaches `NbeUnatStages.v` through
  `NbeStat.v` and `NbeReflectU.v`, so `unat_glue` could not use
  `teq_el_univ` until `teq_releq`, its one use of `NbePerLeft.v`, moved
  to `NbePerTrans.v`. Before planning such a use, compute the target's
  import closure from the `Require` lines (a short script over
  `theories/<Dir>/*.v`), and move the few lemmas that close the cycle.

- 2026-11-04, in D2's and D2-W's `Validity/IrrelevancePER.v`. An
  instance of `LibLogRel` generic over the terms (`perValid`) is not
  found by resolution in a row, since its implicit non-class arguments
  (`isPosType`, `red`, `elimSuccHypTy`) are fixed by no goal; keep it
  `#[local]` in the library and declare the row's own, proved by the
  library's. An instance whose type names another (`iperValidTy`,
  whose `IPER` takes the `PER` of valid contexts) then fails against
  the library's unless the row's `perValid` ends with `Defined`, so
  that it unfolds to the library's.

- 2026-10-21, in NumFuzz's `BoundVectors.v`. `NumFuzz.Syntax` names term
  constructors `fst`, `snd`, `inl` and `inr`, which shadow the pair
  projections and sum injections of `Datatypes`; write
  `Datatypes.fst` where a pair is meant.

- 2026-10-21. A C1a file that C1b's or C1c's files export
  (`Instances.v`, `Unifiers.v`) must `Import`, not `Export`, C1a's
  `Stability`, `Decision` or `Semantics`, and be exported after the
  system's own modules: re-exported, C1a's `Entailment.E_refl` shadows
  the system's `E_refl`, and `Semantics.sat` the satisfaction of
  `Instances.sat`, and every later proof that names them breaks.

- 2026-10-31, in C3's `GluingS1Rules.v`. Importing `OpenInstances`
  brings `NormalForms.v`'s constructors `nf_base` and `nf_loop` (of
  `nf_tm`), which shadow `NfOf.v`'s of the same names (of `nf_of`);
  a gluing file that imports it writes `NfOf.nf_base`.

- 2026-10-31, in C4's `NbePerS1.v` and `NbePer.v`. C4's `Syntax.v`
  names its codes `cU`, `cbool`, `cs1`, `cpi`, `csigma`, `cpath`,
  `cglue` and `clift`, which are also the names of C3's completeness
  predicates `cbool` and `cs1`; C4 restates them as `cboolean` and
  `s1per`. Before restating a C3 name in C4, grep C4's `Syntax.v`
  for it.

- 2026-11-02, in D1's, D2's and D2-W's `DeclarativeInstance.v`. It
  re-exports the instances of `WeakDeclarativeInstance.v` one by one
  with `#[export] Existing Instance`; an instance added there for a new
  class is not seen by the files that import `DeclarativeInstance`
  until it gets its own line, and `gen_typing` then fails with "Proof
  search reached its limit". `Print Instances` on the class shows
  which instances are in scope.

- 2026-11-05, in C4's (`CartesianUniverses/`) model files. `ccanon` is
  already `FacesCanon.v`'s canonical cofibration, which C4's
  `Evaluation.v` uses; a definition of that name in C4's `NbePer.v`
  shadows it in every file below. Before naming a definition there,
  `grep -rnw <name> theories/CartesianInterval theories/CartesianUniverses`.

## Grep and tooling

- 2026-11-05, the rocq-search skill in C4. It loads every module
  with `Require`, not `Import`, so a `Search` pattern naming a short
  name (`Search comp_eq (comp_shift _ _)`) fails with "The reference
  comp_eq was not found"; `Locate` and `About` on qualified names
  work. To search by a pattern, open a preamble state with the MCP
  server's `rocq_start` (the system's imports) and run `rocq_query`
  from it, or qualify every name in the pattern.
- 2026-11-04, `make verify` after deleting lemmas from five rows. Its
  dune build exited 1 with only warnings printed, no error, while the
  map was being edited; `dune build` and `make verify` run again at
  once both exited 0. Edit no file in the repository while `make
  verify` runs, and when its build fails without an `Error:` line, run
  it once more before looking for a cause.
- 2026-11-01, writing C4's `NbeSemCodesGlue.v` from a Python script.
  In a Python string that is not raw, a backslash at the end of a line
  joins the lines, so Rocq's `/\` written last on a line loses its
  backslash and the statement fails to parse far from the cause (a
  `Prop` "expected to have type nat"). Write Rocq text with a quoted
  shell heredoc (`<<'EOF'`) or a raw Python string, and grep the file
  for a lone `/` before a run of spaces after a scripted edit.
- 2026-11-01, in C4. A C3 lemma restated for C4 may already be in
  C4 under its C3 name, in the file of the part that first needed it:
  `crb_glue_on` and `crb_el` were in `NbeReflectBool.v`. Run
  `python3 scripts/check_standards.py` (seconds) after writing a file,
  since it rejects a name declared in two files of one system, and
  `make verify` reaches it only after the full build; better, run
  `About` on each name with the rocq-search skill before writing it.
- 2026-11-01, restating C3's completeness-model files in C4. C3's
  `cper_ext` also moves the closure's environment and stage (it takes
  `ceenv` and `seq` arguments); C4's `cper_ext` (`NbeSubst.v`) changes
  only the computations, so a C3 call that passes `Ee` and
  `dcomp_assoc` becomes C4's `cper_eenv` (`NbeSemDsubst.v`) followed
  by `cper_ext`. The `cteq` argument (`TA`) that C3's `cper_sym`,
  `cper_trans`, `cper_refl` and gluing lemmas take is gone in C4; they
  take `cereg` of the environment instead.
- 2026-11-05, in C4's `NbeSemCom.v`. C3's `csub_per_shift`
  (`NbeSemMotive.v`), related substitutions at a shifted stage, is not
  in C4: its analogue `csem_shift` (`NbeSemDsubst.v`) also asks the
  context valid and the hypotheses satisfied, so a C3 helper that
  shifts substitutions takes those two premises, and `com_tube_rel`
  and `com_adj_rel` (`NbeSemComPrem.v`) take the context's validity,
  which `proj1 (proj1 H)` reads off any `csem_tm_eq` premise `H`.
- 2026-11-01, in C4's `NbeKanPathLaws.v`. A C3 name can also be in
  C4 with another statement: C3's `comp_eq_eval_shift` is C4's
  `comp_eq_shift_eval` (`NbeShiftLaws.v`), while C3's own
  `comp_eq_shift_eval` (a composite shift) is not in C4, so copying it
  under its name would shadow C4's. And C4's `cper_path_line` gives a
  path's lines only at later stages; C3's relation at a path type
  gives them at the stage itself, which C4's `cper_path_at`
  (`NbeKanPathLaws.v`) now does.
- 2026-11-01, in C4's `NbeKanLine.v`. C4's `ceenv_shift_ccons`
  (`NbeShiftLaws.v`) states its equation the other way round from
  C3's (`NbeNePair.v`), so a C3 call passes `ceenv_sym _ _` around it;
  and C4's `csub_per_kripke` asks `csctx` at the later stage, which
  C3's does not, so a C3 call at `dcomp dvar ...` needs `csctx_seq`
  (`NbeKanLine.v`) with `dcomp_id_l`.
- 2026-10-31, in C3. `Search has_ty ...` or `Search ... dshift_ctx`
  fails with "Abbreviation is not applied enough": C3's `has_ty` and
  `dshift_ctx` are abbreviations, which `Search` takes only applied.
  Search with a pattern in parentheses instead, as
  `Search (dctx (dup _) _).`, or by a lemma's name.
- 2026-10-23. A Bash command run in the background that itself ends
  in `&` (`(make verify > log; echo ...) &`) leaves the work orphaned:
  the task reports completion at once and the work was cut short,
  with no exit line in its log. Run the command itself in the
  background, without `&`.
- 2026-10-21. On this machine the shell's `grep` wraps ugrep, and
  `grep -rn NAME --include=*.v .` run from `theories/` missed three of
  six files using a lemma about to be deleted; the build found them.
  Before deleting or renaming a declaration, list its uses with
  `git grep -lw NAME -- theories audit`.
- 2026-11-05. `git ls-files ... | xargs command grep ... 2>/dev/null`
  searches nothing and looks like "no matches": `command` is a shell
  builtin, xargs cannot run it, and the redirect hides the error. A
  check that a name is unused passed vacuously this way. Use
  `git grep -lw NAME`, and try a search on a name known to occur before
  trusting its silence.
- 2026-10-21, in C1c's `NbeSemForm.v`. A lemma name already used in
  another file of the system (`sat_cbot`, in `ModelReduction.v`)
  fails `make verify`'s standards check; grep the system's directory
  before naming.

- 2026-10-23, writing C2's `NbeKanIcom.v`. A Rocq conjunction `/\`
  at the end of a line, written through an unquoted shell heredoc
  (`<<EOF`) or a Python string that is not raw, loses its backslash
  and the newline, so the file reads `/  (` and fails with "Unknown
  interpretation for notation _ / _"; quote the heredoc (`<<'EOF'`)
  and use raw strings (`r'''...'''`).

- 2026-10-21, a tool defect. Rendering a PDF page with the editor's
  file reader fails, since `pdftoppm` is not installed on this machine,
  and `pdftotext` is missing too; render pages with Python's
  `pypdfium2` (through `uv run --with pypdfium2`) until poppler is
  installed.

- 2026-10-23, in the review of section 7. A count of each name's
  uses finds a lemma used nowhere, but not one used only by such a
  lemma: C2's `ckv_trans` and `ckv_r` were the only users of the rest
  of `NbeValidSym.v`, so the whole file was dead. After removing an
  unused lemma, count again the uses of what it read.

- 2026-10-23, a tool defect, writing C3's `NbeS1indSub.v`. The MCP
  server's `rocq_check` splits its body into sentences at `..`, so a
  tactic such as `apply L; [assumption.. | exact G]` fails there with
  "']' expected" though it compiles; in a body sent to it, write
  `apply L; try assumption; exact G` instead. Its `rocq_start` also
  keeps the modules a session first loaded: after rebuilding one, start
  again with `force_restart`, or new lemmas in it are "not found".
- 2026-11-01, a tool defect, writing C4's `LiftOrder.v`. A changed
  definition is worse than a missing lemma: after `Domain.v`'s `rlift`
  changed and dune rebuilt it, a `rocq_start` without `force_restart`
  showed goals computed with the old `rlift`, without an error, so a
  proof found there failed in the build. Start with `force_restart`
  after any rebuild of a module the file imports.
- 2026-10-24, a tool defect. The MCP server's `rocq_start` refuses a
  file outside the repository ("File path must be within workspace"),
  and its preamble refuses `Add LoadPath`, so a scratch file under
  `/tmp` cannot be opened or imported there. Pass the scratch file's
  text up to the target as the preamble instead.
- 2026-10-31, a tool defect, writing C3's `CircleTyping.v`. The MCP
  server's `rocq_check` reports `proof_finished: true` and "No goals
  remaining" for a body ending in `Abort.`, whatever goals the proof
  still had. End a trial body with `Qed.` to learn whether it closes.
- 2026-10-31, drafting C3's gluing files under `/tmp` while `make
  verify` ran. A scratch file compiled with only `-R
  <repository>/_build/default/theories Loquat` gets a bare library
  name, so a second scratch file that imports it as
  `Loquat.<System>.<Name>` fails with "contains library <Name> and not
  library Loquat.<System>.<Name>". Compile every scratch file of a chain
  with `-Q <scratch dir> Loquat.<System>` beside the `-R`, so new
  modules resolve under the system's prefix and the built ones still
  come from `_build`; a scratch copy of a module already in `_build`
  is then ambiguous, so draft only new modules this way.
- 2026-10-31, `scripts/check_standards.py`. Removing a duplicate
  lemma from one file can make it identical, but for header and
  imports, to a variant's copy that never had the lemma (C2's
  `NbeSemJudg.v` and C2-Plain's), and the standards check then fails
  after the build. Before such a fix, diff the file against every
  variant's file of the same name, and add the new pair to its group
  in `scripts/duplicate-exceptions.txt` with the group's count. The
  converse holds too: renaming a use in a file listed there as
  identical to a variant's (C2-Plain's `NbeSemIfStage.v`, whose
  `cnf_comp_eq` became `cnf_eq`) fails the check until its line goes
  and the group's count drops, and its header and ledger row then no
  longer say "unchanged but for its imports" (2026-10-31).

- 2026-10-31: `rocq_step_multi` and `rocq_start` at a position print
  every open goal with its full context; on an induction over C4's
  `teq_` that is over 20,000 characters a call. Focus one goal first
  (`- idtac.` from the state) and clear hypotheses the step does not use.
- 2026-10-31: `rocq_check` rejects a body containing the word `Cd`
  (any case) as a forbidden command that changes the working
  directory, before running it; name hypotheses `Rd` or `Hd`, not
  `Cd`. And a selector list after a chain that branched
  (`split; intros ...; apply H; [a | b]`) counts the goals of every
  branch, failing with "Incorrect number of goals"; close such goals
  with `first [...]` or `solve [...]` instead.

- 2026-11-01, a tool defect, writing C4's `NbeElCof.v`. The MCP
  server's `rocq_start` finds no theorem stated inside a `Section`
  (by name it reports the theorem's own identifiers as not found, and
  at a position inside its proof it returns no goals). Start from a
  preamble of the file's text up to the statement, the `Section` and
  its `Variables` and `Hypothesis` lines included, and run the
  statement with `rocq_check`; a file without sections opens at a
  position as usual.
- 2026-10-31, in C4. `Show Existentials` through the MCP's
  `rocq_check`, in a proof with many open evars, prints each evar's
  whole context and floods the output; show the goal instead, or
  `Show` one goal by number.

- 2026-10-31, writing C4's `NbeS1Agree.v` and `NbeReflectS1.v`. The
  MCP server's `rocq_check` returns, on a finished proof, every tactic
  from the root state, so a session that checks lemma after lemma from
  one state repeats the whole file in each result. For a file of many
  short lemmas, compile a scratch copy outside the repository instead;
  scratch files that import each other compile there with the
  repository's `-R` flag and a second `-R <scratch dir>
  Loquat.<System>`, which overlays the system's module path.
- 2026-11-01, `scripts/check_standards.py`. A soundness file that
  states a law of the evaluator, such as C2-Plain's `vif_true` in
  `GluingIf.v`, fails the check after the full build when a
  completeness file of the same system already states it
  (`NbeNeIf.v`), though each file builds alone. Before writing such a
  helper, grep the system's declarations for its name and import the
  file that has it.

- 2026-11-04, reviewing D2-W and `scripts/check_standards.py`. A name
  declared twice within one system may already be listed in
  `scripts/duplicate-exceptions.txt` with its reason (`RPext`,
  `ureflValidTy` and `subst_refl` of D1, D2 and D2-W are). Grep the
  file for a doubled name before recording it as a finding, and when a
  batch deletes one of the two declarations, delete its `name` line
  too: the check fails on a line that no longer matches a duplicate.

- 2026-11-05: a failed `rocq_check` returns `last_valid_state_id` with the
  commands before the failing one already run, an opening `{` or a
  `rewrite` among them, so resume from it without repeating those.
- 2026-11-05: a `( ... ) &` inside a Bash call run in the background makes
  the call report completion at once while the job goes on; run
  `make verify` directly in the background call, so its notification means
  it ended.

- 2026-11-05. A Bash tool command that ends in `( ... ) &` reports
  completed at once, while the subshell goes on; the task's notification
  says nothing of the inner command. Run `make verify` as the command
  itself, with the tool's `run_in_background`, and read its log.
- 2026-11-05: other sessions write under `/tmp` too, so `mkdir -p /tmp/d2 &&
  ...` can fail on a plain file left there, silently skipping the rest of the
  `&&` chain. Make scratch directories with `mktemp -d`.

- 2026-11-05, in C4's Norm part (n3d8h3e). `rocq_query` with several
  `Check` or `About` commands in one `command` fails as a whole, with
  reason `crashed`, at the first name not in scope or at `Print
  Instances.sat` (`Print Instances` is a command), and returns none of
  the other answers. Add the imports to its preamble, and `Check` a name
  under the qualifier `Instances`.

## C1c's evaluation model

- 2026-10-21, in C1c's `NbeNeIf.v` and `NbeSemIfStage.v`.
  `vshift τ v σ` is `v (dcomp σ τ)`, so an eliminator evaluated at the
  stage `σ` reads its scrutinee at `dcomp dvar σ`, not at `σ`; compare
  readings at pointwise equal stages by `rrel_req` on a regular
  computation, not by `rle`.
- 2026-10-21, in C1c's `NbeKanFill.v` and `NbeKanPiLaws.v`. The
  tactic `cregs` (`NbePerShift.v`) repeats `apply cereg_shift` and its
  kin, so `ltac:(cregs)` given as an argument whose type still holds
  an evar (`cereg ?rho`, from an `_` before it) loops until the memory
  cap kills the build. State each regularity fact with `assert ... by
  cregs` and pass its name; likewise give a seq proof by `ltac:` only
  once both its stages are fixed.
- 2026-10-22, in C2's stability files. An `identical` line of
  `scripts/duplicate-exceptions.txt` names the two files in path
  order (`CartesianGlue/` before `CartesianPiSigma/`); the other order
  fails as an unlisted duplicate and a stale line at once. Copied
  proofs that list the typing rules (`[> eapply ... ]`) need the new
  constructors inserted in `Typing.v`'s order, and a slot such as
  `idtac` for `T_var` in `Substitution.v` kept.
- 2026-10-22, in C2's `IdentityEquiv.v`. `cbn [... id_bool]` leaves
  a definition like `id_bool := lam (var 0)` folded as an argument, so
  a `match goal` on `app (lam (var 0)) _` misses it; match the
  constant itself, or `unfold` it first.
- 2026-10-22, in `Certificates/DecDependent.v`. A judgment notation of
  `LibLogRel` as the argument of a function, `inhabited [Γ |-[de] A]`,
  is a syntax error in D3's files; write `inhabited ([Γ |-[de] A])`, as
  D3's own statements do.
- 2026-10-22, in C1c. An `ltac:(… cregs)` argument of an
  `apply (lemma … ltac:(…)) in H` runs before the lemma's target
  computation is known, so `cregs` (`NbePerShift.v`) works on an evar
  goal and grows without bound: the build was killed by its memory
  cap, and coq-lsp ran out of memory on the file. Give the target
  explicitly, or rewrite the goal with `eapply` and solve the `creg`
  goal after the `comp_eq` goal has fixed it.
- 2026-10-22, in C1c. `destruct` of a `ckv` hypothesis at a
  constructor (`ckv phi Gamma (TPi A B) (TPi A' B')`) leaves its
  components as unfolded `fix` terms, which `match goal` patterns on
  `ckv _ _ _ _` do not see; take them with `ckv_pi_inv`,
  `ckv_sigma_inv` or `ckv_path_inv` (`NbeFundMotive.v`), and a
  composite's first conjunct with `ckv_dc` (`NbeValidSubst.v`). Also,
  CartesianInterval's `Stability.entails_cshift_bot` goes from `phi` to
  its shift; the converse is `entails_unshift`.

## C2's completeness model and open computability

- 2026-10-22, in C2's `OpenFiber.v`. `injection` of an equation
  between two `hfiber`s, or `cbn [ty_subst]` after unfolding
  `ty_subst1`, reduces the path component into its parts, so the
  component no longer matches the goal; state the component's equation
  and prove it by `cbn` and the parts' equations (`ocompty_hfiber`), or
  rewrite the goal back with the folded lemma (`ocomp_contr_path`).
  Or `change` the goal's component to a projection of the whole type
  under the substitution and rewrite with the whole's law
  (2026-11-05, C4's NbeKanValidEquiv.v, `ty_fam`).
- 2026-10-22, in C2's `NbeKan.v`. `simpl` turns `csubst d (call c)`
  into `call (csubst (dup d) c)`, so a stage-by-stage `if` on a
  cofibration under `call` (C2's composition at a Glue type) is
  rewritten with `csubst_ext _ _ c (dup_ext _ _ H)` or
  `csubst_sim (dup _) (dup _) _ c`, not with the lemma at `call c`; and
  `ccof_unfold` takes its equation pointwise, since such an `if` is not
  the unfolded value as a function.
- 2026-10-22, in C2's `NbeSubst.v`. `cper_r_sim` and `cper_l_sim` take
  the similarity from the new computation to the old one, and C2 has
  no `csim_sym`; to move a side along `csim old new`, as `csim_eval`
  gives for a renamed term, use `cper_csim_iff`. The `cregs` tactic
  leaves `creg (capp _ _)` and `creg (cpapp _ _)` of evaluations
  unsolved, without failing; give `creg_app`, `creg_papp` and
  `creg_eval` explicitly.
- 2026-10-22, in C2's completeness model. Destructing a `cper` or
  `cteq` hypothesis at a type former (`destruct H as (_ & _ & P & _)`
  at `TSigma`) unfolds the mutual fixpoint into the hypotheses, and
  every later goal display prints it (tens of kilobytes per MCP
  reply); use the projections that exist (`cper_sigma_fst`,
  `cper_glue_on`, `cper_glue_off`, `cteq_glue_off`) instead. Relations
  moved between a stage and its later stages are in `NbeLineStage.v`
  (`cper_dshift_later`, `cper_unshift`, `cper_l_wpath0`,
  `comp_eq_eval2`) and `NbeKanWhcom.v` (`wt_hyps_shift`).

## C4-SNe's evaluation

- 2026-10-22, in C4-SNe's `Fuel.v`. `rdepth` reads the line of a path
  type at `dscons (dvar 0) dvar`, a contraction, and readback at a
  fresh variable; they agree only by `Fuel.v`'s relation along
  renamings, so a lemma about readback at a line needs `tren dvar T T`,
  which `evalty_rren` gives for every evaluated type. Until (u4a),
  `rdepth` gave the universe no step, and `norm [TU 0] (TU 0) (var 0)`
  was `abort`: completeness held of it, since both sides were `abort`.

## C3's and C4's evaluation

- 2026-11-05, in C4's GluingPartsStage.v. `dcomp t dvar` converts to `t`, by η, so a law
  stated at `dcomp sigma2 sigma` applies at `sigma := dvar` with no rewriting
  (`ceenv_stage_dvar` from `ceenv_kripke_shift`). `dcomp dvar t` does not convert to `t`: it
  needs `dcomp_id_l`.
- 2026-11-05, in C4's GluingFamilyRen.v and GluingTotal.v. An inductive family with its
  relations as indices has no choice of derivations: where a clause holds
  a family of derivations with no renaming quantifier of its own (paths,
  Glue types), an induction hypothesis `exists P' E', ...` gives no function
  of the stage. Give the parts as total relations, `gtot` and `etot`, by
  `glu_total`. A `pose proof` of `glu_laws`'s `gtm_same` with holes for its
  arguments fails to infer them; use `assert (S := ...)` and apply `S _ _ _ _`.
- 2026-11-05, in C4's NbeKanCoeIsEquiv.v (`cper_univ_src`). In
  `refine (cper_l_eq _ _ _ _ _ _ G R (comp_eq_eval _ _ _ _ _ E _) _)`
  the stage of the hypothesis side is an evar until the last argument
  is given, so the `seq` goal left by `_` is solved (or fails) against
  the wrong stage, and the next `cper_r_eq` cannot unify. Give
  `comp_eq_eval` its term and first stage explicitly
  (`comp_eq_eval t _ _ (dscons x D) _ ...`). And a Kan predicate at
  stage `δ` (`ckan_at ... δ`) cannot coerce to a point `x` of a line
  over `δ`: no dimension evaluated at `δ` names `x`; take the
  predicate at the stage `dscons x δ` for the line with the point
  skipped (`tm_dsubst (dup dshift) t`), as NbeKanIsEquivFun.v does
  from `cuniv_all_el`.
- 2026-11-01, in C4's Norm part (n3d8e5a). After `cbn` unfolds
  `readback_code` at a code of Π or Σ, the family's environment shows
  the fresh variable as `fun sigma => reflect n A (venv sigma _) _
  (tm_dsubst sigma (var 0))`, not as `vreflect n A _ _ (var 0)`, and
  `rewrite (readback_le ...)` with an eta-expanded `vle` proof
  `(fun s => eval_le ...)` finds no subterm. `change` the function
  back to `vreflect`, and give `readback_le` its value `v'`
  explicitly (`NbeUrbCodes.v`'s `urb_bind_of`). The environment a
  code's reading holds (`ccode_env`) differs from the code's at fuel
  `0`, so it is cofinal with it, not `ceenv`-equal: move a `teq` across
  it with `teq_cof_lvl` (`NbeSemElCodes.v`'s `cenv_cof_ccon`).
- 2026-10-23, in C3's Dec part (d2d). `vs1ind` read the motive back,
  for the loop's branch, at the stage `dscons (dvar 0) (dcomp dshift
  delta)`, as a path type's line is read; but the motive does not bind
  the loop's dimension (the branch's type is `ty_dshift C`'s instance),
  so its dimension `0` was read as the bound one. Every law up to
  stages (`Fuel.v`, `EvalRen.v`, `EvalStageExt.v`) held of the wrong
  stage; similarity (`EvalSimilar.v`), which substitutes dimensions,
  was the first to fail. The stage is `dcomp dshift delta`, in C3 and
  C4 (`Evaluation.v`'s `norm_s1ind_dim` shows it). Under a dimension
  binder, read at `dscons (dvar 0) _` only what binds it.

- 2026-10-31, in C3's Dec part (d6d4b3b1). A term's value under a
  substitution is not below its value under an environment of the
  substitution's values at any single fuel offset: `lam t` evaluates to
  a closure holding `t` under the substitution, and its body evaluates
  the substitution's terms at every fuel the closure is applied at.
  `SubstOrder.v`'s order is graded by the fuel instead, and gluing
  passes down it from a family of environments at growing fuels
  (`GluingSubstOrder.v`'s `rbelow`). Its environments move under a
  stage only for a regular environment (`SubstOrderLaws.v`'s
  `env_sub_venv`), so every law of `EvalSubstOrder.v` assumes the
  values it meets regular.
- 2026-10-31, in C3's Dec part (d6d4b3c3b). `apply rglued_pi_intro` (or
  any lemma concluding `rglued (SPi _ _)`) on a goal whose type is
  `ty_dsubst σ (ty_dsubst1 r (TPi A B))` unifies by unfolding
  `ty_dsubst` into its `fix`, and every later goal shows the fixpoint.
  `change` the type to `TPi (ty_dsubst σ (ty_dsubst1 r A)) (...)`
  first. At fuel `0` of an application or `s1ind`, prove the case at
  fuel `S m` as an assertion and take fuel `0` from it by `rglued_le`
  (`RBot` is below every reading), instead of retyping the term.
- 2026-10-31, in C4's Norm part (n3c1). C4's readback reflects the
  variable of a Π or Σ binder by fuel, as `fun sigma => reflect n A
  (venv sigma (renv S rho)) (dcomp sigma delta) (tm_dsubst sigma (var
  0))`, and `simpl` reduces `tm_dsubst sigma (var 0)` to `var 0`; so a
  helper stated with `vreflect` or `tm_dsubst` fails to `apply`, and a
  `rewrite` by a hypothesis spelt with them finds no subterm. State
  such helpers, and spell such rewrites, with `(var 0)` (`Fuel.v`'s,
  `EvalRen.v`'s and `EvalStageExt.v`'s `Hvr`).
- 2026-10-31, in C4's Norm part (n3c4). `vcom_el` at a code evaluates
  a composition whose type is renamed by `fun k => 2 + k`, and `simpl`
  on the goal shows it as `fun k => S (S k)`; a `replace` spelt with
  `2 + k` then finds no subterm. Spell the goal's side of a `replace`
  as `simpl` leaves it (`EvalSimilar.v`'s case at a code).
- 2026-10-31, in C4's Norm part (n3d7b1). Every law of evaluation
  held while `norm` read the two sides of `E_lift_pi` apart: the lift
  of a code kept its decoding, so a neutral part read back unlifted.
  Laws up to stages, renaming and similarity do not test that equal
  terms read back alike; before a model's readback is stated, compare
  `norm` on both sides of each equation of the syntax, with neutral
  parts (`EvalExamples.v`'s `norm_lift_ne_part`).
- 2026-11-01, in C4's Norm part (n3d7b3c1). `simpl` on
  `vapp (S n) (RNe (TPi A B) ...)` also unfolds a `reflect` at a
  successor fuel elsewhere in the goal into its match on the type, and
  turns `tm_dsubst sigma (var 0)` into `var 0`, so a later `rewrite` or
  `set` finds no subterm. Rewrite with an equation for the one step
  (`NbeNeApp.v`'s `vapp_ne`), and spell a `set` term as `simpl` leaves
  it. A neutral's reading `reflect m (TPi A B) ...` is `RNe` only from
  fuel 1, so it is cofinal with, not equal to, the `RNe` family
  (`NbeReflectPi.v`'s `rcof_reflect_pi`).
- 2026-11-01, in C4's Norm part (n3d7b3c3a). `cat (ccons x rho) m`
  and `econs (x m) (cat rho m)` agree at each index but are not
  convertible, so `apply` or `eapply rcof_trans` fails to unify a lemma
  stated with one against a goal with the other. State a lemma at an
  environment in the goal's form, `cat (ccons x rho) m` with `x` a
  computation, and prove its `env_le` premise by `intros [| k]`
  (`NbeNePair.v`'s `rcof_vsnd_ne`).
- 2026-11-01, in C4's Norm part (n3d8e6b2c). A hypothesis `H : vlle
  (fun sigma => rlift (eval n c rho delta sigma)) w` applied at `dvar`
  leaves the beta-redex `(fun sigma => ...) dvar`, so `destruct (eval n
  c rho delta dvar)` does not reach it and `simpl in H` then stops at
  `rlift` of a variable. Run `cbv beta in H` before the `destruct`
  (`LiftFuel.v`'s `Hevl` cases). The fuel order's laws say a lifted
  code costs one step more than its code (`eval_clift`), so comparing a
  run with its lifted run needs fuel `2n` against `n`
  (`LiftFuel.v`), not `n + 1`.
- 2026-11-01, in C4's Norm part (n3d8g7a2). A helper stated as `teq l
  A rho delta A' rho' delta' (cper A rho delta)` cannot be proved by
  `eapply teq_path` (or another former's constructor) ending in
  `releq_refl`: `cper` at a type former is not convertible to the
  former's relation, and `apply releq_refl` then leaves evars of type
  `comp`. State the helper as `cteq` (`eexists; eapply teq_path ...;
  apply releq_refl`) and give its users `cteq_cper` (`NbeContrEq.v`'s
  `HC`, as `NbeFiberEq.v`'s `cteq_fiber_fam`).

- 2026-11-01, in C3's Dec part (l4c2b4a). At a Glue type, `rglued`
  at stage `σ` of a reading `eval n t ρ δ` decides the term's
  cofibration as `csubst σ (csubst δ a)`, while the reading decides the
  code's as `csubst (dcomp σ δ) a`. `destruct (decide [] _) eqn:E`
  rewrites only one of the two, and the other `if` stays in the goal.
  First `replace` the reading's `decide` with the term's (`by (rewrite
  csubst_comp; reflexivity)`), then destruct (`GluingWglueAt.v`'s
  `glued_wglue_eval`). Pose a hypothesis's instance at fuel `n` after
  `destruct n`, not before, or it reads at `S n` where the goal reads
  at `n`.

- 2026-11-01, in C3's Dec part (l4c2b4b1). After `set (r2 := dsubst
  delta r') in *`, a later `cbn [ty_dsubst]` on a hypothesis built
  from a lemma's statement prints `dsubst delta r'` again, so `rewrite
  <- H` with `H` stated at `r2` finds no subterm; `exact H` still
  works, by conversion. Close shape equations by `f_equal` and `exact`
  (`GluingIcomFiberAt.v`). And `glued_fst_eval` does not unify with a
  hypothesis at `shape_of (equiv T B)` and `equiv T B`: unfold `equiv`
  and `cbn [shape_of]` in a copy of it first.

- 2026-11-05, in C4's Norm part (n3d8h3c3). A goal `rsup g a (eval
  (S (n + S g)) (sg k) rho delta sigma)` that `simpl` has unfolded on a
  stuck `sg k` no longer unifies with `fuel_mono`'s statement under
  `refine`; state the fuel's order on `eval (S (n + S g))` in an
  `assert` and close by `exact`, by conversion (`EvalSubstSup.v`). And
  `apply vrel_tube, eval_reg, Rr1` fails to unify a hypothesis from
  destructing `rrel` at `RCode`: use `apply vrel_tube, eval_reg; exact
  Rr1`.
- 2026-11-05, in C4's `NbeS1indTermCom.v`. C3's relation at the circle
  ignores its stage, so C3's terms pass between `cper TS1 _ dvar` and
  `cper TS1 _ (dscons _ dvar)` by conversion; C4's does not reduce, and
  they pass through `cper_s1_iff` both ways. `cper_csim` rewrites the
  relation's sides from the right of `csim`, `cper_csim_r` from the left:
  a term read past the four entries of `cs1envp` is on the left of
  `csim_eval`, so a C3 proof's `cper_r_sim` may become either.
- 2026-11-05, in C4's `NbeS1indSides.v`. C3's `comp_eq_csim` and
  `req_rsim` have no C4 counterpart: C4's clauses move along `comp_eq`
  by `s1per_ext`, `chcom_ext` and `s1parts_ext`. A lemma stated in a
  section loses the section's hypotheses it no longer uses, so C3's
  call shapes shift by one where C4's proof drops a `cteq` premise.
  `csem_ctx` is a Fixpoint, so `proj1` of a hypothesis about a cons
  needs a type annotation to unify.

## C3's completeness model at the circle

- 2026-10-24, in C3's Dec part (d4c3e3). Two evaluations that differ
  both in the fuel and in the terms their closures hold, such as an
  `s1ind` whose branch at `loop` is the redex `papp (tm_dshift (plam
  l)) (dvar 0)` against the `s1ind` of `l`, are neither cofinal nor
  similar. Meet them at a computation written by hand that reads the
  differing value directly (`NbeS1indBeta.v`'s `cs1w` at `s1wl`): it is
  cofinal with one by `fuel_mono` and similar to the other by
  `eval_sim`, and regular by `eval_vrel`, which `cper_l_ccof` and
  `cper_csim_r` need.
- 2026-10-23, in C3's Dec part (d4c1). A composition at the circle is
  not cofinal, stage by stage, with its base or its tube: a later
  stage can make its direction trivial or its cofibration true, where
  it reads something else. Only its tubes and bases are cofinal at
  every stage (`NbeKanS1Read.v`'s `c1cof`); the composition itself is
  related by gluing at one stage (`NbeGlueS1.v`'s `cs1_glue`).
- 2026-10-23, in C3's Dec part (d4c3d3b4b2b). Similarity has no
  converse: `NbeSimClo.v`'s `csim_eval` makes a renamed term's
  evaluation similar to the term's, never the other way, and
  `cper_l_sim` and `cper_r_sim` move a relation only onto the renamed
  side. To move a relation of a renamed instance back to the term it
  renames, use `NbeSubst.v`'s `cper_csim_iff`, which goes both ways.
  A renamed term's evaluation is not cofinal to the term's either:
  closures and reflected neutrals hold renamed terms, which the fuel
  order does not relate.

- 2026-10-31, in C3's Dec part (d6d4b3d2b). A value shifted to a
  stage, `vshift σ v`, reads at the identity stage as
  `v (dcomp dvar σ)`, not `v σ`: the two stages agree only pointwise
  (`dsubst_id`), and without functional extensionality a reading at
  one is not a reading at the other. Take an induction hypothesis
  stated at `v θ` at `θ := dcomp dvar σ` (or at
  `dscons (dcomp dvar τ 0) (dcomp (dcomp dvar τ) dshift)` for a tube
  read at the line's dimension), and move its context and term to `σ`
  with `dctx_ext` and `tm_dsubst_ext`, as GluingS1indHcomCase.v does.
- 2026-10-31, in C4's Norm part (n3d6a2). A `repeat first [... apply
  cereg_ren ...]` tactic such as `reg`, given as `ltac:(reg)` at an
  argument whose type is still an evar (`cereg ?rho1`), never stops:
  each `apply` instantiates the evar one renaming deeper, and the build
  hangs until `timeout` kills it. Give such arguments as explicit terms
  (`cereg_code _ _ (creg_eval _ _ _ G1)`), as NbePerCof.v does.
