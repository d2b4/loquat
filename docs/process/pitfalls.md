# Pitfalls

Traps met while writing proofs or running tools, so that a later session
avoids them, grouped by tool or subject. Each entry is one trap, on one line,
so that a search finds its error text whole. It starts with what a session
would search for when it hits the trap, the tactic or command and the exact
error text, then gives the fix and one date.

**Search before adding.** Before writing a new pitfall, search this file
for the tactic and the error message. If an entry matches, extend it instead
of adding another. Name the file where a trap was met only if the fix depends
on that file. A review consolidates one section ([reviewing.md](reviewing.md))
(owner request of 2026-11-05).

A pitfall goes here, not in [backlog.md](backlog.md), which holds only open
work, defects in the repository's scripts still to fix among it (owner
decisions of 2026-10-21 and 2026-10-23); decisions go in
[decisions.md](decisions.md). A pitfall that holds for the whole repository
also goes into its standards.

## Rocq: `ltac:` arguments and runaway searches

- `ltac:(reg)`, `ltac:(cregs)`, `ltac:(mono)`, `ltac:(lia)`, `ltac:(size_le)`, `ltac:(repeat rewrite ?lemma)` or any `repeat first [apply ...]` as an argument: status 137, a timeout, or coq-lsp out of memory, with no error. Arguments are elaborated before the result meets the goal or later arguments, so the tactic meets `cereg ?rho`, `creg ?c` or `cenv_mono ?e`, and each `apply cereg_ren` or `cereg_shift` refines the evar one step further without end. The evar need not show: `cereg_mono _ ltac:(reg)`, or a `refine (lemma _ ... ltac:(reg))` whose `_` only the goal fixes, loops too. Name the fact first (`assert (G : cereg ...) by reg`), give a term (`cereg_code _ _ (creg_eval _ _ _ G)`), take the derivations first (`fun h1 h2 h3 => teq_irrel_x ... h1 h2 h3 D D'`, then `specialize`), name the evar's value (`IH (ty_dsubst sigma A) ltac:(size_le)`), give a side condition as a lemma applied to holes (`shape_skel_os1 _ _ _ _`), which unifies once, or run the tactic after a `refine` or `apply` has fixed the evar. (2026-11-05)
- `firstorder` on a hypothesis that holds a gluing clause's parts (C4's `gfam`, `gglue_parts`): `Command got signal KILL` from dune, out of memory. Destruct the existentials by name. (2026-11-06)
- `ltac:(eassumption)` as an argument: with two hypotheses of the shape it may pick the wrong one, since it runs before later arguments fix its evars. Put the premise it fills last in the statement. (2026-10-23)
- `destruct n` inside an `ltac:(...)` argument: destructs the `n` of the whole goal. Case on the fuel in a separate `assert`. (2026-10-31)
- `eauto` over a context of `teq` derivations: searches past every limit. Name the hypothesis, or bound the search (`eapply H; eauto 1`). (2026-11-05)
- `rewrite <- !L` with `L : f x = g (f' x)`, where `f` also unfolds inside `g (f' x)` (`is_equiv` on both sides): rewrites forever, and the compile hangs rather than failing. Rewrite once per instance, naming its arguments. A `rewrite ?sym-lemma` loops the same way. (2026-10-22)
- `Hint Resolve` of a class field whose conclusion names a former found by instance resolution (`ty_app`, conclusion `[Γ |- App f a : …]`), in `gen_typing`: the hint matches any application, and the file ran past ten minutes. Register it under a pattern, `Hint Extern 2 [ _ |- tApp _ _ : _ ] => simple eapply ty_app`. (2026-11-02)
- `reg` leaves a goal it cannot finish, with no failure: `[reg | reg | ...]` leaves `cereg (fun k => F (S k))` open, and the error comes later as "This proof is focused, but cannot be unfocused this way". NbeAbsKripke.v's `regd` applies `cereg_drop` first. Likewise `cregs` leaves `creg (capp _ _)` and `creg (cpapp _ _)` of evaluations; give `creg_app`, `creg_papp` and `creg_eval`. (2026-11-05)
- `by cregs` copied from C3, "Proof is not complete": C4's `cregs` (`NbeKanFill.v`) applies only `cereg_shift`, where C3's also applies `cereg_ren` and `cereg_ccons`. Use `reg` on such concrete goals. (2026-11-01)
- `tea` is `try eassumption`: it never fails, so a typing premise it leaves stays a goal. List the goals with `all: match goal with |- ?g => idtac g end; fail` in a dune build, not an MCP state, which prints the whole section context for every goal. (2026-11-04)

## Rocq: `apply`, `refine` and unification

- `apply L, H`, "Unable to unify": `L`'s premise is a definition unfolding to a `forall` (`seq`, `env_le`), and Rocq unifies `H`'s conclusion with its body. Write `apply L; exact H`. The same for `apply vrel_tube, eval_reg, Rr1` at a hypothesis from destructing `rrel` at `RCode`. (2026-11-05)
- `apply H, P` where `H` concludes a conjunction (an iff and two laws): tries each conjunct and may take one whose conclusion unifies but whose premise is not `P`; the error names a later step. Write `apply (proj1 (H x)), P`. (2026-10-21)
- `apply (L ...) in H` with an iff `L` whose two sides both unify with `H`'s type (`cper_swap`, `cper_dshift`): takes the wrong direction, so a later dimension "could not be inferred". Name the direction and the type: `apply (proj1 (cper_dshift (ty_ren S B) _ D r c c' G)) in H`. (2026-11-01)
- `apply IH` fails on terms convertible through a `Fixpoint` (`cenv_per Γ δ (ctl (cenv_shift τ ρ))` against `cenv_shift τ (ctl ρ)`). `exact (IH _ _ G H)` succeeds. (2026-10-21)
- `apply L with (x := _)` on a goal `glued s Δ T u v`, or `apply rglued_pi_intro` (a lemma concluding at a former) on a type `ty_dsubst σ (ty_dsubst1 r (TPi A B))`: `apply` unfolds the definition or the `fix` before unifying, so it fails or every later goal shows the fixpoint. Give `L` all its arguments with `refine`, or `change` the type to `TPi (...) (...)` first. (2026-10-31)
- `apply (lemma R) with (b := ...)`, "No such bound variable b" (`R`'s instance ignores `b`, so the product no longer depends on it), or `(c' := ...)`, "Wrong argument name" (the lemma's binder is named differently from what `Check` prints for a product). Pass it by position, with `refine`. (2026-11-05)
- `first [ intros r; apply lemma | ... ]` takes the first branch on the wrong goal when `apply` unfolds a `forall`-valued definition, leaving evar goals of types such as `list ty`. Use `exact (lemma _)` in such branches. (2026-11-05)
- `refine (lemma … ?_ ?_ …)`, "[ident] expected after LEFTQMARK"; and `eapply` of the same term with `_` for Prop arguments shelves them, so the next bullet reports "No more goals". Build the argument proofs inline and `exact` the whole term. (2026-11-01)
- `refine (cper_l_eq _ _ _ _ _ _ G R (comp_eq_eval _ _ _ _ _ E _) _)` or `refine (... (glued_conv _ _ ... E) …)` with a premise left as a hole: a stage or shape stays an evar until a later argument, so the goal left by `_` is solved against the wrong one (or `rewrite` instantiates it to the rewritten type's), and the next step cannot unify. Give the term and first stage (`comp_eq_eval t _ _ (dscons x D) _ ...`) or the shapes (`rglued_conv (shape_of C) (shape_of C) ...`, `glued_conv (SGlue c0 s1 s2) _ …`), and solve shape conditions after the `refine`. (2026-11-05)
- `refine (rule ...)` against a goal `rsup g a (eval (S (n + S g)) (sg k) rho delta sigma)` that `simpl` unfolded on a stuck `sg k`: does not unify with `fuel_mono`. State the order in an `assert` and close by `exact`. (2026-11-05)
- `exact (by_mode _ _ c (infer_untyped phi _ eq_refl))`: `eq_refl` is checked before the goal fixes the term `_`. `apply by_mode, infer_untyped; reflexivity` works. (2026-11-02)
- "Cannot infer this placeholder of type tm" at a lemma stated at a boolean-chosen endpoint (`ceval (tend b a0 a1) rho delta`): `tend false a0 a1` reduces to `a0`, so `a1` stays an evar. Give the endpoints (`cend false A a0 a1 rho delta …`). (2026-11-01)
- `ex_intro _ l (ex_intro _ R (conj D H))`, "Cannot infer this placeholder of type crel -> Prop". Keep the hypothesis and destruct a copy: `pose proof P as (l & R & D & _)`. (2026-11-01)
- `pose proof` of `glu_laws`'s `gtm_same` with holes fails to infer them. Use `assert (S := ...)` and apply `S _ _ _ _`. (2026-11-05)
- Wrong argument count, a type error at the next argument, for a lemma stated in a `Section`: it takes only the variables and hypotheses its statement or proof uses, so a call from a sibling proof that passes the others shifts by one. Read its arity with `About`, or name the arguments. (2026-11-05)
- `repeat constructor` on `nf (cbool 0)`: takes the first constructor that unifies, the catch-all `nf_ne`, whose premise has no proof, and does not backtrack. Name the constructor, `apply nf_cbool`. (2026-11-02)
- `econstructor; eassumption` to rebuild the current derivation in an induction on `teq_`: does not rebuild the Π, Σ, path and Glue cases. Keep a copy first (`pose proof K as K'; revert K'; induction K`) and `exact K'`. (2026-10-31)
- `eapply teq_path ...; apply releq_refl` for a helper stated with relation `(cper A rho delta)`: `cper` at a former is not convertible to the former's relation, and it leaves evars of type `comp`. State the helper as `cteq` and give its users `cteq_cper`. (2026-11-01)
- `apply` with a combined scheme (`NatRedTmEq._NatRedEqInduction`) does not unify its product with a goal written with `×`, even given the motives. Use `unshelve epose proof (h := scheme motives _ _ _ _)`, prove the premises, then `destruct h; split; assumption`, and `cbv beta` the premises first, since `intros` does not introduce under the motive's β-redex. (2026-11-04)
- `pose proof (proj1 P)` of a `csub_per` at `A :: Gamma`, or `proj1` of a `csem_ctx` at a cons: the tail's type is the unfolded fixpoint, and a later `apply L in H` fails to unify. State it: `assert (H : csub_per Gamma ...) by exact (proj1 P)`. (2026-11-05)
- `pose proof (cereg_code _ _ (creg_eval t _ delta Gr))`, "Cannot infer this placeholder of type stage": the stage is only in the conclusion, so state it, `assert (Ge : cereg (ccode_env (ceval t rho delta) dvar)) by exact (cereg_code _ _ (creg_eval _ _ _ Gr))`. (2026-11-05)

## Rocq: `rewrite`, `destruct`, `simpl` and selectors

- `destruct (teq_sigma_rel ...) as (RA0 & _ & DA & _ & H)`, "This variable is used in hypothesis H": `_` clears a relation that later conjuncts mention. Name it. (2026-11-05)
- `t1; t2; [a | b]`, "Incorrect number of goals" or "expected 4 tactics": the selector counts every goal of the whole chain, not those of `t2` on one goal. Parenthesize, `t1; (t2; [a | b])`, or close the goals with `first [...]`. (2026-11-05)
- `..` twice in a list of goal selectors: not allowed. Repeat the tactic for each further range. (2026-10-23)
- `repeat split`, then `assumption` fails with "No such assumption": it goes through `cereg` down to `cmono`, through a fixpoint such as `csub_per Gamma ...` once the context is a cons, and through a transparent `forall .. <->` such as `gty_same`. Split explicitly, or give the term (`conj Hs (conj G (conj G E))`). (2026-11-05)
- `destruct (rbsys _ _) eqn:E0`, then a second `destruct (rbsys _ _) eqn:E2`, and `discriminate` fails with "No primitive equality found": the second matches the first instance again, inside `E0`. `rewrite (rbsys_ext _ f)` likewise rewrites the first twice. Give the pattern under its binder: `destruct (rbsys (fun e => readback _ _ _ _ _) _) eqn:E2`. (2026-11-05)
- `destruct (dec _ _)` does not find the arguments in the goal. Match `context [dec ?a ?b]` and destruct that. (2026-10-21)
- `destruct a, b` on readings names arguments `s`, `t`, `r`; a later `intros s` fails with "s is already used", and inside `first [...]` only "No applicable tactic". Use `intros ?`. (2026-11-05)
- `destruct` in a decider ended by `Defined`, "Incorrect elimination in the inductive type ex": the goal is a `sumbool` or `sumor`. Take the witness from a view in `Type` (`qeqv_view`), and use the `Prop` lemma only to refute the other branch. (2026-11-02)
- `destruct` of a section hypothesis, "This variable is used in conclusion": a `Let` mentions it. `pose proof PX as P0; destruct P0`. (2026-10-23)
- `destruct (decide [] _) eqn:E` at a Glue type: the term's cofibration is `csubst σ (csubst δ a)` and the reading's `csubst (dcomp σ δ) a`, so one `if` stays. `replace` one with the other first (`by (rewrite csubst_comp; reflexivity)`). (2026-11-01)
- `destruct` of a term under a definition by a nested pattern (`| com TS1 ... => P | _ => Q`): the `com` case keeps a `match` on its type argument. Destruct that too (`match goal with T : ty |- _ => destruct T end`), and state a head predicate with the same nested pattern. (2026-10-31)
- `destruct` of a `ckv` hypothesis at a constructor, or of `cper`/`cteq` at a type former: unfolds the fixpoint, which `match goal` on `ckv _ _ _ _` does not see and every goal then prints (tens of kilobytes per MCP reply). Use `ckv_pi_inv`, `ckv_sigma_inv`, `ckv_path_inv`, `ckv_dc`, or `cper_sigma_fst`, `cper_glue_on`, `cper_glue_off`, `cteq_glue_off`. (2026-10-22)
- `cbn` and `simpl` unfold `decide [] c` inside a definition's `if`, so a later `destruct (decide [] c)` or `rewrite` no longer matches. Write `cbn [f]` for the definition `f` alone. (2026-10-23)
- `simpl` unfolds a relation defined by `Fixpoint` on its first reading (`rsim`, `rle`) once it is a constructor, so `apply rsim_refl` fails on what is left. A local `first [apply rsim_refl | reflexivity]` covers both. (2026-10-21)
- `simpl` on `rif (RNf b) …` leaves a `match b`, and a rewrite by `rif_ne` finds no `rif`. Rewrite before `simpl`. (2026-11-02)
- `simpl` on `vapp (S n) (RNe (TPi A B) ...)` also unfolds a `reflect` at a successor fuel elsewhere and turns `tm_dsubst sigma (var 0)` into `var 0`, so a helper stated with `vreflect` or `tm_dsubst` fails to `apply` and a `rewrite` or `set` finds no subterm. State and spell them with `(var 0)`, as `simpl` leaves it, or rewrite one step (`NbeNeApp.v`'s `vapp_ne`). Likewise `simpl` shows `fun k => 2 + k` as `fun k => S (S k)`, and a `replace` spelt with `2 + k` finds no subterm. (2026-11-01)
- `simpl` turns `csubst d (call c)` into `call (csubst (dup d) c)`, so a stage-by-stage `if` under `call` is rewritten with `csubst_ext _ _ c (dup_ext _ _ H)` or `csubst_sim (dup _) (dup _) _ c`, not the lemma at `call c`; `ccof_unfold` takes its equation pointwise. (2026-10-22)
- `simpl in H` stops at `rlift` of a variable, and `destruct (eval ...)` misses, after applying a `vlle` hypothesis at `dvar`: it leaves the redex `(fun sigma => ...) dvar`. `cbv beta in H` first. (2026-11-01)
- `cbn [... id_bool]` leaves `id_bool := lam (var 0)` folded as an argument, so a `match goal` on `app (lam (var 0)) _` misses it. Match the constant, or `unfold` it. (2026-10-22)
- `injection` of an equation between two `hfiber`s, or `cbn [ty_subst]` after unfolding `ty_subst1`, reduces the path component into its parts, and it no longer matches. State the component's equation by `cbn` and the parts' equations, rewrite back with the folded lemma, or `change` the component to a projection of the whole type and rewrite with the whole's law. (2026-11-05)
- `rewrite <- (lemma a)` whose right side is the variable `a`: rewrites every `a`. State the instance with `pose proof`. (2026-10-22)
- `rewrite` finds no subterm with a `let`-bound stage: `let D := dcomp dvar delta in ...` puts `D` in the context, and keyed matching does not unfold it. `unfold D in H` first; `exact` and `apply` see through it. After `eapply` of a lemma with a let-bound binder, `fold ρ` likewise. Likewise `rewrite <- H` after `set (r2 := dsubst delta r') in *` and a later `cbn [ty_dsubst]`, or after `apply` on a lemma whose new goal spells out the `set` body, which print the body again: `exact H` works, by conversion. (2026-11-05)
- `rewrite (readback_le ...)` finds no subterm after `cbn` unfolds `readback_code` at a code of Π or Σ: the variable shows as `fun sigma => reflect n A (venv sigma _) _ (tm_dsubst sigma (var 0))`. `change` it back to `vreflect`, and give `v'` explicitly. (2026-11-01)
- `erewrite (L _ _ E)` whose placeholders are proofs leaves them shelved, and the bullets miscount. Write `unshelve erewrite`, whose shelved goals come first. (2026-10-21)
- `dnorm` (`DimStability.v`) rewrites every hypothesis too, so `refine (rule ... K ...)` fails on premises brought in before it. Run `dnorm` on the goal first. A rule asking the first form takes it after `rewrite <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in H`, run after `dnorm`, which undoes it. (2026-10-31)
- `match F with end`, "Non exhaustive pattern-matching", at a premise `Semantics.sat _ cbot`: that is an equation of two distinct dimensions, not `False`. Discharge with `ltac:(intros ? ? F; discriminate F)`. (2026-11-04)

## Rocq: induction names, statements and records

- `induction` on `teq_`, wrong hypothesis names: a premise under no binder is `IHteq_` (`IHteq_1`, ... when several) after `induction 1`, placed after the `H`s; after `induction D` it is `D` with `IHD`; `unfold teq at 1; induction 1` keeps the first. So names copied from Π to Σ are off by one, and two premises appended last, one a derivation, add three names to an induction case, shifting an `inversion`'s names inside it by three. List them with `all: (idtac "--"; try (match reverse goal with H : _ |- _ => idtac H; fail end))` in a scratch copy, or read them with the MCP. (2026-11-05)
- `apply (teq_glue _ … RB0 RB RT RT2)`, "Unable to find an instance for the variable RE": a new binder on a constructor. Pass it (`… RT2 _ RE`), and give `inversion … as […]` and `induction 1 as […]` patterns a slot. `l` and `U` count among a constructor's explicit arguments: `teq_glue` needs fourteen underscores before the relations; a wrong count prints the whole context. (2026-11-05)
- `[> eapply ... ]` in a copied proof listing the typing rules, goals out of step: insert new constructors in `Typing.v`'s order, and keep a slot such as `idtac` for `T_var` in `Substitution.v`. (2026-10-22)
- `apply` or `exact` of a `Fixpoint`'s unfolding fails, a branch ignoring its first inductive argument (`bin T (bexact A)`) not reducing: over two inductive arguments with a body matching on the second, it picks the first as structural when both are guarded. Give `{struct B}`, and check with `Print`. (2026-10-21)
- `Record` with parameters `{ctx ty tm : Type}` and a parameter applying a template-polymorphic record to them (`ConvTyIn WfTy -> Prop`), "cannot ensure that Type is a subtype of Prop": `ctx` and `ty` are minimized to `Prop`, even with `#[universes(template=no)]`. Take the predicate on its components (`ctx -> ty -> ty -> Prop`) and apply it in the field. (2026-10-23)
- Section variable `{whnf : term -> Type}` in a polymorphic section, "Universe instance length": it adds its universe to every definition of the section. Define what is written with explicit universes in a section whose variables live in `Set`. (2026-11-04)
- `Example` with a binder its statement never uses, "Cannot infer the type of b". Drop the binder. (2026-11-05)
- `_ :: _` in a tactic, "Unknown interpretation", though goals print it: the file lacks `From Stdlib Require Import List`. (2026-10-24)
- `inhabited [Γ |-[de] A]`, a syntax error: a judgment notation as a function's argument. Write `inhabited ([Γ |-[de] A])`. (2026-10-22)
- `lra` or `nra` on `Qc`, and `x < n` on naturals read in `Qc`: importing `Qcanon` opens `Qc_scope`. Open `nat_scope` for the natural part and write `(...)%Q`. Those tactics do not see through `Qc`: unfold `Qcle` and `Qclt`, rewrite `this (x + y)` and `this (x * y)` by `Qred_correct`, and name a quotient with its product, since `nra` treats `/ x` as an atom. (2026-10-21)
- `vm_compute` of a cubical certificate's `decide`, no boolean on a closed input: the checkers match on conjunctions opaque lemmas return, and the output can run to millions of characters. Test a certificate's correctness, not its computation. (2026-10-23)

## Rocq over generic terms (`LibLogRel`, `LibCubical`)

- "Unable to unify ?Prod with @outTy …", "Unable to unify @subst1 … with tId", or "Unable to unify ?Typing0 …" at `apply`/`eapply` of a class field or library lemma whose conclusion names a former through instance resolution (`convtm_eta`, `IdRed`, `ty_var0`): Rocq takes the unfolding function for the former. Give the former, `apply (convtm_eta (Prod := tProd))`, `(Sig := tSig)`, `eapply (IdRed (Id := tId))`, or `cbn` first; or `refine (ty_var0 (A := U l) _)`, which resolves the instances first. (2026-11-04)
- `eapply` of a library lemma naming `Rel 0` at a goal whose variable is `(tRel 0 .: σ) 0` or `ids var_zero`: solves `?Rel := tRel 0 .: σ` and fails at the other side ("Unable to unify ... σ' ... σ"), or leaves unsolvable shelved instances. Restate the lemma in the row at `tRel 0`, or `rewrite <- (Rel_ids (Rel := Rel) var_zero)` first. (2026-11-04)
- `rewrite ren_as_subst`, `rewrite Prod_ren` or `rewrite wk1_ren_on` finds no subterm when ρ is a well-formed weakening (`Γ ≤ Δ`), though the two are convertible: the renaming goes through `Ren1_well_wk`. Reach it by conversion, `transitivity (t[ρ >> ids]); [exact (ren_as_subst _ _)|]`, `assert (E : (Prod A B)⟨ρ⟩ = Prod A⟨ρ⟩ B⟨wk_up A ρ⟩) by exact (Prod_ren _ _ _)`, or `replace (Rel (S n)) with (Rel n)⟨@wk1 _ _ _ Γ d⟩ by (...)`. `ρ >> ids` needs the coercion of `LibLogRel.Syntax.RawWeakening`, which `WellWeakening` alone does not bring. At `σ⟨ρ⟩ n`, `ren1` reduces only on a constructor, so neither `cbn` nor `rewrite ren_as_subst` reaches `σ n`: rewrite first with `(σ⟨ρ⟩ : nat -> term) n = ((σ n)⟨ρ⟩ : term)`, by `reflexivity`; the casts fix the instance. (2026-11-04)
- `econstructor` on `isLRPair _ (Pair ..)⟨ρ⟩` silently picks the neutral constructor, and the next step fails far away: a row's renaming of a former computes, a generic one does not. `rewrite <-?wk_pair` first, as for `wk_lam` and `wk_refl`. `change U with U⟨ρ⟩` fails likewise: rewrite with `BaseFormerLaws`' field stated at `ρ : Δ ≤ Γ`. `erewrite <-wk_id_ren_on` on `tSnd t`: `rewrite <-(wk_id_ren_on Δ t)` under the former. `(App f⟨ρ⟩ (Rel 0))[up_subst_fun σ]` keeps the substitution outside: state helpers with the term substituted whole, and rewrite with `App_subst` where a reduction needs the application. (2026-11-04)
- `rewrite <- (U_subst σ)` fails to infer the class's other formers from `U` alone. Name the instance, `U_subst (BaseFormerLaws := BLaws) σ`. `rewrite up_subst_fun_eq` fails, being pointwise: `(up_subst_fun_eq (SubstFunctionLaws := FLaws) _ _)` at a variable. (2026-11-04)
- `rewrite` of a class field whose parameter is a function (`elimSuccHypTy_eq P`): matches the first application in the goal (`subst1 n..`) and fails on unresolved instances. Abbreviate it at the section's function, `Local Definition ESeq := elimSuccHypTy_eq (elimSuccHypTy := elimSuccHypTy)`. In hypotheses that depend on each other: `generalize RPQs Rhs; rewrite ESeq; intros`. (2026-11-04)
- `rewrite !up_single_subst` in `[R | Δ ||- t ≅ u : A]` whose `R` is an `eq_rect_r` of a reducibility: rewrites one side, and `now` fails. Move to an `R'` without the cast, `eapply (irrLREq R'); [now rewrite eq|]`, then rewrite. (2026-11-04)
- `eapply emptyTermRed`, stated at `LRU_ (redUOneCtx wfΔ)`, once `UValid` is `LibLogRel`'s, built at `U[σ]`: no longer unifies. `eapply irrLREq; [reflexivity | exact (emptyTermRed wfΔ)]`, giving `wfΔ`. (2026-11-04)
- `eapply convtm_exp with (t' := t) (u' := t')`, "No such bound variable t'": implicit arguments of a class field. `eapply (convtm_exp (t' := t) (u' := t'))`. (2026-11-04)
- `[LogRel l | Γ ||- U ≅ U]` in a section naming `U : HasU term`, or `NatPropEq (Nat := Nat) ...`, undefined evars such as `HasRel (HasU term)` or `Typing (HasNat term)`: Rocq takes `HasU term` for the terms. Write `(U : term) ≅ U`, or give `(term := term)`. Elaboration fails on `?Lam`, or `URedTy`, `URedTm`, `PiRedTm`, `SigRedTm`, `isLRFun`: the universe, `isType`, `Lam` or `Pair` are plain implicit arguments, not instances. Give them, `URedTm (term := term) (U := U) (isType := isType)`, `PiRedTm (Lam := Lam)`. Injectivity of a generic former is `Prod_inj` of `TermFormerLaws`, where rows used `[= e3 e4]`. (2026-11-04)
- `@U_ren term U Nat Zero Succ Empty RenT BLaws ρ` breaks when the class gains a parameter. Grep `@<field>` across `theories/` when extending a class, and write `_`. (2026-11-04)
- "Cannot infer the implicit parameter SILaws": a section lacking one class a called lemma takes (`ConvNeuProperties`) is reported as another, present one. Compare the two sections' contexts. With every instance reported missing at once, in a row file restating a library lemma by `exact`, the file must import the row's files that export the instances (`WhTypeLaws`, `TypeHeadLaws`, ...), not only `LogicalRelation`. (2026-11-04)
- `urefl` shelves and `symmetry` fails on `PER (LRPack.eqTm RN)` at a type let-bound in `Context`, though `apply perLRTm` proves it. Add `#[local] Hint Extern 1 (PER (LRPack.eqTm _)) => apply perLRTm : typeclass_instances.` (2026-11-04)
- `perValid`, generic over the terms, not found by resolution in a row: its implicit non-class arguments are fixed by no goal. Keep it `#[local]` in the library and declare the row's own, proved by the library's, ending with `Defined` so that instances naming it (`iperValidTy`) unfold to the library's. (2026-11-04)
- "not found" or "Unknown constructor" with `Local Notation gen x := (x …)`: the body resolves where declared, so a row lemma it passes must come before it; a binder named `x` in the body is the notation's variable. Name the body's binders anything else. (2026-11-02)
- `apply scons_S`, "Unable to unify S n with n", or a row's other proof by computation, in `LibCubical`, where the definition is a variable with a law: `exact (scons_S _ _ n)`. `rewrite <- !ty_dsubst1_def in H1, H2, H3` folds only `A`'s instance: fold each by name. A `kan_ok` used at another `r'`, "cannot unify": `rewrite kan_ok_def, <- (kan_ok_def _ _ _ _ s) in H`. `tauto` over contexts named by `set`, where `cshift_ctx_cons` does not see through the name: `repeat match goal with x := _ : list cof |- _ => subst x end`; a tactic cannot `unfold psi`, since `Ltac` resolves the name where declared. (2026-11-04)
- `gen_typing`, "Proof search reached its limit": `DeclarativeInstance.v` re-exports `WeakDeclarativeInstance.v`'s instances one by one, so a new one needs its own `#[export] Existing Instance` line. `Print Instances` on the class shows what is in scope. (2026-11-02)

## Exports and shadowing

- `The reference NormalForms.ty_size was not found` after moving declarations: a re-export keeps the short name, not the qualified one. First list what is named through the file: `git grep -ohE '\bNormalForms\.[a-z_]+' -- theories audit scripts`, not filtering on `.v`, since each line starts with its path. (2026-11-05)
- `make verify` fails in `audit/Dependent.v` after dropping an import from a row file: an audit prints a theorem after `Require`-ing another module that imported its module (`Sigma.sndRed` through `SigmaPair`). Grep the audit files for the module's name first. (2026-11-04)
- A definition's old shape in an error, compiling a scratch module that shadows a repository one (`Scratch.NbeFundMotive`): the repository file imported after it exports the original. Once a draft imports anything that builds on the changed module, edit it in `theories/` and build with dune. (2026-11-05)
- `Dependency cycle` from dune, using a lemma low in the import graph. Compute the target's import closure from the `Require` lines first (a short script over `theories/<Dir>/*.v`), and move the few lemmas that close the cycle. (2026-11-04)
- `E_refl` or `sat` breaks in every later proof: a C1a file that C1b's or C1c's files export (`Instances.v`, `Unifiers.v`) must `Import`, not `Export`, C1a's `Stability`, `Decision` or `Semantics`, and be exported after the system's own modules. (2026-10-21)
- A type error at a name that an import shadows: `fst`, `snd`, `inl`, `inr` in NumFuzz are term constructors, so write `Datatypes.fst`; importing `OpenInstances` brings `NormalForms.v`'s `nf_base` and `nf_loop` over `NfOf.v`'s, so write `NfOf.nf_base`. (2026-10-31)
- `cbool`, `cs1`, `cglue`, `ccanon` and other C3 or C1a names clash when restated in C4: C4's `Syntax.v` names its codes `cU`, `cbool`, `cs1`, `cpi`, `csigma`, `cpath`, `cglue`, `clift`, so C3's predicates are `cboolean` and `s1per`; `ccanon` is `FacesCanon.v`'s, which `Evaluation.v` uses. First `grep -rnw <name> theories/CartesianInterval theories/CartesianUniverses`. (2026-11-05)

## Grep and tooling

### Grep and search

- `git ls-files ... | xargs command grep ... 2>/dev/null` or `grep -rn NAME --include=*.v .` finds too little, with no error: `command` is a shell builtin that xargs cannot run, and the redirect hides that; the shell's `grep` wraps ugrep, which missed three of six files using a lemma. Before deleting or renaming, `git grep -lw NAME -- theories audit`, and try a name known to occur before trusting silence. (2026-11-05)
- `Search comp_eq (comp_shift _ _)` in the rocq-search skill, "The reference comp_eq was not found": it loads modules with `Require`, not `Import`. Qualify every name, or `rocq_start` a preamble of the system's imports and `rocq_query` from it. (2026-11-05)
- `Search has_ty ...`, "Abbreviation is not applied enough": `has_ty` and `dshift_ctx` are abbreviations. Search `(dctx (dup _) _)` in parentheses, or by name. (2026-10-31)
- A count of each name's uses finds a lemma used nowhere, not one used only by such a lemma. Count again after removing one. (2026-10-23)

### The standards script and `make verify`

- `standards: NAME is declared in more than one file`, after the full build: a lemma restated in one system, or a new name a file elsewhere in it already has. Run `About` on each name first, and `python3 scripts/check_standards.py` (seconds) after writing a file. An allowed pair is listed in `scripts/duplicate-exceptions.txt` with its reason: grep there before recording a finding, and a batch deleting one of the two also deletes its `name` line, since the check fails on a stale line. (2026-11-06)
- An `identical` line names the two files in path order; the other order fails as unlisted and stale at once. Removing a lemma can make a file identical to a variant's: diff it against every variant's file of that name, and add the pair with the group's count. Renaming a use in a listed file fails until its line goes and the count drops, and its header and ledger row stop saying "unchanged but for its imports". (2026-10-31)
- `make verify` exits 1 with only warnings, no `Error:`, while the map was being edited; run again at once, it exits 0. Edit no file while it runs, and when a build fails without `Error:`, run it once more before looking for a cause. (2026-11-04)

### Shell, scripts and scratch files

- A Bash call run in the background misreports `make verify`: ending in `( ... ) &`, it completes at once with no exit line in the log, the subshell going on or cut short; ending in `echo` or `tail`, it reports exit code 0 for a failed build, a task's status being its chain's last command. Run `make verify` as the command itself, with `run_in_background`, and read its status and log. (2026-11-06)
- "Unknown interpretation for notation _ / _", or a `Prop` "expected to have type nat", after a scripted edit: `/\` at the end of a line, in an unquoted heredoc or a non-raw Python string, loses its backslash and newline. Use `<<'EOF'` or `r'''...'''`, and grep for a lone `/` before spaces. (2026-11-01)
- `mkdir -p /tmp/d2 && ...` fails on a plain file another session left, silently skipping the chain. Use `mktemp -d`. (2026-11-05)
- "contains library <Name> and not library Loquat.<System>.<Name>": a scratch file compiled with only `-R <repository>/_build/default/theories Loquat` gets a bare name. Compile each with `-Q <scratch dir> Loquat.<System>` beside the `-R`; a copy of a module already in `_build` is then ambiguous, so draft only new modules this way. (2026-10-31)
- PDF rendering by the editor's reader fails: `pdftoppm` and `pdftotext` are not installed. Use `pypdfium2` through `uv run --with pypdfium2` until poppler is. (2026-10-21)

### The MCP server

- `rocq_check` on a body with `..`, "']' expected": it splits sentences there, though the tactic compiles. Write `apply L; try assumption; exact G`. (2026-10-23)
- `rocq_check`, "Forbidden command 'Cd'": it rejects the word in any case. Name hypotheses `Rd` or `Hd`. (2026-10-31)
- `rocq_check` reports `proof_finished: true`, "No goals remaining", for a body ending in `Abort.`, whatever goals remain. End a trial with `Qed.` (2026-10-31)
- A failed `rocq_check`'s `last_valid_state_id` has the commands before the failure already run, a `{` or a `rewrite` among them. Resume without repeating them. (2026-11-05)
- `rocq_check` output too long to read: a finished check returns every tactic from the root state, so lemma after lemma from one state repeats the file in each result, and several `Search`es in a body reached 161,055 characters and went to a file. For many short lemmas, compile a scratch copy; to search, use `rocq_query` with `max_results`. (2026-11-06)
- `rocq_start` without `force_restart` after a rebuild: new lemmas are "not found", and a changed definition is worse, with no error, goals computed from the old one, and a proof that then fails in the build. Use `force_restart` after any rebuild of an imported module. (2026-11-01)
- `rocq_start`, "File path must be within workspace", and its preamble refuses `Add LoadPath`. Pass the scratch file's text up to the target as the preamble. (2026-10-24)
- `rocq_step_multi`, `rocq_start` at a position, and `Show Existentials` print every goal or evar with its full context, over 20,000 characters on an induction over `teq_`. Focus one goal first (`- idtac.`), clear what the step does not use, or `Show` one by number. (2026-10-31)
- `rocq_start` with a proof in its preamble: a failing proof there still returns `success: true`, and the lemma is accepted unproved, which only `Print Assumptions` shows (a probe of `False` by `exact I`). Keep proofs out of a preamble, or run them with `rocq_check`, which reports the failure. (2026-11-06)
- `rocq_query`, reason `crashed`, with several commands in one `command`: it fails whole at the first name not in scope, or at `Print Instances.sat` (`Print Instances` is a command). Add the imports to its preamble, and `Check` under the qualifier `Instances`. (2026-11-05)

## C1c's evaluation model

- `apply`/`rle` at `vshift τ v σ`: that is `v (dcomp σ τ)`, so an eliminator at `σ` reads its scrutinee at `dcomp dvar σ`, and `vshift σ v` reads at the identity stage as `v (dcomp dvar σ)`. They agree only pointwise (`dsubst_id`), and with no functional extensionality a reading at one is not one at the other. Compare by `rrel_req` on a regular computation; take a hypothesis stated at `v θ` at `θ := dcomp dvar σ`, and move context and term with `dctx_ext` and `tm_dsubst_ext`. (2026-10-31)
- `Stability.entails_cshift_bot` goes from `phi` to its shift; the converse is `entails_unshift`. (2026-10-22)

## C2's completeness model and open computability

- `cper_r_sim` and `cper_l_sim` take the similarity from the new computation to the old, and move a relation only onto the renamed side: similarity has no converse (`csim_eval` makes a renamed term's evaluation similar to the term's, never back), and they are not cofinal, since closures and reflected neutrals hold renamed terms. Use `cper_csim_iff`, which goes both ways. (2026-10-23)
- Relations moved between a stage and its later stages are in `NbeLineStage.v` (`cper_dshift_later`, `cper_unshift`, `cper_l_wpath0`, `comp_eq_eval2`) and `NbeKanWhcom.v` (`wt_hyps_shift`). (2026-10-22)

## C4-SNe's evaluation

- `rdepth` reads a path type's line at `dscons (dvar 0) dvar`, a contraction, and readback at a fresh variable; they agree only along renamings, so a lemma about readback at a line needs `tren dvar T T`, which `evalty_rren` gives for every evaluated type. (2026-10-22)

## C3's and C4's evaluation

- `dcomp dvar t` does not convert to `t`, and needs `dcomp_id_l`; `dcomp t dvar` converts, by η, so a law at `dcomp sigma2 sigma` applies at `sigma := dvar` with no rewriting. (2026-11-05)
- `exists P' E', ...` as an induction hypothesis of an inductive family with its relations as indices gives no function of the stage, where a clause holds derivations with no renaming quantifier of its own (paths, Glue types). Give the parts as total relations, `gtot` and `etot`, by `glu_total`. (2026-11-05)
- A Kan predicate at stage `δ` (`ckan_at ... δ`) cannot coerce to a point `x` of a line over `δ`: no dimension at `δ` names `x`. Take it at `dscons x δ` for the line with the point skipped (`tm_dsubst (dup dshift) t`), as NbeKanIsEquivFun.v does. (2026-11-05)
- A `teq` across a code's `ccode_env`, or `rcof` at a reflected neutral: the environment a code's reading holds differs from the code's at fuel `0`, so is cofinal, not `ceenv`-equal (`teq_cof_lvl`), and `reflect m (TPi A B) ...` is `RNe` only from fuel 1, so cofinal, not equal, to the `RNe` family (`rcof_reflect_pi`). (2026-11-01)
- `vs1ind` reading the motive at `dscons (dvar 0) (dcomp dshift delta)`: the motive does not bind the loop's dimension. Every law up to stages held of the wrong stage; similarity was the first to fail. Under a dimension binder, read at `dscons (dvar 0) _` only what binds it. (2026-10-23)
- Laws up to stages, renaming and similarity do not test that equal terms read back alike: `norm` read `E_lift_pi`'s sides apart while they all held. Before stating a model's readback, compare `norm` on both sides of each equation, with neutral parts (`EvalExamples.v`). (2026-10-31)
- A term's value under a substitution is not below its value under an environment of the substitution's values at any single fuel offset: `lam t`'s closure evaluates the substitution's terms at every fuel it is applied at. `SubstOrder.v`'s order is graded by the fuel, and gluing passes down from environments at growing fuels (`rbelow`). Its environments move under a stage only when regular, so `EvalSubstOrder.v`'s laws assume regular values. (2026-10-31)
- At fuel `0` of an application or `s1ind`, prove the case at `S m` and take fuel `0` by `rglued_le` (`RBot` is below every reading). Pose a hypothesis's instance at fuel `n` after `destruct n`, or it reads at `S n`. (2026-11-01)
- `apply` or `eapply rcof_trans`, unify failure, between `cat (ccons x rho) m` and `econs (x m) (cat rho m)`: they agree at each index but are not convertible. State a lemma in the goal's form, and prove its `env_le` premise by `intros [| k]`. (2026-11-01)
- The fuel order says a lifted code costs one step more than its code (`eval_clift`), so comparing a run with its lifted run needs fuel `2n` against `n` (`LiftFuel.v`), not `n + 1`. (2026-11-01)
- `glued_fst_eval` does not unify with a hypothesis at `shape_of (equiv T B)`. Unfold `equiv` and `cbn [shape_of]` in a copy. Close shape equations by `f_equal` and `exact`. (2026-11-01)
- `cper_csim` rewrites from the right of `csim`, `cper_csim_r` from the left: a term read past `cs1envp`'s four entries is on the left of `csim_eval`, so a C3 `cper_r_sim` may become either. (2026-11-05)
- A `gl` at `TEl t` does not pass to the code's decoding at its own level: a code read at a later stage decodes to another type, related only by a derivation of the completeness model, whose level may be higher. `gl_el` returns a level, so `greif` takes `gl` at any level, and a case lifts its parts to the maximum with `glu_cumu` and `gl_cumu`. 2026-11-05.
- `exact (proj1 (teq_sim_lvl ...) true ...)` with `cclo_sim_dsubst_r`: "has type cclo_sim (ty_dsubst ?zeta ...) ... while it is expected to have type dclo true ...". `dclo true X .. A ..` is `cclo_sim X .. A ..`, the new closure first; to move from `ty_dsubst zeta A` at `delta` to `A` at `dcomp delta zeta`, pass `false`. A relation moves from `csim c d` by `cper_csim_r`, and to it by `cper_l_sim` (2026-11-05).

### Restating C3 in C4

- A C3 name may be in C4 with another statement, or another name. C3's `comp_eq_eval_shift` is C4's `comp_eq_shift_eval`, while C3's own of that name is not in C4, so copying it shadows C4's. C4's `ceenv_shift_ccons` is the other way round (`ceenv_sym _ _`). C3's `comp_eq_csim` and `req_rsim` have no counterpart: C4 moves along `comp_eq` by `s1per_ext`, `chcom_ext`, `s1parts_ext`. (2026-11-05)
- C3's `cper_ext` also moves environment and stage; C4's only the computations, so a call passing `Ee` and `dcomp_assoc` becomes `cper_eenv` then `cper_ext`. The `cteq` argument of C3's `cper_sym`, `cper_trans`, `cper_refl` and gluing lemmas is gone; they take `cereg`. (2026-11-01)
- C3's `csub_per_shift` is not in C4: `csem_shift` also asks the context valid and the hypotheses satisfied, which `proj1 (proj1 H)` reads off any `csem_tm_eq` premise; `com_tube_rel` and `com_adj_rel` take the context's validity. C4's `csub_per_kripke` asks `csctx` at the later stage, so a call at `dcomp dvar ...` needs `csctx_seq` with `dcomp_id_l`. (2026-11-05)
- C4's `cper_path_line` gives a path's lines only at later stages; `cper_path_at` gives them at the stage itself. (2026-11-01)
- C3's terms pass between `cper TS1 _ dvar` and `cper TS1 _ (dscons _ dvar)` by conversion, since its relation at the circle ignores its stage; C4's goes through `cper_s1_iff` both ways. (2026-11-05)
- `exact` of a rule at `unglue`: "cannot unify ... cunglue a rho delta ... and
  ceval (unglue a f g) rho delta". The evaluation is one fuel behind the
  computation the model names, so they agree only up to `ccof`: move along
  `ccof_eval_unglue` with `cper_l_ccof` or `cper_r_ccof` and `gl_model`
  (2026-11-06).

## C3's completeness model at the circle

- Two evaluations differing in both fuel and the terms their closures hold (`s1ind` whose branch is a redex against the `s1ind` of `l`) are neither cofinal nor similar. Meet them at a computation written by hand that reads the differing value directly (`NbeS1indBeta.v`'s `cs1w`): cofinal with one by `fuel_mono`, similar to the other by `eval_sim`, regular by `eval_vrel`, for `cper_l_ccof` and `cper_csim_r`. (2026-10-24)
- A composition at the circle is not cofinal, stage by stage, with its base or tube: a later stage can make its direction trivial or its cofibration true. Only tubes and bases are (`c1cof`); the composition is related by gluing at one stage (`cs1_glue`). (2026-10-23)
