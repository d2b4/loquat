# Univalence in C5

Done on 2026-11-19 in its two batches. Item 3 of the owner's
decision of 2026-11-18 (`../process/decisions.md`): two batches under
the rules for experiments, trying to type `ua` in C5
(`CartesianTarget/`) to price the least-known step of the consistency
route, with the outcome and its estimated cost recorded here.

## Question

D4's and D5's Cons under univalence go by translating them into C5
(owner decisions of 2026-11-16 and 2026-11-18). The translation must
send D5's univalence assumption, at each level `l`,
`Π (A : U l), isContr (Σ (B : U l), El A ≃ El B)`
(`LibLogRel/UnivalenceAxioms.v`), to a closed C5 term of its image.
No step of the route is less known than that one: C5 has Glue types,
equivalences and their codes, but no proof that its universe is
univalent. How much does it cost in C5?

Outcomes: if `ua` and the contractibility above are typed in C5 from
its present rules, the translation's univalence step costs only C5
terms and their typing, priced here in batches; if they need a rule C5
lacks, the note names the rule, and the route's plan adds it to C5
before the translation.

Left out: the translation itself (D5's other formers, its Id types into
C5's Swan identity types), the computation of transport along `ua`,
and resizing, which no constructive cubical model is known to validate
(the map's notes on C5). Budget: two batches.

## Batch 1: `ua` typed

`CartesianTarget/UaTyping.v` (165 lines) types Cohen, Coquand, Huber
and Mörtberg's path of an equivalence (arXiv 1611.02108v1, Example 8,
p. 14): for codes `a`, `b` of `U l` and `e : equiv (El a) (El b)`, the
line `i ↦ Glue [(i = 0) ↦ (a, e), (i = 1) ↦ (b, id)] b` is a code under
`i`, and `ua a b e := plam` of it is a path in `U l` from `a` to `b`
(`ua_typed`, closed under the global context). C5's Glue code
(`cglue`) takes one cofibration, so the paper's two faces are their
disjunction, with the code and the equivalence split over it
(`tsplit`); the identity equivalence is C5's `id_equiv`. No rule was
added.

Effort: one batch, about ten compiles of a scratch file. The proof is
plumbing: weakening by cofibrations (`judg_cof_le`), the two faces'
inconsistency by C1a-Conj's decision of entailment, conversion of the
equivalence's type by `equiv_eq`, and at each end the instance of the
line by `judg_dsubst`, `E_cglue_face` and `E_split_l`/`E_split_r`.
What surprised: nothing in C5 resisted; the only friction was
C1a-Conj's `conj` shadowing the Stdlib's (`docs/process/pitfalls.md`).

## Batch 2: the contractibility, priced

Done 2026-11-19, on a scratch file outside the repository (about 150
lines, five compiles), as a functor over LibCubical's
`WeakGlueTypingRow.WeakGlueJudgments` extended by C5's `E_glue`,
`E_glue_eta` and `E_or_r`, applied at C5's row.

What C5 already has. The paper's Lemma 5 operation (p. 12),
`contr p [φ ↦ u] = comp^i A [φ ↦ p.2 u i] p.1`, is LibCubical's
`contr_extend` (`ComGlue.v`), typed with its face by `FiberTypingRow.v`'s
`has_ty_contr_extend`; its Lemma 7 operation (p. 13) is `contr_extend`
at a fiber's contraction (`has_ty_equiv_contr`). Theorem 9's element
(p. 16), `b̃ = glue [φ ↦ t] (comp^i A [φ ↦ β i, ψ ↦ α i] u)`, is
LibCubical's `wglue` (`WeakGlueTypingRow.v`), which C5's Glue
composition uses, except that `wglue`'s tube on `ψ` is the constant
line at `unglue b`, equal to the base, where Theorem 9's is a path `α`
from `unglue b` to `u`.

What was typed. `wglue` with the tube on `ψ` a path: the premises of
its composition, its typing in the Glue type, and its face, equal to
`b` where `ψ` holds when the fiber element under `φ` extends `(b, α)`
there. Each proof is `WeakGlueTypingRow.v`'s for `wglue`, with the
constant tube's equations replaced by the path's ends (`E_papp0`,
`E_papp1`) and the face's step through `E_glue` and `E_glue_eta`. No
rule was added; the friction was only the row's module type, which
lists the rules its own proofs use and so lacks `E_glue` and
`E_glue_eta`.

D5's form. The paper proves the contractibility of
`(X : U) × Equiv X A` (Corollary 10, p. 16) and states that of
`(X : U) × Equiv A X` in Corollary 11's proof without a proof. D5's
assumption, `Σ (B : U l), El A ≃ El B`, has `A` on the left, so the
same proof does not give it: it needs the inverse of an equivalence
(that `Equiv A X` is a retract of `Equiv X A`), or the construction
redone with the Glue type's base on the other side.

The steps left, priced in batches, each from C5's present rules
(`com` and `fill`, the Glue type and code with their face, β and η
rules, `tsplit`, Π's and Σ's β and η, `idpair`), none needing a rule C5
lacks as far as the scratch and the rules' statements show:

- Theorem 9 landed: the element above, its path `α̃ = fill^i A [φ ↦ β
  i, ψ ↦ α i] u` by `FillTypingRow.v`, and `unglue b̃` equal to the
  composition by `E_unglue_beta`: one batch.
- Lemma 7's converse at `unglue`, a term of `isEquiv`: the operation at
  `ψ = ⊥` for the center and at `ψ = (i = 0) ∨ (i = 1)`, split as `ua`'s
  line is, for the contraction: one to two batches.
- Corollary 10: Lemma 5's converse at `C`, its total element a Glue
  code, the function `unglue` and the proof above, equal to the partial
  element on its face by `E_cglue_face`, `E_unglue_face` and Π's η; the
  proof of `isEquiv` must restrict to `f.2` there, which the paper's
  footnote 11 (p. 32) says a variant of Theorem 9's proof does, so that
  no proof that `isEquiv` is a proposition is needed: two batches.
- `A` on the left: inverse equivalences and the retract, three batches,
  the least certain.
- From C5's paths to its Swan identity types, in which D5's `isContr`
  and `≃` are to be translated: a path `p` is `idpair ⊥ p`, and the
  converse goes through `idJ`; two batches.

Verdict: the univalence step of the route costs C5 terms and their
typing alone, about nine to ten batches, of which the inverse
equivalences and the passage to identity types are the parts priced
from their statements rather than tried. The route's plan adds no rule
to C5 for it.
