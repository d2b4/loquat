# Plan: C2's Dec

The parts left of C2's Dec (`CartesianGlue/`), moved from the backlog
on 2026-10-23 with the owner's decision of that date
([decisions.md](../process/decisions.md)). Delete this file in the
batch that lands its last part. Each part leaves `make verify` green
and may split further; the parts landed are in
`git log -- theories/CartesianGlue`, and the decisions they rest on are
in `decisions.md`.

## Route

C1c's route, normalization by evaluation into a domain, with readback
directed by the type, by option (a) of the decision of 2026-10-22 on
C2's Dec: Glue types compared by their cofibration and base and, at
each face of the cofibration, by the instances of their parts. Parts
(d1) to (d5), (d6a), (d6b), (d6b4), (d6b5), (d6c1), (d6c2), (d6c3a), (d6c3b), (d6c3c), (d6c3d), (d6c4a), (d6c4b), (d6c5), (d6c6), (d6c7a), (d6c7b), (d6c7c), (d6c7d1), (d6c7d2), (d6c7d3), (d6c7d4a), (d6c7d4b), (d6c7d4c), (d6c7e), (d6c8a), (d6c8b), (d7a), (d7b), (d8a), (d8b) and (d8c) have landed: the domain,
evaluation and readback by fuel, the completeness model and its fundamental lemma,
completeness of readback up to the placeholders, readback writing the
part of a `glue` as the system of its readbacks at the faces (decision
of 2026-10-23 on readback), the decision of type equality from a
decider of term equality (`TypeDecision.v`), equality under
cofibration hypotheses from the instances at the faces
(`FaceDecision.v`), plain terms and their laws (`Plain.v`), the
inversion of typing at each head (`Inversion.v`, (d6b1)), the
erasure of placeholders with the representatives of readings and the
laws of their systems at one face (`Representatives.v`, (d6b2)), and
the uniqueness of representatives with equal erasures up to
judgmental equality (`Uniqueness.v`, (d6b3)), and normal forms as a
relation to the terms they are normal forms of, unique up to
judgmental equality (`NfOf.v`, `NfOfInv.v`, `NfOfCtx.v`, `SysFaces.v`,
`NfOfUnique.v`, (d6b4); decision of 2026-10-23, "normal forms as a
relation"), closed under renaming (`NfOfRen.v`), and the gluing's
clause at `bool` restated by it ((d6b5)). `Representatives.v` and
`Uniqueness.v` stay, audited, since removing headline theorems is the
owner's (rule 4 of `selecting-work.md`); their representatives and
uniqueness theorems are no longer on the route, but the laws of
systems and the lemmas on contexts and cofibrations they hold are
(`SysFaces.v`, `NfOfUnique.v`, `GluingReflection.v`).

## Parts left

- (d6c) Gluing for soundness, after C1c's `Gluing*.v` and in the order
  of its commits, relating a term to its reading through the relation
  of (d6b4), neutrals carrying their types. Soundness relates `glue a` to
  `glue (ccanon a)` by `faces_sound` and `faces_cover` (decision of
  2026-10-22 on how readback writes a Glue type's cofibration). Split:
  - (d6c1) the relation (`Gluing.v`), landed: at `bool` through a
    normal form the term is related to (since (d6b5)), at a Glue type by the type at the stage, as its
    `T` on its cofibration and by its `unglue` at `B` off it;
  - (d6c2) closure under judgmental equality and conversion (C1c's
    `GluingConv.v`), landed: one theorem, with a shape on each side;
  - (d6c3) renaming, glued types, reflection and reification (C1c's
    `GluingRenaming.v`, `GluingTypes.v`, `GluingReflection.v`), split:
    - (d6c3a) renaming (`GluingRenaming.v`), landed, with
      representatives closed under renaming;
    - (d6c3b) glued types (`GluingTypes.v`, `GluingTypeParts.v`), landed. At a Glue type, the
      syntactic cofibration and the closure's at the stage entail each
      other, which reflection off the cofibration needs for `E_unglue`
      to `unglue (ccanon a) f r`; the bases are
      glued; and where the cofibration holds, the parts are glued and
      the equivalence's function is glued to its value, which
      reification of an `unglue` needs at the stages where its reading
      applies that function (`vunglue_at`);
    - (d6c3c) reflection and reification (`GluingReflection.v`,
      `GluingReflectionLaws.v`), landed, by the relation of (d6b4): a
      term related to a neutral normal form is glued to the neutral's
      reflection, a variable at every stage, and a glued term is
      related to its readback. Off a Glue type's cofibration,
      reflection by `no_unglue` and reification by `nf_glue`, the
      system's entries reified at the term's instances at the faces;
    - (d6c3d) reification of types (`GluingReifyTy.v`, after C1c's
      `glue_reify_ty`), landed: a glued type free of Glue types is
      related to its readback by `nfty_of`, for the motives of `if` in
      (d6c5);
  - (d6c4) glued environments and judgments, and the rules of
    variables, `bool`, conversion, Π and Σ, split:
    - (d6c4a) glued environments, the semantic judgments and the rules
      of variables, `bool` and conversion (`GluingEnv.v`,
      `GluingSemantic.v`, after C1c's), landed; conversion by
      `glued_conv`, since equal types of C2 may differ in shape;
    - (d6c4b) the rules of Π and Σ (`GluingPiSigma.v`, after C1c's),
      landed;
  - (d6c5) the rules of paths, splits, `abort`, `if`, `glue` and
    `unglue`, split:
    - (d6c5a) paths, splits and `abort` (`GluingPaths.v`,
      `GluingCof.v`, after C1c's), landed;
    - (d6c5b) `if` (`GluingIf.v`, after C1c's), its motive free of
      Glue types, through the reification of types of (d6c3d), landed;
    - (d6c5c) `glue` and `unglue`, which C1c lacks (`GluingGlue.v`),
      landed;
  - (d6c6) glued substitutions, `com` at `bool`, similarity and the
    validity of a line, split:
    - (d6c6a) the gluing under similarity and glued substitutions
      (`GluingSim.v`, `GluingSubst.v`, after C1c's, with C1c's
      `SubstInstances.v` restated), landed;
    - (d6c6b) `com` at `bool` (`GluingComBool.v`, after C1c's), landed:
      each defined reading a normal form of the composition, the stuck
      `com` by `no_com`, so C1c's `ComFaces.v` is not restated;
    - (d6c6c) the validity of a line (`GluingValid.v`, after C1c's),
      landed, with a clause at Glue types: `T` valid under the
      cofibration, `B` valid, and the equivalence glued under the
      cofibration (decision of 2026-10-23);
  - (d6c7) `com` at path, Π, Σ and Glue lines, split:
    - (d6c7a) path lines (`GluingComPath.v`, C1c's unchanged over C2's
      terms), landed;
    - (d6c7b) Π lines (`GluingComPi.v`, C1c's unchanged over C2's
      terms), landed;
    - (d6c7c) Σ lines (`GluingComSigma.v`, C1c's unchanged over C2's
      terms, which `GluingComPi.v` imports), landed with (d6c7b);
    - (d6c7d) Glue lines, through `E_com_glue` and `com_glue`, by the
      clause at Glue types of `GluingValid.v`, each step of
      `ComGlue.v` glued as `ComGlueTyping.v` and the files it uses type
      it, with the rule of `com` at the lines it composes in taken as
      hypotheses; split:
      - (d6c7d1) the fibers of a Glue type's elements, the extension
        of a partial element of a contractible type, and the
        contraction an equivalence gives (`GluingFiber.v`, after
        `FiberTyping.v`), landed;
      - (d6c7d2) weak glue (`GluingFiber.v`, after
        `WeakGlueTyping.v`), landed with (d6c7d1);
      - (d6c7d3) the incoherent and the aligned compositions
        (`GluingComGlue.v`, after `ComGlueTyping.v`), landed with
        (d6c7d1), each glued given the rule of `com` at `B`, at the
        constant lines of `B⟨r'/z⟩` and of each fiber of `f⟨r'/z⟩`,
        and at the line of `T`'s filler where `∀z.α` holds;
      - (d6c7d4) the rule at a Glue line, split:
        - (d6c7d4a) evaluation reads the `com` as the `com` of `T` at
          the stages where the cofibration holds all along the line,
          and as `com_glue` elsewhere (`GluingComGlueRule.v`), landed:
          the rule at a valid Glue line given the rules at `T` under
          `∀z.α`, at the line of `T`'s filler there, at `B`, and at the
          constant lines of `B⟨r'/z⟩` and of the fibers;
        - (d6c7d4b) the validity `gkv` (`GluingValid.v`) indexed by the
          cofibrations its instance lives under and Kripke in them, so
          that it is closed under stronger cofibrations. A Glue line
          gives `T`'s validity under `α`, while the rule at `T` where
          `∀z.α` holds asks for it under `∀z.α`, and the Π and Σ
          clauses, which quantify over glued terms under the given
          cofibrations, make the present `gkv` not closed under
          stronger ones; `GluingComPath.v`, `GluingComSigma.v` and
          `GluingComPi.v` follow; landed (decision of 2026-10-23);
        - (d6c7d4c) the validity of the lines (d6c7d4a) asks for, and
          the rules at the constant lines of the fibers from those at
          Σ and path lines, so that (d6c7e) needs the rule only at
          lines smaller than the Glue line (`GluingComGlueValid.v`),
          landed, with the fibers taken only over glued points;
    - (d6c7e) the rule at every valid line, by induction on its size
      (`GluingCom.v`, after C1c's), with the case at Glue lines,
      landed;
  - (d6c8) the glued fundamental lemma, for plain terms, and
    soundness: each plain term related to its reading (C1c's
    `GluingFundamental.v`), split:
    - (d6c8a) the glued rule of Glue type formation
      (`GluingGlueType.v`), and glued substitutions (`GluingSubst.v`)
      indexed by the cofibrations their instance lives under, stronger
      than the instance of the source's, so that the motive at a Π or
      Σ type can extend one by a term glued under the stronger
      cofibrations `gkv`'s clauses quantify over (decision of
      2026-10-23 on `gkv`, its cost for (d6c8)), landed;
    - (d6c8b) the fundamental lemma, its motives asking that the term
      or type be plain, so that the motive of each `if` is free of Glue
      types (`GluingIf.v`), and its corollaries at the identity
      (`GluingFundamental.v`), landed.
- (d7) The decision of equality of plain terms, after C1c's
  `Decision.v` and `FaceDecision.v`, split:
  - (d7a) soundness of normalization for plain terms of plain types in
    plain contexts, by the normal-form relation, and the decision of
    their equality under no hypotheses (`Decision.v`, `SyntaxDec.v`),
    landed;
  - (d7b) `FaceDecision.v`'s and `TypeDecision.v`'s deciders taking a
    decider restricted to plain terms, for plain types, with plainness
    kept by instances at faces and by `whd`, landed; the Dec cell is
    partial (decision of 2026-10-23 on plain terms).
- (d8) The checker and its certificate, split (decision of 2026-10-23
  on the checker's fragment):
  - (d8a) the inversion of type equality under any hypotheses: heads
    read by `whd`, injectivity of Π and Σ types glued from prime faces,
    Glue types under prime hypotheses (`Primes.v`, `HypInversion.v`),
    landed;
  - (d8b) the checker's cases, after C1c's `CheckerCases.v` and
    `CheckerRules.v`, with `glue` checked and `unglue` inferred under
    absurd hypotheses or prime ones that do not entail their
    cofibration, inferred types plain (`CheckerCases.v`,
    `CheckerTypes.v`, `CheckerRules.v`, `CheckerIntro.v`,
    `CheckerGlue.v`), landed;
  - (d8c) the recursion over the fragment, which depends on the
    hypotheses at each subterm, and the decision of typing after C1c's
    `CheckerDecision.v` (`Checker.v`, `CheckerDecision.v`), landed;
  - (d8d) the certificate. LibCert's `PropDeciders` asks conversion
    decided on all its inputs and a fragment of types and terms that
    does not see the context, while C2 decides conversion for plain
    inputs and typing on a fragment that depends on the hypotheses; so
    LibCert gets a bundle whose domains are given (conversion's
    included, and the fragment's over the context), of which
    `PropDeciders` is the case of full conversion and a context-free
    fragment, and `Certificates/DecCubical.v` builds C2's from
    `Decision.v` and `CheckerDecision.v`.

## Why plain terms

Finding of 2026-10-23, planning (d6), which answered the open question
of the decision of 2026-10-23 on readback: a Glue type's parts in a
frozen `if` motive matter for soundness. With `x : Bool → Bool` and
`p : isEquiv (λz. z)` in the context and `i` free, let
`C(y) = Glue [i = 0 ↦ Bool, (λz. z, if y p p)] Bool`,
`C'(y) = Glue [i = 0 ↦ Bool, (λz. z, if (x true) p p)] Bool`,
`b = glue [i = 0 ↦ true] true`, `t = if_C (x true) b b` and
`u = if_C' (x true) b b`. Both have type `C(x true)`, and `unglue t`
and `unglue u` read back alike (the motives are read as
`TGlue (ccanon (i = 0)) TBool abort Bool`), but `E_if` asks for
`C ≡ C'`, which `glue_eq_inv` refutes, and no other rule relates them.
Reading a motive's partial type and equivalence at the faces, as (d5a)
reads a `glue`'s part, would need `cteq` to relate the equivalences as
elements of their types, which its Glue clause does not (it relates
their functions only), so that every law of `cteq` in (d3) and (d4)
would change.

So (d6) and (d7) are stated for plain terms, types and contexts, whose
`if` motives have no Glue type in their type structure. Kan
composition writes no `if`, so plain terms evaluate to plain neutrals.
Strengthening `cteq`'s Glue clause later can lift the hypothesis. The
hypotheses of plainness stay cheap to reverse until (d7) states the
cell.

## Waiting on this plan

C3's Cons and Dec follow C2's routes (decisions of 2026-10-22 on C2's
Cons and Dec), and C4's Norm restates C2's parts
([c4-norm.md](c4-norm.md)), so each starts once C2's corresponding
part has landed.
