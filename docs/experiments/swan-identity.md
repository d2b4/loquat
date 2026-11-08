# Swan's identity type in Cartesian cubical type theory

The experiment of the map's "Experiments" section, owner request of
2026-10-23, its scope decided the same day (decisions.md). Until its
last part lands, this file holds its plan; that part replaces the plan
by the note that `README.md` describes.

## Question

Angiuli et al. adapt Swan's identity types with judgmental J (arXiv
1808.00915v1) to Cartesian cubes (MSCS 2021, published version, §2.16,
pp. 453–455). For that section only they add three rules for
cofibrations (p. 454): interprovable cofibrations are equal, and two
that close cofibrations under conjunction, an introduction and an
elimination into any judgment. C1a's cofibrations have equality,
disjunction and ∀, but no conjunction. Can C1a's cofibrations take
those rules, keeping weakening, substitution, cut, soundness for the
cube model, and a decision of entailment complete for that model, and
at what cost to C1a's decision?

- If they can, C5's identity type is built by Swan's construction as
  §2.16 states it, over C1a's cofibrations extended by the rules, and
  C5's plan says whether C1a itself takes them or C5 states its own.
- If they cannot, C5's identity type is built another way (the map's
  C5 note names the other routes), before C5's Spec.

Budget: six batches; three parts are planned, (s1) to (s3), of which
(s1) is in `git log`.

## The small system

C1a-Conj (`theories/CartesianInterval_Conj/`): C1a's dimension terms
and their laws, cofibrations of its own with conjunction, C1a's rules
for entailment with the introduction and elimination of conjunction,
and the equality of cofibrations defined as interprovability, the
paper's one rule for it.

It leaves out, so the result does not show them:

- Identity types themselves, their J and their Kan operation, and so
  cofibrations as parts of terms: whether C5's normal forms of an
  element `(α, p)` need a canonical cofibration, or compare
  cofibrations by the decision of their equality, is not tested.
- The face lattice, unifiers of faces and systems that C1b to C4 build
  on C1a (`Faces.v`, `Unifiers.v`, `FaceSystems.v`): only entailment
  and its decision are restated.

## Parts

- (s2) Dec: normal forms as disjunctions of conjunctions of equations,
  interderivable with the cofibration; the decision of entailment by
  the unifier of each choice of conjuncts of the hypotheses, sound and
  complete for the cube model; the decision of the equality of
  cofibrations; a certificate in `Certificates`.
- (s3) This file's note: measures against C1a's files, what broke, the
  verdict, and the map's C5 note and experiment entry updated.
