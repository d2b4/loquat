(** The laws of the feature pilot's interval that the stability of its
    judgments under cofibrations and under dimension substitutions
    reads, beyond those of [Interval.v]: a substitution at a variable,
    the lifted substitution at index 0, the shift as a variable, the
    substitution of the cofibrations the typing rules name, and three
    laws of entailment (a hypothesis is entailed, entailment is cut by
    a context entailing each hypothesis, and it is stable under
    substitution), the fields of a class over the interval's. A product
    gives its instance at C1a's or C1a-Conj's interval.

    Source: Written here, following C1a's [Syntax.v], [SyntaxLaws.v],
    [Entailment.v] and [Stability.v] (CartesianInterval) and C1a-Conj's
    [Entailment.v] and [Stability.v] (CartesianInterval_Conj), whose
    clauses, rules and lemmas these are, as C5's [CofStability.v] and
    [DimStability.v] (CartesianTarget) read them;
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution, p. 436) and §2.4 (cofibrations and their
    entailment, p. 439). Part (p4) of the reuse plan, version (i): one
    class per former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require List.
From Loquat.LibCubical.FeatureClasses Require Export Interval.

(** In a module of its own, since version (ii)'s module type and
    version (iii)'s record of these laws have the same names. *)
Module ClassIntervalLaws.

Class IntervalLaws (dim cof : Type) {HI : Interval dim cof} := {
  dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n;
  dup_0 : forall sigma, dup sigma 0 = dvar 0;
  dshift_dvar : forall n, dshift n = dvar (S n);
  csubst_ceq : forall sigma r r',
    csubst sigma (ceq r r') = ceq (dsubst sigma r) (dsubst sigma r');
  csubst_cbot : forall sigma, csubst sigma cbot = cbot;
  csubst_cor : forall sigma a b,
    csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b);
  entails_hyp : forall phi a, List.In a phi -> entails phi a;
  entails_cut_all : forall psi b, entails psi b ->
    forall phi, (forall c, List.In c psi -> entails phi c) -> entails phi b;
  entails_subst : forall phi a, entails phi a ->
    forall sigma, entails (List.map (csubst sigma) phi) (csubst sigma a) }.

End ClassIntervalLaws.
