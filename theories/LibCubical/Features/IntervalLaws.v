(** The laws of the feature pilot's interval that the stability of its
    judgments under cofibrations and under dimension substitutions
    reads, beyond those of [Interval.v]: a substitution at a variable,
    the lifted substitution at index 0, the shift as a variable, the
    substitution of the cofibrations the typing rules name, and three
    laws of entailment (a hypothesis is entailed, entailment is cut by
    a context entailing each hypothesis, and it is stable under
    substitution). A product takes it at C1a's or C1a-Conj's interval.

    Source: Written here, following C1a's [Syntax.v], [SyntaxLaws.v],
    [Entailment.v] and [Stability.v] (CartesianInterval) and C1a-Conj's
    [Entailment.v] and [Stability.v] (CartesianInterval_Conj), whose
    clauses, rules and lemmas these are, as C5's [CofStability.v] and
    [DimStability.v] (CartesianTarget) read them;
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (dimension substitution, p. 436) and §2.4 (cofibrations and their
    entailment, p. 439). Part (p4) of the reuse plan, version (ii): one
    module type per former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require List.
From Loquat.LibCubical.Features Require Export Interval.

Module Type IntervalLaws (Import I : Interval).
  Parameter Inline dsubst_dvar : forall sigma n, dsubst sigma (dvar n) = sigma n.
  Parameter Inline dup_0 : forall sigma, dup sigma 0 = dvar 0.
  Parameter Inline dshift_dvar : forall n, dshift n = dvar (S n).
  Parameter Inline csubst_ceq : forall sigma r r',
    csubst sigma (ceq r r') = ceq (dsubst sigma r) (dsubst sigma r').
  Parameter Inline csubst_cbot : forall sigma, csubst sigma cbot = cbot.
  Parameter Inline csubst_cor : forall sigma a b,
    csubst sigma (cor a b) = cor (csubst sigma a) (csubst sigma b).
  Parameter Inline entails_hyp : forall phi a, List.In a phi -> entails phi a.
  Parameter Inline entails_cut_all : forall psi b, entails psi b ->
    forall phi, (forall c, List.In c psi -> entails phi c) -> entails phi b.
  Parameter Inline entails_subst : forall phi a, entails phi a ->
    forall sigma, entails (List.map (csubst sigma) phi) (csubst sigma a).
End IntervalLaws.
