# Source ledger: MLTTUnivalence

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## MLTTUnivalence

D4, D3 with univalence and propositional resizing assumed as variables
in the context. Its terms and judgments are D3's, imported from
`MLTTUniverses`; the axioms are written here, following the HoTT book
(Univalent Foundations Program, 2013). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `MLTTUnivalence/Axioms.v` | written | Written here, following the HoTT book (Univalent Foundations Program, Homotopy Type Theory: Univalent Foundations of Mathematics, first edition, 2013): equivalences as maps with contractible fibres (§4.4, Definition 4.4.1, p. 138); univalence as the contractibility of the type of equivalences out of a type, which is (v) of Theorem 5.8.4 (p. 175) for the family of equivalences, where the univalence axiom is its (iv), as p. 176 says, the theorem making the two equivalent; and propositional resizing (§3.5, p. 116) in the form of the paragraph after Axiom 3.5.5, every proposition of the larger universe equivalent to one of the smaller, where the axiom asks that the map from the propositions of the smaller universe to those of the larger be an equivalence: the half saying it is onto. The book's universes are cumulative and hold types; here they are Tarski universes, holding codes decoded by [El]. The definitions are LibLogRel.UnivalenceAxioms' at D3's terms, the lemmas proved by it from the laws of LibLogRel.Syntax.FormerLaws, which hold here by computation, and of LibLogRel.Syntax.PiLaws, given with D3's terms. |
| `MLTTUnivalence/AxiomsTyping.v` | written | Written here, following the HoTT book (Univalent Foundations Program, Homotopy Type Theory: Univalent Foundations of Mathematics, first edition, 2013), §§3.5 and 4.4 (pp. 116 and 138), for the statements of MLTTUnivalence.Axioms. Resizing there is stated as the paragraph after Axiom 3.5.5 puts it, not as the axiom, and univalence as (v) of Theorem 5.8.4, not as Axiom 2.10.3, over Tarski universes. The proofs are LibLogRel.UnivalenceAxiomsTyping's, given this system's formation of universes and decoding of codes. |
| `MLTTUnivalence/Decidability.v` | written | Written here, for the axioms of MLTTUnivalence.Axioms. |
| `MLTTUnivalence/Examples.v` | written | Written here, following the HoTT book (Univalent Foundations Program, Homotopy Type Theory: Univalent Foundations of Mathematics, first edition, 2013), §§3.5 and 4.4 (pp. 116 and 138), for the axioms of MLTTUnivalence.Axioms. Resizing there is stated as the paragraph after Axiom 3.5.5 puts it, not as the axiom, and univalence as (v) of Theorem 5.8.4, not as Axiom 2.10.3, over Tarski universes. |
| `MLTTUnivalence/Metatheory.v` | written | Written here, for the axioms of MLTTUnivalence.Axioms. |
| `MLTTUnivalence/Weakening.v` | written | Written here, for the axioms of MLTTUnivalence.Axioms. The statements are LibLogRel.UnivalenceAxiomsWeakening's at this system's terms and judgments, proved by it. |
