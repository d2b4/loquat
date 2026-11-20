# Source ledger: FeaturePilot_Indexed

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## FeaturePilot_Indexed

The products of the feature pilot, part (p4) of
[`../../plans/cubical-reuse.md`](../../plans/cubical-reuse.md), in its
version (iii), one syntax indexed by a feature record: the interval's
values, and each product's feature set with its names defined at it,
over the syntax and laws under `LibCubical/FeatureIndexed/`. Written
here, following C5's files (CartesianTarget) at the product's formers,
whose rules follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
and Licata, "Syntax and models of Cartesian cubical type theory" (MSCS
31, 2021, published version). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `FeaturePilot_Indexed/Intervals.v` | written | The values of version (i)'s interval class at C1a's `Syntax.v`, `SyntaxLaws.v` and `Entailment.v` and at C1a-Conj's `Syntax.v` and `Entailment.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Indexed/IntervalLaws.v` | written | The values of the record of the interval's laws that the stability under cofibrations and dimension substitutions reads, at C1a's and C1a-Conj's interval: equations by computation, and `E_hyp` of their `Entailment.v` and `entails_cut_all` and `entails_subst` of their `Stability.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
| `FeaturePilot_Indexed/BoolPiU.v` | written | C5's `Syntax.v`, `SyntaxLaws.v`, `SubstLaws.v`, `Typing.v` (without `E_com_U`), `Renaming.v`, the two facts of contexts of `CofStability.v` and `DimStability.v` that discharge its hypotheses, and the cases at Π's rules of `NbeFundamental.v` at booleans, Π, the universes and their codes, over C1a-Conj; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
| `FeaturePilot_Indexed/PiU.v` | written | C5's `Syntax.v`, `SyntaxLaws.v`, `SubstLaws.v`, `Typing.v` (without `E_com_U`), `Renaming.v`, the two facts of contexts of `CofStability.v` and `DimStability.v` that discharge its hypotheses, and the cases at Π's rules of `NbeFundamental.v` at Π, the universes and Π's code, over C1a; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
| `FeaturePilot_Indexed/BoolSumU.v` | written | C5's `Syntax.v`, `SyntaxLaws.v`, `SubstLaws.v`, `Typing.v` (without `E_com_U`), `Renaming.v`, the two facts of contexts of `CofStability.v` and `DimStability.v` that discharge its hypotheses, and the cases at sums' rules of `NbeFundamental.v` at booleans, binary sums, the universes and their codes, over C1a-Conj, with examples of the operations of its `Syntax.v` that its typing rules read; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
