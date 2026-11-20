# Source ledger: FeaturePilot_Classes

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## FeaturePilot_Classes

The products of the feature pilot, part (p4) of
[`../../plans/cubical-reuse.md`](../../plans/cubical-reuse.md), in its
version (i), one class per former: each product's closed syntax,
its instances of the classes under `LibCubical/FeatureClasses/`, and
the proofs that assemble each former's cases. Written here, following
C5's files (CartesianTarget) at the product's formers, whose rules
follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
"Syntax and models of Cartesian cubical type theory" (MSCS 31, 2021,
published version). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `FeaturePilot_Classes/Intervals.v` | written | The interval's instances at C1a's `Syntax.v` and `SyntaxLaws.v` and `Entailment.v` and at C1a-Conj's `Syntax.v` and `Entailment.v`, with the shift of dimension terms; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Classes/IntervalLaws.v` | written | The instances of the laws of the interval that the stability under cofibrations and dimension substitutions reads, at C1a's and C1a-Conj's interval: equations by computation, and `E_hyp` of their `Entailment.v` and `entails_cut_all` and `entails_subst` of their `Stability.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
| `FeaturePilot_Classes/BoolPiU/Syntax.v` | written | C5's `Syntax.v` at booleans, Π, the universes and their codes, over C1a-Conj; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Classes/BoolPiU/SyntaxLaws.v` | written | C5's `SyntaxLaws.v` at the same formers; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Classes/BoolPiU/SubstLaws.v` | written | C5's `SubstLaws.v` at the same formers, without the consequences C5 takes from LibCubical's `TermSubst.v` |
| `FeaturePilot_Classes/BoolPiU/Operations.v` | written | The definitions of C5's `Syntax.v` and `KanEquations.v` that its typing rules read, at the same formers, with examples |
| `FeaturePilot_Classes/BoolPiU/Typing.v` | written | C5's `Typing.v` at booleans, Π, the universes and their codes, without `E_com_U`, with an example derivation |
| `FeaturePilot_Classes/BoolPiU/Renaming.v` | written | C5's `judg_ren` and `has_ty_weaken` of `Renaming.v` at booleans, Π, the universes and their codes, under two facts of well-formed contexts as hypotheses, with an example |
| `FeaturePilot_Classes/BoolPiU/Fundamental.v` | written | C5's cases at Π's rules of `cfundamental` of `NbeFundamental.v`, at booleans, Π, the universes and their codes, over any model as a parameter, with an example |
| `FeaturePilot_Classes/BoolPiU/Stability.v` | written | C5's `judg_cof_le` of `CofStability.v` and `judg_dsubst` and `wf_ctx_dshift` of `DimStability.v` at booleans, Π, the universes and their codes, discharging the two hypotheses of the renaming, with its example without them; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
| `FeaturePilot_Classes/PiU/Syntax.v` | written | C5's `Syntax.v` at Π, the universes and Π's code, over C1a; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Classes/PiU/SyntaxLaws.v` | written | C5's `SyntaxLaws.v` at the same formers; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Classes/PiU/SubstLaws.v` | written | C5's `SubstLaws.v` at the same formers, without the consequences C5 takes from LibCubical's `TermSubst.v` |
| `FeaturePilot_Classes/PiU/Operations.v` | written | The definitions of C5's `Syntax.v` and `KanEquations.v` that its typing rules read, at the same formers, with examples |
| `FeaturePilot_Classes/PiU/Typing.v` | written | C5's `Typing.v` at Π, the universes and Π's code, without `E_com_U`, with an example derivation |
| `FeaturePilot_Classes/PiU/Renaming.v` | written | C5's `judg_ren` and `has_ty_weaken` of `Renaming.v` at Π, the universes and Π's code, under two facts of well-formed contexts as hypotheses, with an example |
| `FeaturePilot_Classes/PiU/Fundamental.v` | written | C5's cases at Π's rules of `cfundamental` of `NbeFundamental.v`, at Π, the universes and Π's code, over any model as a parameter, with an example |
| `FeaturePilot_Classes/PiU/Stability.v` | written | C5's `judg_cof_le` of `CofStability.v` and `judg_dsubst` and `wf_ctx_dshift` of `DimStability.v` at Π, the universes and Π's code, discharging the two hypotheses of the renaming, with its example without them; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
