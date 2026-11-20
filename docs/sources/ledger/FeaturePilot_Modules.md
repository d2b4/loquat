# Source ledger: FeaturePilot_Modules

Part of the [source ledger](../ledger.md), which explains the Kind
column.

## FeaturePilot_Modules

The products of the feature pilot, part (p4) of
[`../../plans/cubical-reuse.md`](../../plans/cubical-reuse.md), in its
version (ii), one module type per former: each product's closed
syntax, its rows of the module types under `LibCubical/Features/`, and
the proofs that assemble each former's cases. Written here, following
C5's files (CartesianTarget) at the product's formers, whose rules
follow Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
"Syntax and models of Cartesian cubical type theory" (MSCS 31, 2021,
published version). No code is adapted.

| File | Kind | Follows |
| --- | --- | --- |
| `FeaturePilot_Modules/Intervals.v` | written | The interval's rows at C1a's `Syntax.v` and `SyntaxLaws.v` and `Entailment.v` and at C1a-Conj's `Syntax.v` and `Entailment.v`, with the shift of dimension terms; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Modules/IntervalLaws.v` | written | The rows of the laws of the interval that the stability under cofibrations and dimension substitutions reads, at C1a's and C1a-Conj's interval: equations by computation, and `E_hyp` of their `Entailment.v` and `entails_cut_all` and `entails_subst` of their `Stability.v`; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
| `FeaturePilot_Modules/BoolPiU/Syntax.v` | written | C5's `Syntax.v` at booleans, Π, the universes and their codes, over C1a-Conj; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Modules/BoolPiU/SyntaxLaws.v` | written | C5's `SyntaxLaws.v` at the same formers; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Modules/BoolPiU/SubstLaws.v` | written | C5's `SubstLaws.v` at the same formers, without the consequences C5 takes from LibCubical's `TermSubst.v` |
| `FeaturePilot_Modules/BoolPiU/Operations.v` | written | The definitions of C5's `Syntax.v` and `KanEquations.v` that its typing rules read, at the same formers, with examples |
| `FeaturePilot_Modules/BoolPiU/Typing.v` | written | C5's `Typing.v` at booleans, Π, the universes and their codes, without `E_com_U`, with an example derivation |
| `FeaturePilot_Modules/BoolPiU/Renaming.v` | written | C5's `judg_ren` and `has_ty_weaken` of `Renaming.v` at booleans, Π, the universes and their codes, under two facts of well-formed contexts as hypotheses, with an example |
| `FeaturePilot_Modules/BoolPiU/Fundamental.v` | written | C5's cases at Π's rules of `cfundamental` of `NbeFundamental.v`, at booleans, Π, the universes and their codes, over any model as a parameter, with an example |
| `FeaturePilot_Modules/BoolPiU/Stability.v` | written | C5's `judg_cof_le` of `CofStability.v` and `judg_dsubst` and `wf_ctx_dshift` of `DimStability.v` at booleans, Π, the universes and their codes, discharging the two hypotheses of the renaming, with its example without them; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
| `FeaturePilot_Modules/BoolSumU/Syntax.v` | written | C5's `Syntax.v` at booleans, binary sums, the universes and their codes, over C1a-Conj; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Modules/BoolSumU/SyntaxLaws.v` | written | C5's `SyntaxLaws.v` at the same formers; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Modules/BoolSumU/SubstLaws.v` | written | C5's `SubstLaws.v` at the same formers, without the consequences C5 takes from LibCubical's `TermSubst.v` |
| `FeaturePilot_Modules/BoolSumU/Operations.v` | written | The definitions of C5's `Syntax.v` and `KanEquations.v` that its typing rules read, at the same formers, with examples |
| `FeaturePilot_Modules/BoolSumU/Typing.v` | written | C5's `Typing.v` at booleans, binary sums, the universes and their codes, without `E_com_U`, with an example derivation |
| `FeaturePilot_Modules/BoolSumU/Renaming.v` | written | C5's `judg_ren` and `has_ty_weaken` of `Renaming.v` at booleans, binary sums, the universes and their codes, under two facts of well-formed contexts as hypotheses, with an example |
| `FeaturePilot_Modules/BoolSumU/Fundamental.v` | written | C5's cases at sums' rules of `cfundamental` of `NbeFundamental.v`, at booleans, binary sums, the universes and their codes, over any model as a parameter, with an example |
| `FeaturePilot_Modules/BoolSumU/Stability.v` | written | C5's `judg_cof_le` of `CofStability.v` and `judg_dsubst` and `wf_ctx_dshift` of `DimStability.v` at booleans, binary sums, the universes and their codes, discharging the two hypotheses of the renaming, with its example without them; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
| `FeaturePilot_Modules/PiU/Syntax.v` | written | C5's `Syntax.v` at Π, the universes and Π's code, over C1a; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Modules/PiU/SyntaxLaws.v` | written | C5's `SyntaxLaws.v` at the same formers; Angiuli et al., MSCS 2021, §2.3 (p. 436) |
| `FeaturePilot_Modules/PiU/SubstLaws.v` | written | C5's `SubstLaws.v` at the same formers, without the consequences C5 takes from LibCubical's `TermSubst.v` |
| `FeaturePilot_Modules/PiU/Operations.v` | written | The definitions of C5's `Syntax.v` and `KanEquations.v` that its typing rules read, at the same formers, with examples |
| `FeaturePilot_Modules/PiU/Typing.v` | written | C5's `Typing.v` at Π, the universes and Π's code, without `E_com_U`, with an example derivation |
| `FeaturePilot_Modules/PiU/Renaming.v` | written | C5's `judg_ren` and `has_ty_weaken` of `Renaming.v` at Π, the universes and Π's code, under two facts of well-formed contexts as hypotheses, with an example |
| `FeaturePilot_Modules/PiU/Fundamental.v` | written | C5's cases at Π's rules of `cfundamental` of `NbeFundamental.v`, at Π, the universes and Π's code, over any model as a parameter, with an example |
| `FeaturePilot_Modules/PiU/Stability.v` | written | C5's `judg_cof_le` of `CofStability.v` and `judg_dsubst` and `wf_ctx_dshift` of `DimStability.v` at Π, the universes and Π's code, discharging the two hypotheses of the renaming, with its example without them; Angiuli et al., MSCS 2021, §2.3 (p. 436), §2.4 (p. 439) |
