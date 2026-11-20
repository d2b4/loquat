(** Stability of the judgments of the feature pilot's product of
    booleans and binary sums with their codes in the universes under a
    change of the context of cofibrations and under the substitution of
    dimension terms: by induction over the judgments, each rule's case
    taken from its former's module of each stability. Its two instances
    that the renaming takes as hypotheses, a context well formed under
    one more cofibration and past a dimension binder, and with them the
    renaming's example without those hypotheses.

    Source: Written here, following C5's [CofStability.v] and
    [DimStability.v] (CartesianTarget), their [judg_cof_le] and
    [judg_dsubst] at these formers and the latter's [wf_ctx_dshift];
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.3 (p. 436) and
    §2.4 (p. 439). Part (p4) of the reuse plan, version (ii): one module
    type per former.

    System: FeaturePilot_Modules. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.Features Require Import CofStability CofStabilitySum DimStability
  DimStabilitySum.
From Loquat.FeaturePilot_Modules Require Import Intervals IntervalLaws BoolSumU.Syntax
  BoolSumU.Operations BoolSumU.Typing BoolSumU.Renaming.
Import ListNotations.

Module BoolSumU.
Import C1aConj Syntax.BoolSumU Operations.BoolSumU Typing.BoolSumU Renaming.BoolSumU.

Module IL := C1aConjLaws.

(** * Stability under cofibrations *)

Module Import CB := CofBase C1aConj ID IL BaseRow BD BaseJ.
Module BaseC := BaseCof C1aConj ID IL BaseRow BD BaseJ CB.
Module KanC := KanCof C1aConj ID IL BaseRow BD BaseJ CB KanRow KanJ.
Module BoolC := BoolCof C1aConj ID IL BaseRow BD BaseJ CB BoolRow BoolJ.
Module SumC := SumCof C1aConj ID IL BaseRow BD BaseJ CB SumRow SD SumJ.
Module UnivC := UnivCof C1aConj ID IL BaseRow BD BaseJ CB UnivRow UnivJ.
Module BoolCodeC := BoolCodeCof C1aConj ID IL BaseRow BD BaseJ CB BoolRow UnivRow
  BoolCodeRow BoolCodeJ.
Module SumCodeC := SumCodeCof C1aConj ID IL BaseRow BD BaseJ CB SumRow UnivRow
  SumCodeRow SumCodeJ.
Module KanBoolC := KanBoolCof C1aConj ID IL BaseRow BD BaseJ CB KanRow BoolRow KanBoolJ.
Module KanSumC := KanSumCof C1aConj ID IL BaseRow BD BaseJ CB KanRow SumRow KanSumJ.

Theorem judg_cof_le :
  (forall phi Gamma, wf_ctx phi Gamma -> cle_wf_ctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> cle_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> cle_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> cle_ty_eq phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> cle_tm_eq phi Gamma t u A).
Proof. apply judg_mut; intros; eauto 2 with cle_cases. Qed.

Corollary wf_ctx_cof_cons : RB.cof_stable.
Proof. intros phi a Delta H; exact (proj1 judg_cof_le _ _ H _ (cof_le_tl phi a)). Qed.

(** * Stability under dimension substitutions *)

Module Import DB := DimBase C1aConj ID IL BaseRow BD Pr L SL BaseJ.
Module BaseD := BaseDim C1aConj ID IL BaseRow BD Pr L SL BaseJ DB.
Module KanD := KanDim C1aConj ID IL BaseRow BD Pr L SL BaseJ DB KanRow KanJ.
Module BoolD := BoolDim C1aConj ID IL BaseRow BD Pr L SL BaseJ DB BoolRow BoolJ.
Module SumD := SumDim C1aConj ID IL BaseRow BD Pr L SL BaseJ DB SumRow SD SumJ.
Module UnivD := UnivDim C1aConj ID IL BaseRow BD Pr L SL BaseJ DB UnivRow UnivJ.
Module BoolCodeD := BoolCodeDim C1aConj ID IL BaseRow BD Pr L SL BaseJ DB BoolRow UnivRow
  BoolCodeRow BoolCodeJ.
Module SumCodeD := SumCodeDim C1aConj ID IL BaseRow BD Pr L SL BaseJ DB SumRow UnivRow
  SumCodeRow SumCodeJ.
Module KanBoolD := KanBoolDim C1aConj ID IL BaseRow BD Pr L SL BaseJ DB KanRow BoolRow
  KanBoolJ.
Module KanSumD := KanSumDim C1aConj ID IL BaseRow BD Pr L SL BaseJ DB KanRow SumRow KanSumJ.

Theorem judg_dsubst :
  (forall phi Gamma, wf_ctx phi Gamma -> ds_wf_ctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> ds_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> ds_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> ds_ty_eq phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> ds_tm_eq phi Gamma t u A).
Proof. apply judg_mut; intros; eauto 2 with ds_cases. Qed.

Corollary wf_ctx_dshift : RB.dshift_stable.
Proof. intros phi Delta H; exact (proj1 judg_dsubst _ _ H dshift). Qed.

(** The renaming's example, without its hypotheses. *)
Example inl_var_weakened_unconditional :
  has_ty [] [TU 0; TU 0] (tinl (var 1)) (TSum (TU 0) (TU 0)).
Proof. exact (inl_var_weakened wf_ctx_cof_cons wf_ctx_dshift). Qed.

End BoolSumU.
