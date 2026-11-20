(** Sums' case of the fundamental lemma at the feature pilot's product
    of booleans and binary sums with their codes in the universes,
    without Π, over any model of its syntax as a parameter: each case
    of sums' rules taken from sums' module of the fundamental lemma, at
    the product's syntax and its types of the eliminator's branches,
    with no model restated.

    Source: Written here, following C5's [NbeFundamental.v]
    (CartesianTarget), its cases at sums' rules. Part (p4) of the reuse
    plan, version (ii): one module type per former.

    System: FeaturePilot_Modules. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Import FundamentalSum.
From Loquat.FeaturePilot_Modules Require Import Intervals BoolSumU.Syntax BoolSumU.Operations
  BoolSumU.Typing.

Module BoolSumU.
Import C1aConj Syntax.BoolSumU Operations.BoolSumU Typing.BoolSumU.

Module SumFundamental (Import M : BaseModel C1aConj ID BaseRow BD)
    (Import SM : SumModel C1aConj ID BaseRow BD M SumRow SD).
  Module Import FM := BaseMotives C1aConj ID BaseRow BD M.
  Module Import SF := SumFund C1aConj ID BaseRow BD M FM SumRow SD SM.

  (** The left injection of [true] is valid in the model. *)
  Example inl_true_valid phi Gamma :
    sty phi Gamma TBool -> shas phi Gamma ttrue TBool ->
    fv_has phi Gamma (tinl ttrue) (TSum TBool TBool).
  Proof. intros HA Ht; apply fund_T_inl; [exact HA | exact HA | split; assumption]. Qed.
End SumFundamental.

End BoolSumU.
