(** Π's case of the fundamental lemma at the feature pilot's product of
    booleans and Π with their codes in the universes, over any model of its syntax as a parameter: each case of
    Π's rules taken from Π's module of the fundamental lemma, at the
    product's syntax, with no model restated.

    Source: Written here, following C5's [NbeFundamental.v]
    (CartesianTarget), its cases at Π's rules. Part (p4) of the reuse
    plan, version (ii): one module type per former.

    System: FeaturePilot_Modules. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Import Fundamental.
From Loquat.FeaturePilot_Modules Require Import Intervals BoolPiU.Syntax BoolPiU.Operations.

Module BoolPiU.
Import C1aConj Syntax.BoolPiU Operations.BoolPiU.

Module PiFundamental (Import M : BaseModel C1aConj ID BaseRow BD)
    (Import PM : PiModel C1aConj ID BaseRow BD M PiRow).
  Module Import FM := BaseMotives C1aConj ID BaseRow BD M.
  Module Import PF := PiFund C1aConj ID BaseRow BD M FM PiRow PM.

  (** The identity of the booleans is valid in the model. *)
  Example lam_id_valid phi Gamma :
    sty phi Gamma TBool -> sty phi (TBool :: Gamma) TBool ->
    shas phi (TBool :: Gamma) (var 0) TBool ->
    fv_has phi Gamma (lam (var 0)) (TPi TBool TBool).
  Proof. intros HA HA' Hv; apply fund_T_lam; [exact HA | exact HA' | split; assumption]. Qed.
End PiFundamental.

End BoolPiU.
