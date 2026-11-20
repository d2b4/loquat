(** Π's case of the fundamental lemma at the feature pilot's product of
    Π with its code in the universes, without booleans, over any model of its syntax as a parameter: each case of
    Π's rules taken from Π's section of the fundamental lemma, at the
    product's syntax, with no model restated.

    Source: Written here, following C5's [NbeFundamental.v]
    (CartesianTarget), its cases at Π's rules. Part (p4) of the reuse
    plan, version (i): one class per former.

    System: FeaturePilot_Classes. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibCubical.FeatureClasses Require Import Fundamental.
From Loquat.FeaturePilot_Classes Require Import Intervals PiU.Syntax.

Module PiU.
Import C1a Syntax.PiU ClassFund.

Section PiFundamental.
Context {HM : BaseModel dim cof S.ty S.tm} {HPM : PiModel dim cof S.ty S.tm}.

(** The identity of the universe's elements is valid in the model. *)
Example lam_id_valid phi Gamma :
  sty phi Gamma (TU 0) -> sty phi (TU 0 :: Gamma) (TU 0) ->
  shas phi (TU 0 :: Gamma) (var 0) (TU 0) ->
  fv_has phi Gamma (lam (var 0)) (TPi (TU 0) (TU 0)).
Proof. intros HA HA' Hv; apply fund_T_lam; [exact HA | exact HA' | split; assumption]. Qed.
End PiFundamental.

End PiU.
