(** Reducible lifts of D5's codes: the lift of reducibly equal codes of
    [U j] is reducibly equal at [U (S j)], and the decoding of a lift
    is reducibly convertible to the decoding of the code.

    Source: Written here. The universe's term relation records the
    lifts of its codes (Definition/Universe.v), so both follow from it
    and from cumulativity; the first is LibLogRel's
    LogRelIntroLiftProp.v's [RedTmEq_cLift_prop], instantiated at this
    system's relation.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Lift,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Cumulativity.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe.
From Loquat.LibLogRel Require LogRelIntroLiftProp.

Section Lift.
  Context `{GenericTypingProperties}.

  (** The lift of reducibly equal codes, at any level above that of its
      universe: LibLogRel's, at this relation. *)
  Theorem RedTmEq_cLift {l l' Γ j a a'} :
    S j < l' -> [Γ ||-<l> a ≅ a' : U j] ->
    [Γ ||-<l'> cLift a ≅ cLift a' : U (S j)].
  Proof.
    exact (LogRelIntroLiftProp.RedTmEq_cLift_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ hj c r => RedTmEq_U_intro hj c r)
      (fun _ _ _ _ _ n h => RedTmEq_U_code n h)
      (fun _ _ _ _ _ n m h => RedTmEq_U_El_lifts n m h)
      (fun _ _ _ _ _ hl h => RedTyEq_cumu hl h)).
  Qed.

  (** The decoding of a lift is reducibly convertible to the decoding of
      the code, at the level of the code's universe. *)
  Theorem RedTyEq_El_lift {l Γ j a a'} :
    [Γ ||-<l> a ≅ a' : U j] -> [Γ ||-<j> tEl (cLift a) ≅ tEl a'].
  Proof. exact (RedTmEq_U_El_lifts 1 0). Qed.

End Lift.
