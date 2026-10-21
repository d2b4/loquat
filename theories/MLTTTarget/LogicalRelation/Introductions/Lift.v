(** Reducible lifts of D5's codes: the lift of reducibly equal codes of
    [U j] is reducibly equal at [U (S j)], and the decoding of a lift
    is reducibly convertible to the decoding of the code.

    Source: Written here. The universe's term relation records the
    lifts of its codes (Definition/Universe.v), so both follow from it
    and from cumulativity.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.Lift,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Cumulativity,
    MLTTTarget.LogicalRelation.Introductions.Universe, Stdlib.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Cumulativity.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe.

Section Lift.
  Context `{GenericTypingProperties}.

  (** The lift of reducibly equal codes, at any level above that of its
      universe. *)
  Theorem RedTmEq_cLift {l l' Γ j a a'} :
    S j < l' -> [Γ ||-<l> a ≅ a' : U j] ->
    [Γ ||-<l'> cLift a ≅ cLift a' : U (S j)].
  Proof.
    intros hj h; apply (RedTmEq_U_intro hj).
    - intros n; rewrite !lifts_cLift, Nat.add_succ_r.
      exact (RedTmEq_U_code (S n) h).
    - intros n m; rewrite !lifts_cLift.
      exact (RedTyEq_cumu (Nat.le_succ_diag_r j)
        (RedTmEq_U_El_lifts (S n) (S m) h)).
  Qed.

  (** The decoding of a lift is reducibly convertible to the decoding of
      the code, at the level of the code's universe. *)
  Theorem RedTyEq_El_lift {l Γ j a a'} :
    [Γ ||-<l> a ≅ a' : U j] -> [Γ ||-<j> tEl (cLift a) ≅ tEl a'].
  Proof. exact (RedTmEq_U_El_lifts 1 0). Qed.

End Lift.
