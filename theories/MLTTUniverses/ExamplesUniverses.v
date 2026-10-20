(** Examples of the judgments of D3 at the universes: the codes of ℕ,
    of a universe and of a function type, their decoding, the
    polymorphic identity, lifts of codes, and the reductions, normal
    forms and neutral conversion of decoding and lifts.

    Source: Written here, following the rules of the universes in
    MLTTUniverses.DeclarativeTyping.

    System: MLTTUniverses. Layer: specification.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.DeclarativeTyping,
    MLTTUniverses.DeclarativeInstances, Stdlib.

    License: MIT. *)

From Stdlib Require Import ssreflect.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import DeclarativeTyping DeclarativeInstances.
Import DeclarativeTypingData.

(** * Codes and decoding *)

(** The code of ℕ in the lowest universe, and the code of the lowest
    universe in the next. *)
Example ty_code_nat : [ ε |-[ de ] cNat 0 : U 0 ].
Proof. repeat econstructor. Qed.

Example ty_code_univ : [ ε |-[ de ] cU 1 0 : U 1 ].
Proof. repeat econstructor. Qed.

Example ty_code_arr : [ ε |-[ de ] cProd (cNat 0) (cNat 0) : U 0 ].
Proof. repeat econstructor. Qed.

(** A code decodes to a type. *)
Example wf_el_code : [ ε |-[ de ] tEl (cProd (cNat 0) (cNat 0)) ].
Proof. repeat econstructor. Qed.

Example conv_el_prod :
  [ ε |-[ de ] tEl (cProd (cNat 0) (cNat 0)) ≅ tProd (tEl (cNat 0)) (tEl (cNat 0)) ].
Proof. repeat econstructor. Qed.

Example conv_el_univ : [ ε |-[ de ] tEl (cU 1 0) ≅ U 0 ].
Proof. repeat econstructor. Qed.

(** The polymorphic identity at the lowest universe. *)
Example ty_poly_id :
  [ ε |-[ de ] tLambda (U 0) (tLambda (tEl (tRel 0)) (tRel 0))
      : tProd (U 0) (tProd (tEl (tRel 0)) (tEl (tRel 1))) ].
Proof.
  assert [ |-[ de ] ε ,, U 0 ] by repeat econstructor.
  assert [ ε ,, U 0 |-[ de ] tRel 0 : U 0 ]
    by (refine (wfVar (decl := (U 0)⟨↑⟩) _ (in_here ε (U 0))) ; tea).
  apply wfTermLam ; [repeat econstructor|].
  apply wfTermLam ; [now econstructor|].
  refine (wfVar (decl := (tEl (tRel 0))⟨↑⟩) _ (in_here _ _)).
  econstructor ; tea.
  now econstructor.
Qed.

(** * Lifts *)

Example ty_lift : [ ε |-[ de ] cLift (cNat 0) : U 1 ].
Proof. repeat econstructor. Qed.

Example conv_lift_nat : [ ε |-[ de ] cLift (cNat 0) ≅ cNat 1 : U 1 ].
Proof. repeat econstructor. Qed.

(** Decoding forgets the lift of a variable. *)
Example conv_el_lift :
  [ ε ,, U 0 |-[ de ] tEl (cLift (tRel 0)) ≅ tEl (tRel 0) ].
Proof.
  eapply (TypeElLift (l := 0)).
  refine (wfVar (decl := (U 0)⟨↑⟩) _ (in_here ε (U 0))).
  repeat econstructor.
Qed.

(** * Reduction and normal forms *)

Example red_el_prod :
  [ tEl (cProd (cNat 0) (cNat 0)) ⤳ tProd (tEl (cNat 0)) (tEl (cNat 0)) ].
Proof. constructor. Qed.

Example red_lift_prod :
  [ cLift (cProd (tRel 0) (cNat 0)) ⤳ cProd (cLift (tRel 0)) (cLift (cNat 0)) ].
Proof. constructor. Qed.

Example red_el_lift : [ tEl (cLift (tRel 0)) ⤳ tEl (tRel 0) ].
Proof. apply elLift ; constructor. Qed.

Example whne_el : whne (tEl (tRel 0)).
Proof. now repeat constructor. Qed.

Example whne_lift : whne (cLift (tRel 0)).
Proof. repeat constructor. Qed.

(** The decoding of a lifted variable reduces, so it is not neutral. *)
Example not_whne_el_lift : whne (tEl (cLift (tRel 0))) -> False.
Proof. intros H ; inversion H ; discriminate. Qed.

Example whnf_code : whnf (cProd (tRel 0) (cNat 0)).
Proof. constructor. Qed.

Example neu_conv_lift :
  [ ε ,, U 0 |-[ de ] cLift (tRel 0) ~ cLift (tRel 0) : U 1 ].
Proof.
  refine (neuConvLift _ (l := 0) _).
  refine (neuConvConv _ (A := (U 0)⟨↑⟩) _ _).
  - refine (neuConvRel _ (U 0)⟨↑⟩ 0 _ (in_here ε (U 0))).
    repeat econstructor.
  - repeat econstructor.
Qed.
