(** Validity of the computation rules of D5's lifts: the lift of each
    code is valid-equal to the code of the next universe whose parts
    are the lifts of its parts.

    Source: Written here. LogRel-Coq's universes are à la Russell and
    have no lifts; the proofs follow its use of weak-head expansion for
    computation rules (theories/Validity/Introductions/Nat.v at commit
    9ca549d, natElimZeroValid). The theorems are instances of
    LibLogRel's ValidityIntroLiftCodesProp, at D5's terms and relation.

    The file is D3's MLTTUniverses.Validity.Introductions.LiftCodes,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Conversion Symmetry Transitivity Cumulativity.
From Loquat.MLTTTarget.Validity Require Import Validity Expansion.
From Loquat.MLTTTarget.Validity.Introductions Require Import
  Universe Nat Empty Pi Sigma Id Decoding.
From Loquat.LibLogRel Require ValidityIntroLiftCodesProp.

Section LiftCodes.
  Context `{GenericTypingProperties}.

  (** The relation's laws, the validity lemmas and the reductions that
      the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').
  Local Notation h_tytrans := (fun _ _ _ _ _ _ h h' => RedTyEq_trans h h').
  Local Notation h_tycumu := (fun _ _ _ _ _ hl h => RedTyEq_cumu hl h).
  Local Notation h_tmcumu := (fun _ _ _ _ _ _ hl h => RedTmEq_cumu hl h).
  Local Notation h_esctm := (fun _ _ _ _ _ h => escape_RedTmEq h).
  Local Notation v_red := (fun _ _ _ _ _ _ _ h htu hr => VTmEq_red_l h htu hr).
  Local Notation v_lift := (fun _ _ _ _ _ _ hl h => VTmEq_cLift hl h).
  Local Notation v_El_lift := (fun _ _ _ _ _ h => VTyEq_El_lift h).
  Local Notation v_fam :=
    (fun _ _ _ _ _ _ _ _ _ _ ha hb h h' hσ => VTmEq_codeFam_ty ha hb h h' hσ).

  (** ** Codes without parts *)

  Theorem VTmEq_cLift_cU {l Γ j k} :
    [||-v Γ] -> k < j -> S j < l ->
    [Γ ||-v<l> cLift (cU j k) ≅ cU (S j) k : U (S j)].
  Proof.
    exact (ValidityIntroLiftCodesProp.VTmEq_Lift_code_U_prop (Sort := tSort)
      (FLaws := FormerLaws_term) (Lift := cLift) cU (fun _ _ => eq_refl) (fun _ _ _ => eq_refl)
      (fun _ _ _ w hk => redtm_liftU w hk) RedTyEq RedTmEq
      (fun _ _ _ _ h hk hj => VTmEq_cU h hk hj) v_red).
  Qed.

  Theorem VTmEq_cLift_cNat {l Γ j} :
    [||-v Γ] -> S j < l -> [Γ ||-v<l> cLift (cNat j) ≅ cNat (S j) : U (S j)].
  Proof.
    exact (ValidityIntroLiftCodesProp.VTmEq_Lift_code_Nat_prop (Sort := tSort)
      (FLaws := FormerLaws_term) (Lift := cLift) cNat (fun _ _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ w => redtm_liftNat w) RedTyEq RedTmEq (fun _ _ _ h hj => VTmEq_cNat h hj) v_red).
  Qed.

  Theorem VTmEq_cLift_cEmpty {l Γ j} :
    [||-v Γ] -> S j < l ->
    [Γ ||-v<l> cLift (cEmpty j) ≅ cEmpty (S j) : U (S j)].
  Proof.
    exact (ValidityIntroLiftCodesProp.VTmEq_Lift_code_Empty_prop (Sort := tSort)
      (FLaws := FormerLaws_term) (Lift := cLift) cEmpty (fun _ _ => eq_refl)
      (fun _ _ => eq_refl) (fun _ _ w => redtm_liftEmpty w) RedTyEq RedTmEq
      (fun _ _ _ h hj => VTmEq_cEmpty h hj) v_red).
  Qed.

  (** ** Codes with parts *)

  Theorem VTmEq_cLift_cProd {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] -> S j < l ->
    [Γ ||-v<l> cLift (cProd a b) ≅ cProd (cLift a) (cLift b) : U (S j)].
  Proof.
    exact (ValidityIntroLiftCodesProp.VTmEq_Lift_code_Prod_prop (up_subst_fun := up_term_term)
      (Sort := tSort) (FLaws := FormerLaws_term) (El := tEl) (Lift := cLift) cProd
      (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ _ tya tyb => redtm_liftProd tya tyb)
      RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_tytrans
      (fun _ _ _ _ _ _ _ ha hb hj => VTmEq_cProd ha hb hj) v_lift v_El_lift v_fam v_red).
  Qed.

  Theorem VTmEq_cLift_cSig {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] -> S j < l ->
    [Γ ||-v<l> cLift (cSig a b) ≅ cSig (cLift a) (cLift b) : U (S j)].
  Proof.
    exact (ValidityIntroLiftCodesProp.VTmEq_Lift_code_Sig_prop (up_subst_fun := up_term_term)
      (Sort := tSort) (FLaws := FormerLaws_term) (El := tEl) (Lift := cLift) cSig
      (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ _ tya tyb => redtm_liftSig tya tyb)
      RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_tytrans
      (fun _ _ _ _ _ _ _ ha hb hj => VTmEq_cSig ha hb hj) v_lift v_El_lift v_fam v_red).
  Qed.

  Theorem VTmEq_cLift_cId {l Γ j a x y} :
    [Γ ||-v<l> a : U j] -> [Γ ||-v<j> x : tEl a] -> [Γ ||-v<j> y : tEl a] ->
    S j < l -> [Γ ||-v<l> cLift (cId a x y) ≅ cId (cLift a) x y : U (S j)].
  Proof.
    exact (ValidityIntroLiftCodesProp.VTmEq_Lift_code_Id_prop (Sort := tSort)
      (FLaws := FormerLaws_term) (El := tEl) (Lift := cLift) cId (fun _ _ => eq_refl)
      (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
      (fun _ _ _ _ _ tya tyx tyy => redtm_liftId tya tyx tyy) RedTyEq RedTmEq
      h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_tytrans h_tycumu h_tmcumu h_esctm
      (fun _ _ _ _ _ _ _ _ _ ha hx hy hj => VTmEq_cId ha hx hy hj) v_lift v_El_lift v_red).
  Qed.

End LiftCodes.
