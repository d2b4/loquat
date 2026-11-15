(** Reducible eliminator of D5's identity types: J applied to reducible
    arguments.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Id.v at commit 9ca549d, its
    idElimPropCongRed and idElimCongRed; the eliminator's proof is
    LibLogRel's LogRelIntroIdElimProp.v, of which [RedTmEq_IdElim] is
    the instance at this relation.

    The file is D3's MLTTUniverses.LogicalRelation.Introductions.IdElim,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Symmetry
  Transitivity Reduction Neutral Conversion Inversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import Id.
From Loquat.LibLogRel Require LogRelIntroIdElimProp.

Section IdElim.
  Context `{GenericTypingProperties}.

  (** The relation at an identity type, as [IdRedTmEq] at the
      endpoints' type's relation. *)
  Lemma RedTmEq_Id_inv_ex {l Γ A x y e e'} :
    [Γ ||-<l> e ≅ e' : tId A x y] ->
    exists IA : IdRedTy Γ (tId A x y) (tId A x y),
      IdRedTy_tyL IA = A /\ IdRedTy_lhsL IA = x /\ IdRedTy_rhsL IA = y /\
      IdRedTmEq IA (IdRel l Γ A) e e'.
  Proof.
    intros he; pose proof he as [R [h _]].
    destruct (LogRel_Id_inv h) as [IA [RT [eT [ex [ey _]]]]].
    exists IA; split; [exact eT|split; [exact ex|split; [exact ey|]]].
    exact (RedTmEq_Id_inv IA eT ex ey he).
  Qed.

  (** LibLogRel's eliminator at this relation. *)
  Theorem RedTmEq_IdElim {l Γ A A' x x' P P' hr hr' y y' e e'} :
    [Γ ||-<l> A ≅ A'] -> [Γ ||-<l> x ≅ x' : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
    [Γ ,, A' ,, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |- P'] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
    (forall z z' f f', [Γ ||-<l> z ≅ z' : A] ->
      [Γ ||-<l> f ≅ f' : tId A x z] ->
      [Γ ||-<l> P[f .: z..] ≅ P'[f' .: z'..]]) ->
    [Γ ||-<l> hr ≅ hr' : P[tRefl A x .: x..]] ->
    [Γ ||-<l> y ≅ y' : A] -> [Γ ||-<l> e ≅ e' : tId A x y] ->
    [Γ ||-<l> tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..]].
  Proof.
    exact (LogRelIntroIdElimProp.RedTmEq_IdElim_prop RedTyEq RedTmEq
      (fun _ _ _ _ _ h => escape_RedTmEq h) (fun _ _ _ _ h => escape_RedTyEq h)
      (fun _ _ _ _ h => RedTyEq_sym h) (fun _ _ _ _ _ h h' => RedTyEq_trans h h')
      (fun _ _ _ _ h => RedTyEq_refl_l h) (fun _ _ _ _ _ h => RedTmEq_sym h)
      (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h') (fun _ _ _ _ _ h => RedTmEq_refl_l h)
      (fun _ _ _ _ _ _ h h' => RedTmEq_conv h h')
      (fun _ _ _ _ _ _ _ h r r' => RedTmEq_redSubst h r r')
      (fun _ _ _ _ _ h e e' t t' c => RedTmEq_neu h e e' t t' c)
      (fun _ _ _ _ _ _ _ h => RedTmEq_Id_inv_ex h)
      (fun _ _ _ _ _ _ _ IA eT ex ey hT he => RedTmEq_Id_intro IA eT ex ey hT he)
      (fun _ _ _ _ _ _ _ _ hA ht hu => RedTyEq_Id hA ht hu)
      (fun _ _ _ _ _ _ _ _ _ h w0 w1 c0 c1 h1 h2 h3 h4 => RedTmEq_refl_gen h w0 w1 c0 c1 h1 h2 h3 h4)
      (fun _ _ _ _ _ _ hA hx => RedTmEq_refl hA hx)
      (fun _ _ _ _ _ _ => eq_refl)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => convneu_IdElim)
      (fun _ _ _ _ _ _ _ _ => redtm_idElimRefl)
      (fun _ _ _ _ _ _ _ _ => redtm_idElim)).
  Qed.

End IdElim.
