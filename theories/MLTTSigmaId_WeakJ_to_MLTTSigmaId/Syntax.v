(** The translation of D2-W's terms into D2's: [tIdElimComp A x P hr]
    becomes the reflexivity proof [tRefl P[tRefl A x .: x..] hr], and
    every other constructor is sent to its namesake. The translation
    commutes with renaming and substitution.

    Source: Written here.

    System: MLTTSigmaId_WeakJ_to_MLTTSigmaId. Layer: syntax.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.Weakening,
    MLTTSigmaId_WeakJ.Syntax.WeakeningLemmas, MLTTSigmaId.Syntax.All.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Weakening WeakeningLemmas.
From Loquat.MLTTSigmaId.Syntax Require Import All.

Module W := Loquat.MLTTSigmaId_WeakJ.AutoSubst.Ast.
Module WS := Loquat.MLTTSigmaId_WeakJ.AutoSubst.AstSubst.
Module WE := Loquat.MLTTSigmaId_WeakJ.AutoSubst.Extra.
Module WW := Loquat.MLTTSigmaId_WeakJ.Syntax.Weakening.
Module WWL := Loquat.MLTTSigmaId_WeakJ.Syntax.WeakeningLemmas.

Fixpoint tr (t : W.term) : term :=
  match t with
  | W.tRel n => tRel n
  | W.tSort s => tSort s
  | W.tProd A B => tProd (tr A) (tr B)
  | W.tLambda A t => tLambda (tr A) (tr t)
  | W.tApp f a => tApp (tr f) (tr a)
  | W.tNat => tNat
  | W.tZero => tZero
  | W.tSucc n => tSucc (tr n)
  | W.tNatElim P hz hs n => tNatElim (tr P) (tr hz) (tr hs) (tr n)
  | W.tEmpty => tEmpty
  | W.tEmptyElim P e => tEmptyElim (tr P) (tr e)
  | W.tSig A B => tSig (tr A) (tr B)
  | W.tPair A B a b => tPair (tr A) (tr B) (tr a) (tr b)
  | W.tFst p => tFst (tr p)
  | W.tSnd p => tSnd (tr p)
  | W.tId A x y => tId (tr A) (tr x) (tr y)
  | W.tRefl A x => tRefl (tr A) (tr x)
  | W.tIdElim A x P hr y e =>
      tIdElim (tr A) (tr x) (tr P) (tr hr) (tr y) (tr e)
  | W.tIdElimComp A x P hr =>
      tRefl (tr P)[tRefl (tr A) (tr x) .: (tr x)..] (tr hr)
  end.

Lemma tr_ren ξ t : tr (W.ren_term ξ t) = (tr t)⟨ξ⟩.
Proof.
  revert ξ; induction t; intros; cbn; f_equal; eauto.
  rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt4.
  now asimpl.
Qed.

Lemma tr_up σ : forall n, tr (WS.up_term_term σ n) = up_term_term (σ >> tr) n.
Proof.
  intros [|n]; cbn; [reflexivity|].
  unfold funcomp; now rewrite tr_ren.
Qed.

Lemma tr_up2 σ n :
  tr (WS.up_term_term (WS.up_term_term σ) n) = up_term_term (up_term_term (σ >> tr)) n.
Proof.
  rewrite tr_up; apply upExt_term_term; exact (tr_up σ).
Qed.

Lemma tr_subst σ t : tr (WS.subst_term σ t) = (tr t)[σ >> tr].
Proof.
  revert σ; induction t; intros; cbn; f_equal; eauto.
  all: rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt4.
  all: try (apply ext_term; intros n; unfold funcomp;
    first [apply tr_up2 | apply tr_up]).
  erewrite (ext_term _ _ (tr_up2 σ)).
  now asimpl.
Qed.

Lemma tr_subst1 (t a : W.term) : tr (t[a..]) = (tr t)[(tr a)..].
Proof.
  cbn; rewrite tr_subst; apply ext_term; intros [|n]; reflexivity.
Qed.

Lemma tr_subst2 (t a b : W.term) : tr (t[b .: a..]) = (tr t)[tr b .: (tr a)..].
Proof.
  cbn; rewrite tr_subst; apply ext_term; intros [|[|n]]; reflexivity.
Qed.

Lemma tr_shift (t : W.term) : tr (t⟨↑⟩) = (tr t)⟨↑⟩.
Proof. apply tr_ren. Qed.

Lemma tr_elimSuccHypTy P : tr (WE.elimSuccHypTy P) = elimSuccHypTy (tr P).
Proof.
  cbn; rewrite tr_ren, tr_subst; unfold elimSuccHypTy; do 3 f_equal.
  apply ext_term; intros [|n]; reflexivity.
Qed.

(** Contexts are translated pointwise. *)
Definition tr_ctx (Γ : list W.term) : context := List.map tr Γ.

Lemma tr_wk1 Γ A (t : W.term) :
  tr (t⟨@WW.wk1 Γ A⟩) = (tr t)⟨@wk1 (tr_ctx Γ) (tr A)⟩.
Proof. now rewrite WWL.wk1_ren_on, wk1_ren_on, tr_ren. Qed.

(** J's computation term at the natural numbers translates to [refl]. *)
Example tr_idElimComp_nat :
  tr (W.tIdElimComp W.tNat W.tZero W.tNat W.tZero) = tRefl tNat tZero.
Proof. reflexivity. Qed.
