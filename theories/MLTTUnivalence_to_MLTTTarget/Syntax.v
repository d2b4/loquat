(** The embedding of D3's terms, over which D4's judgments are stated,
    into D5's: every constructor is sent to its namesake, D3's
    constructors being among D5's. The embedding commutes with renaming
    and substitution, and sends D4's context of axioms [axioms n] to
    D5's.

    Source: Written here, following MLTTSigmaId_WeakJ_to_MLTTSigmaId's
    translation of D2-W's terms into D2's, without its one clause that
    is not a namesake.

    System: MLTTUnivalence_to_MLTTTarget. Layer: syntax.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers.
From Loquat.MLTTUniverses.Syntax Require Weakening WeakeningLemmas.
From Loquat.MLTTUnivalence Require Axioms.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Axioms.

Module D3 := Loquat.MLTTUniverses.AutoSubst.Ast.
Module D3S := Loquat.MLTTUniverses.AutoSubst.AstSubst.
Module D3E := Loquat.MLTTUniverses.AutoSubst.Extra.
Module D3W := Loquat.MLTTUniverses.Syntax.Weakening.
Module D3WL := Loquat.MLTTUniverses.Syntax.WeakeningLemmas.
Module D4A := Loquat.MLTTUnivalence.Axioms.

Fixpoint tr (t : D3.term) : term :=
  match t with
  | D3.tRel n => tRel n
  | D3.tSort s => tSort s
  | D3.tProd A B => tProd (tr A) (tr B)
  | D3.tLambda A t => tLambda (tr A) (tr t)
  | D3.tApp f a => tApp (tr f) (tr a)
  | D3.tNat => tNat
  | D3.tZero => tZero
  | D3.tSucc n => tSucc (tr n)
  | D3.tNatElim P hz hs n => tNatElim (tr P) (tr hz) (tr hs) (tr n)
  | D3.tEmpty => tEmpty
  | D3.tEmptyElim P e => tEmptyElim (tr P) (tr e)
  | D3.tSig A B => tSig (tr A) (tr B)
  | D3.tPair A B a b => tPair (tr A) (tr B) (tr a) (tr b)
  | D3.tFst p => tFst (tr p)
  | D3.tSnd p => tSnd (tr p)
  | D3.tId A x y => tId (tr A) (tr x) (tr y)
  | D3.tRefl A x => tRefl (tr A) (tr x)
  | D3.tIdElim A x P hr y e =>
      tIdElim (tr A) (tr x) (tr P) (tr hr) (tr y) (tr e)
  | D3.tEl A => tEl (tr A)
  | D3.cU l k => cU l k
  | D3.cNat l => cNat l
  | D3.cEmpty l => cEmpty l
  | D3.cProd A B => cProd (tr A) (tr B)
  | D3.cSig A B => cSig (tr A) (tr B)
  | D3.cId A x y => cId (tr A) (tr x) (tr y)
  | D3.cLift A => cLift (tr A)
  end.

Lemma tr_ren ξ t : tr (D3.ren_term ξ t) = (tr t)⟨ξ⟩.
Proof.
  revert ξ; induction t; intros; cbn; f_equal; eauto.
Qed.

Lemma tr_up σ : forall n, tr (D3S.up_term_term σ n) = up_term_term (σ >> tr) n.
Proof.
  intros [|n]; cbn; [reflexivity|].
  unfold funcomp; now rewrite tr_ren.
Qed.

Lemma tr_up2 σ n :
  tr (D3S.up_term_term (D3S.up_term_term σ) n) = up_term_term (up_term_term (σ >> tr)) n.
Proof.
  rewrite tr_up; apply upExt_term_term; exact (tr_up σ).
Qed.

Lemma tr_subst σ t : tr (D3S.subst_term σ t) = (tr t)[σ >> tr].
Proof.
  revert σ; induction t; intros; cbn; f_equal; eauto.
  all: rewrite ?IHt1, ?IHt2, ?IHt3, ?IHt4.
  all: try (apply ext_term; intros n; unfold funcomp;
    first [apply tr_up2 | apply tr_up]).
Qed.

Lemma tr_subst1 (t a : D3.term) : tr (t[a..]) = (tr t)[(tr a)..].
Proof.
  cbn; rewrite tr_subst; apply ext_term; intros [|n]; reflexivity.
Qed.

Lemma tr_subst2 (t a b : D3.term) : tr (t[b .: a..]) = (tr t)[tr b .: (tr a)..].
Proof.
  cbn; rewrite tr_subst; apply ext_term; intros [|[|n]]; reflexivity.
Qed.

Lemma tr_shift (t : D3.term) : tr (t⟨↑⟩) = (tr t)⟨↑⟩.
Proof. apply tr_ren. Qed.

Lemma tr_elimSuccHypTy P : tr (D3E.elimSuccHypTy P) = elimSuccHypTy (tr P).
Proof.
  cbn; rewrite tr_ren, tr_subst; unfold elimSuccHypTy; do 3 f_equal.
  apply ext_term; intros [|n]; reflexivity.
Qed.

(** Contexts are embedded pointwise. *)
Definition tr_ctx (Γ : list D3.term) : context := List.map tr Γ.

Lemma tr_wk1 Γ A (t : D3.term) :
  tr (t⟨@D3W.wk1 Γ A⟩) = (tr t)⟨@wk1 (tr_ctx Γ) (tr A)⟩.
Proof. now rewrite D3WL.wk1_ren_on, wk1_ren_on, tr_ren. Qed.

(** ** D4's axioms *)

(** The formers that LibLogRel.UnivalenceAxioms is stated over, at D3's
    terms, for D4's axioms in the files importing this one, and at
    D5's. *)
#[export] Hint Extern 0 (HasRel D3.term) => exact D3.tRel : typeclass_instances.
#[export] Hint Extern 0 (HasProd D3.term) => exact D3.tProd : typeclass_instances.
#[export] Hint Extern 0 (HasSig D3.term) => exact D3.tSig : typeclass_instances.
#[export] Hint Extern 0 (HasId D3.term) => exact D3.tId : typeclass_instances.
#[export] Hint Extern 0 (HasApp D3.term) => exact D3.tApp : typeclass_instances.
#[export] Hint Extern 0 (HasSort D3.term) => exact D3.tSort : typeclass_instances.
#[export] Hint Extern 0 (HasEl D3.term) => exact D3.tEl : typeclass_instances.
#[local] Hint Extern 0 (HasRel term) => exact tRel : typeclass_instances.
#[local] Hint Extern 0 (HasProd term) => exact tProd : typeclass_instances.
#[local] Hint Extern 0 (HasSig term) => exact tSig : typeclass_instances.
#[local] Hint Extern 0 (HasId term) => exact tId : typeclass_instances.
#[local] Hint Extern 0 (HasApp term) => exact tApp : typeclass_instances.
#[local] Hint Extern 0 (HasSort term) => exact tSort : typeclass_instances.
#[local] Hint Extern 0 (HasEl term) => exact tEl : typeclass_instances.

Lemma tr_UA l : tr (D4A.UA l) = Loquat.MLTTTarget.Axioms.UA l.
Proof. reflexivity. Qed.

Lemma tr_Resize l : tr (D4A.Resize l) = Loquat.MLTTTarget.Axioms.Resize l.
Proof. reflexivity. Qed.

Lemma tr_axioms n : tr_ctx (D4A.axioms n) = Loquat.MLTTTarget.Axioms.axioms n.
Proof.
  induction n as [|n IH]; [reflexivity|]; cbn; f_equal; f_equal; exact IH.
Qed.

Lemma tr_ua_axioms n : tr_ctx (D4A.ua_axioms n) = Loquat.MLTTTarget.Axioms.ua_axioms n.
Proof.
  induction n as [|n IH]; [reflexivity|]; cbn; f_equal; exact IH.
Qed.
