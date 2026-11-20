(** Constants renamed, and closed terms, of D5-Lvl (part (l3a) of
    docs/plans/d5-levels.md): the renaming of a term's constants
    ([pcren]), terms whose variables are below a bound ([pclosed]),
    kept closed by renaming constants and substituting levels
    ([pclosed_pcren], [pclosed_plsub]), on which a renaming that fixes
    the bound variables moves only the constants of an instance
    ([pinst_kren]), with the constants' terms renamed ([kren],
    [kren_add_S]).

    Source: Written here, following the scratch file `LevelSig.v` of
    the experiment docs/experiments/level-variables.md (batch 2), on
    LevelTerms.v's terms; [pinst_kren] is LevelTermSubst.v's
    [pinst_pren] at a renaming that fixes a closed term.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.Levels Require Import LevelTerms LevelTermSubst.

(** The constants of a term renamed by [f]: binders do not shift them. *)
Fixpoint pcren (f : nat -> nat) (t : pterm) : pterm :=
  match t with
  | pRel n => pRel n
  | pConst c es => pConst (f c) es
  | pSort e => pSort e
  | pProd A B => pProd (pcren f A) (pcren f B)
  | pLambda A t => pLambda (pcren f A) (pcren f t)
  | pApp t u => pApp (pcren f t) (pcren f u)
  | pNat => pNat
  | pZero => pZero
  | pSucc t => pSucc (pcren f t)
  | pNatElim P hz hs n => pNatElim (pcren f P) (pcren f hz) (pcren f hs) (pcren f n)
  | pEmpty => pEmpty
  | pEmptyElim P e => pEmptyElim (pcren f P) (pcren f e)
  | pSig A B => pSig (pcren f A) (pcren f B)
  | pPair A B a b => pPair (pcren f A) (pcren f B) (pcren f a) (pcren f b)
  | pFst p => pFst (pcren f p)
  | pSnd p => pSnd (pcren f p)
  | pId A x y => pId (pcren f A) (pcren f x) (pcren f y)
  | pRefl A x => pRefl (pcren f A) (pcren f x)
  | pIdElim A x P hr y e => pIdElim (pcren f A) (pcren f x) (pcren f P) (pcren f hr) (pcren f y) (pcren f e)
  | pUnit => pUnit
  | pTt => pTt
  | pBool => pBool
  | pTrue => pTrue
  | pFalse => pFalse
  | pBoolElim P ht hf b => pBoolElim (pcren f P) (pcren f ht) (pcren f hf) (pcren f b)
  | pSum A B => pSum (pcren f A) (pcren f B)
  | pInl A B a => pInl (pcren f A) (pcren f B) (pcren f a)
  | pInr A B b => pInr (pcren f A) (pcren f B) (pcren f b)
  | pSumElim A B P hl hr t => pSumElim (pcren f A) (pcren f B) (pcren f P) (pcren f hl) (pcren f hr) (pcren f t)
  | pEl a => pEl (pcren f a)
  | pcU e j => pcU e j
  | pcNat e => pcNat e
  | pcEmpty e => pcEmpty e
  | pcProd a b => pcProd (pcren f a) (pcren f b)
  | pcSig a b => pcSig (pcren f a) (pcren f b)
  | pcId a x y => pcId (pcren f a) (pcren f x) (pcren f y)
  | pcUnit e => pcUnit e
  | pcBool e => pcBool e
  | pcSum a b => pcSum (pcren f a) (pcren f b)
  | pLift e1 e2 a => pLift e1 e2 (pcren f a)
  end.

Lemma pinst_pcren s κ f t : pinst s κ (pcren f t) = pinst s (fun c => κ (f c)) t.
Proof.
  induction t in κ |- *; cbn; f_equal; auto.
Qed.

(** A term whose variables are below [d]. *)
Fixpoint pclosed (d : nat) (t : pterm) : Prop :=
  match t with
  | pRel n => n < d
  | pConst _ _ => True
  | pSort _ => True
  | pProd A B => pclosed d A /\ pclosed (S d) B
  | pLambda A t => pclosed d A /\ pclosed (S d) t
  | pApp t u => pclosed d t /\ pclosed d u
  | pNat => True
  | pZero => True
  | pSucc t => pclosed d t
  | pNatElim P hz hs n => pclosed (S d) P /\ pclosed d hz /\ pclosed d hs /\ pclosed d n
  | pEmpty => True
  | pEmptyElim P e => pclosed (S d) P /\ pclosed d e
  | pSig A B => pclosed d A /\ pclosed (S d) B
  | pPair A B a b => pclosed d A /\ pclosed (S d) B /\ pclosed d a /\ pclosed d b
  | pFst p => pclosed d p
  | pSnd p => pclosed d p
  | pId A x y => pclosed d A /\ pclosed d x /\ pclosed d y
  | pRefl A x => pclosed d A /\ pclosed d x
  | pIdElim A x P hr y e => pclosed d A /\ pclosed d x /\ pclosed (S (S d)) P /\ pclosed d hr /\ pclosed d y /\ pclosed d e
  | pUnit => True
  | pTt => True
  | pBool => True
  | pTrue => True
  | pFalse => True
  | pBoolElim P ht hf b => pclosed (S d) P /\ pclosed d ht /\ pclosed d hf /\ pclosed d b
  | pSum A B => pclosed d A /\ pclosed d B
  | pInl A B a => pclosed d A /\ pclosed d B /\ pclosed d a
  | pInr A B b => pclosed d A /\ pclosed d B /\ pclosed d b
  | pSumElim A B P hl hr t => pclosed d A /\ pclosed d B /\ pclosed (S d) P /\ pclosed (S d) hl /\ pclosed (S d) hr /\ pclosed d t
  | pEl a => pclosed d a
  | pcU _ _ => True
  | pcNat _ => True
  | pcEmpty _ => True
  | pcProd a b => pclosed d a /\ pclosed (S d) b
  | pcSig a b => pclosed d a /\ pclosed (S d) b
  | pcId a x y => pclosed d a /\ pclosed d x /\ pclosed d y
  | pcUnit _ => True
  | pcBool _ => True
  | pcSum a b => pclosed d a /\ pclosed d b
  | pLift _ _ a => pclosed d a
  end.

(** Renaming constants and substituting levels keep a term closed. *)
Lemma pclosed_pcren f d t : pclosed d (pcren f t) <-> pclosed d t.
Proof. induction t in d |- *; cbn; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5, ?IHt6; tauto. Qed.

Lemma pclosed_plsub th d t : pclosed d (plsub th t) <-> pclosed d t.
Proof. induction t in d |- *; cbn; rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5, ?IHt6; tauto. Qed.

Lemma up_ren_fix xi d : (forall n, n < d -> xi n = n) ->
  forall n, n < S d -> upRen_term_term xi n = n.
Proof. intros H [|n] Hn; cbn; [reflexivity |]; unfold funcomp; rewrite H by lia; reflexivity. Qed.

Lemma pren_closed xi d t : pclosed d t -> (forall n, n < d -> xi n = n) -> pren xi t = t.
Proof.
  induction t in xi, d |- *; cbn; intros Hc Hx;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; f_equal; eauto using up_ren_fix.
Qed.

(** The constants' terms, renamed by [ρ]. *)
Definition kren (ρ : nat -> nat) (κ : nat -> list nat -> term) : nat -> list nat -> term :=
  fun c ls => ren_term ρ (κ c ls).

(** A shift after a shift by [n] is a shift by [S n]. *)
Lemma kren_add_S n κ c ls : ren_term ↑ (kren (Nat.add n) κ c ls) = kren (Nat.add (S n)) κ c ls.
Proof. unfold kren; now asimpl. Qed.

(** A renaming that fixes the bound variables moves only the constants. *)
Lemma pinst_kren s κ ρ d t : pclosed d t -> (forall n, n < d -> ρ n = n) ->
  ren_term ρ (pinst s κ t) = pinst s (kren ρ κ) t.
Proof.
  intros Hc Hr; rewrite <- (pinst_pren s ρ κ (kren ρ κ)) by reflexivity.
  now rewrite (pren_closed _ _ _ Hc Hr).
Qed.
