(** Renaming and substitution of D5-Lvl's terms (part (l2) of
    docs/plans/d5-levels.md), and their commutation with LevelTerms.v's
    instance: an instance of a renamed term is the renamed instance
    ([pinst_pren]), and an instance of a substituted term is the
    instance substituted by the instances ([pinst_psubst]), each given
    a map of constants that commutes with the renaming or substitution;
    so weakening by a variable ([pinst_pren_shift]) and the substitution
    of the last variable ([pinst_psubst1]) commute with the instance
    with constants shifted past the variable.

    Source: Written here, following the scratch file `LevelVars.v` of
    the experiment docs/experiments/level-variables.md (its [inst_pren],
    [inst_psubst] and [inst_psubst1] on a fragment), extended to all of
    D5's formers and to constants, which that file left out.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.Levels Require Import LevelTerms.

(** * Renaming *)

Fixpoint pren (xi : nat -> nat) (t : pterm) : pterm :=
  match t with
  | pRel n => pRel (xi n)
  | pConst c es => pConst c es
  | pSort e => pSort e
  | pProd A B => pProd (pren xi A) (pren (upRen_term_term xi) B)
  | pLambda A t => pLambda (pren xi A) (pren (upRen_term_term xi) t)
  | pApp t u => pApp (pren xi t) (pren xi u)
  | pNat => pNat
  | pZero => pZero
  | pSucc t => pSucc (pren xi t)
  | pNatElim P hz hs n => pNatElim (pren (upRen_term_term xi) P) (pren xi hz) (pren xi hs) (pren xi n)
  | pEmpty => pEmpty
  | pEmptyElim P e => pEmptyElim (pren (upRen_term_term xi) P) (pren xi e)
  | pSig A B => pSig (pren xi A) (pren (upRen_term_term xi) B)
  | pPair A B a b => pPair (pren xi A) (pren (upRen_term_term xi) B) (pren xi a) (pren xi b)
  | pFst p => pFst (pren xi p)
  | pSnd p => pSnd (pren xi p)
  | pId A x y => pId (pren xi A) (pren xi x) (pren xi y)
  | pRefl A x => pRefl (pren xi A) (pren xi x)
  | pIdElim A x P hr y e =>
      pIdElim (pren xi A) (pren xi x) (pren (upRen_term_term (upRen_term_term xi)) P) (pren xi hr)
        (pren xi y) (pren xi e)
  | pUnit => pUnit
  | pTt => pTt
  | pBool => pBool
  | pTrue => pTrue
  | pFalse => pFalse
  | pBoolElim P ht hf b => pBoolElim (pren (upRen_term_term xi) P) (pren xi ht) (pren xi hf) (pren xi b)
  | pSum A B => pSum (pren xi A) (pren xi B)
  | pInl A B a => pInl (pren xi A) (pren xi B) (pren xi a)
  | pInr A B b => pInr (pren xi A) (pren xi B) (pren xi b)
  | pSumElim A B P hl hr t =>
      pSumElim (pren xi A) (pren xi B) (pren (upRen_term_term xi) P) (pren (upRen_term_term xi) hl)
        (pren (upRen_term_term xi) hr) (pren xi t)
  | pEl a => pEl (pren xi a)
  | pcU e j => pcU e j
  | pcNat e => pcNat e
  | pcEmpty e => pcEmpty e
  | pcProd a b => pcProd (pren xi a) (pren (upRen_term_term xi) b)
  | pcSig a b => pcSig (pren xi a) (pren (upRen_term_term xi) b)
  | pcId a x y => pcId (pren xi a) (pren xi x) (pren xi y)
  | pcUnit e => pcUnit e
  | pcBool e => pcBool e
  | pcSum a b => pcSum (pren xi a) (pren xi b)
  | pLift e1 e2 a => pLift e1 e2 (pren xi a)
  end.

Lemma iter_cLift_ren k xi a : ren_term xi (Nat.iter k cLift a) = Nat.iter k cLift (ren_term xi a).
Proof. induction k as [|k IH]; [reflexivity |]; rewrite !Nat.iter_succ; cbn; now rewrite IH. Qed.

Lemma iter_cLift_subst k sg a : subst_term sg (Nat.iter k cLift a) = Nat.iter k cLift (subst_term sg a).
Proof. induction k as [|k IH]; [reflexivity |]; rewrite !Nat.iter_succ; cbn; now rewrite IH. Qed.

(** Under a binder, constants that commute with a renaming commute with its lift. *)
Lemma kup_ren xi κ κ' : (forall c ls, ren_term xi (κ c ls) = κ' c ls) ->
  forall c ls, ren_term (upRen_term_term xi) (kup κ c ls) = kup κ' c ls.
Proof.
  intros Hk c ls; unfold kup; rewrite <- Hk, !renRen_term.
  apply extRen_term; intros n; reflexivity.
Qed.

Lemma pinst_pren s xi κ κ' t : (forall c ls, ren_term xi (κ c ls) = κ' c ls) ->
  pinst s κ' (pren xi t) = ren_term xi (pinst s κ t).
Proof.
  induction t in xi, κ, κ' |- *; intros Hk; cbn; rewrite ?iter_cLift_ren;
    try (symmetry; apply Hk);
    pose proof (kup_ren _ _ _ Hk) as Hk1; pose proof (kup_ren _ _ _ Hk1) as Hk2; f_equal; auto.
Qed.

(** * Substitution *)

Definition pup (tau : nat -> pterm) : nat -> pterm :=
  fun n => match n with 0 => pRel 0 | S n => pren S (tau n) end.

Fixpoint psubst (tau : nat -> pterm) (t : pterm) : pterm :=
  match t with
  | pRel n => tau n
  | pConst c es => pConst c es
  | pSort e => pSort e
  | pProd A B => pProd (psubst tau A) (psubst (pup tau) B)
  | pLambda A t => pLambda (psubst tau A) (psubst (pup tau) t)
  | pApp t u => pApp (psubst tau t) (psubst tau u)
  | pNat => pNat
  | pZero => pZero
  | pSucc t => pSucc (psubst tau t)
  | pNatElim P hz hs n => pNatElim (psubst (pup tau) P) (psubst tau hz) (psubst tau hs) (psubst tau n)
  | pEmpty => pEmpty
  | pEmptyElim P e => pEmptyElim (psubst (pup tau) P) (psubst tau e)
  | pSig A B => pSig (psubst tau A) (psubst (pup tau) B)
  | pPair A B a b => pPair (psubst tau A) (psubst (pup tau) B) (psubst tau a) (psubst tau b)
  | pFst p => pFst (psubst tau p)
  | pSnd p => pSnd (psubst tau p)
  | pId A x y => pId (psubst tau A) (psubst tau x) (psubst tau y)
  | pRefl A x => pRefl (psubst tau A) (psubst tau x)
  | pIdElim A x P hr y e =>
      pIdElim (psubst tau A) (psubst tau x) (psubst (pup (pup tau)) P) (psubst tau hr)
        (psubst tau y) (psubst tau e)
  | pUnit => pUnit
  | pTt => pTt
  | pBool => pBool
  | pTrue => pTrue
  | pFalse => pFalse
  | pBoolElim P ht hf b => pBoolElim (psubst (pup tau) P) (psubst tau ht) (psubst tau hf) (psubst tau b)
  | pSum A B => pSum (psubst tau A) (psubst tau B)
  | pInl A B a => pInl (psubst tau A) (psubst tau B) (psubst tau a)
  | pInr A B b => pInr (psubst tau A) (psubst tau B) (psubst tau b)
  | pSumElim A B P hl hr t =>
      pSumElim (psubst tau A) (psubst tau B) (psubst (pup tau) P) (psubst (pup tau) hl)
        (psubst (pup tau) hr) (psubst tau t)
  | pEl a => pEl (psubst tau a)
  | pcU e j => pcU e j
  | pcNat e => pcNat e
  | pcEmpty e => pcEmpty e
  | pcProd a b => pcProd (psubst tau a) (psubst (pup tau) b)
  | pcSig a b => pcSig (psubst tau a) (psubst (pup tau) b)
  | pcId a x y => pcId (psubst tau a) (psubst tau x) (psubst tau y)
  | pcUnit e => pcUnit e
  | pcBool e => pcBool e
  | pcSum a b => pcSum (psubst tau a) (psubst tau b)
  | pLift e1 e2 a => pLift e1 e2 (psubst tau a)
  end.

(** Under a binder, constants and variables that commute with a
    substitution commute with its lift. *)
Lemma kup_subst s sg tau κ κ' :
  (forall c ls, subst_term sg (κ c ls) = κ' c ls) -> (forall n, sg n = pinst s κ' (tau n)) ->
  (forall c ls, subst_term (up_term_term sg) (kup κ c ls) = kup κ' c ls) /\
  (forall n, up_term_term sg n = pinst s (kup κ') (pup tau n)).
Proof.
  intros Hk Hs; split.
  - intros c ls; unfold kup; rewrite <- Hk, renSubst_term, substRen_term.
    apply ext_term; intros n; reflexivity.
  - intros [|n]; [reflexivity |]; cbn.
    rewrite (pinst_pren s S κ' (kup κ')); [| reflexivity].
    unfold funcomp; rewrite Hs; reflexivity.
Qed.

Lemma pinst_psubst s sg tau κ κ' t :
  (forall c ls, subst_term sg (κ c ls) = κ' c ls) -> (forall n, sg n = pinst s κ' (tau n)) ->
  pinst s κ' (psubst tau t) = subst_term sg (pinst s κ t).
Proof.
  induction t in sg, tau, κ, κ' |- *; intros Hk Hs; cbn; rewrite ?iter_cLift_subst;
    try (symmetry; apply Hk); try (symmetry; apply Hs);
    destruct (kup_subst _ _ _ _ _ Hk Hs) as [Hk1 Hs1];
    destruct (kup_subst _ _ _ _ _ Hk1 Hs1) as [Hk2 Hs2]; f_equal; eauto.
Qed.

(** Weakening by one variable: constants shift past it. *)
Lemma pinst_pren_shift s κ t : pinst s (kup κ) (pren S t) = ren_term shift (pinst s κ t).
Proof. apply pinst_pren; reflexivity. Qed.

(** The substitution of the last variable. *)
Definition psubst1 (u t : pterm) : pterm :=
  psubst (fun n => match n with 0 => u | S n => pRel n end) t.

(** Substituting the last variable: [t] lives one binder deeper, where
    constants are shifted past it. *)
Lemma pinst_psubst1 s κ u t : pinst s κ (psubst1 u t) = (pinst s (kup κ) t)[(pinst s κ u)..].
Proof.
  apply pinst_psubst; [| intros [|n]; reflexivity].
  intros c ls; unfold kup; rewrite renSubst_term.
  apply idSubst_term; intros n; reflexivity.
Qed.
