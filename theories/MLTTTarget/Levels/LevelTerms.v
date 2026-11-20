(** Terms with universe levels, for D5-Lvl (part (l2) of
    docs/plans/d5-levels.md): D5's terms with level expressions in
    place of D5's numbers ([pSort], [pcU] and the codes of the base
    types), a lift across a gap [pLift e1 e2 a] in place of [cLift],
    and a constant [pConst c es] used at level expressions. A term's
    instance at an assignment [s] of numbers to the level variables
    ([pinst]) is a term of D5: a level is its value, a lift across a gap
    is that many [cLift]s, and a constant at levels [ls] is [κ c ls],
    a term that a map [κ] gives, shifted under each binder ([kup]), as
    D5-Sig's constants are variables past the local context. The
    instance depends only on the values of [s] and [κ] ([pinst_ext]),
    and commutes with level substitution ([pinst_plsub]); LevelTermSubst.v
    gives renaming and substitution.

    Source: Written here, following the scratch files `LevelVars.v`
    (terms on a fragment of D5, their instance and level substitution)
    and `LevelSig.v` (constants and their instance by a map) of the
    experiment docs/experiments/level-variables.md, extended to all of
    D5's formers.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.Levels Require Import LevelExpr.

(** * Terms with level expressions *)

Inductive pterm : Type :=
  | pRel (n : nat)
  | pConst (c : nat) (es : list lvl)
  | pSort (e : lvl)
  | pProd (A B : pterm)
  | pLambda (A t : pterm)
  | pApp (t u : pterm)
  | pNat | pZero | pSucc (t : pterm)
  | pNatElim (P hz hs n : pterm)
  | pEmpty | pEmptyElim (P e : pterm)
  | pSig (A B : pterm)
  | pPair (A B a b : pterm)
  | pFst (p : pterm) | pSnd (p : pterm)
  | pId (A x y : pterm)
  | pRefl (A x : pterm)
  | pIdElim (A x P hr y e : pterm)
  | pUnit | pTt
  | pBool | pTrue | pFalse
  | pBoolElim (P ht hf b : pterm)
  | pSum (A B : pterm)
  | pInl (A B a : pterm) | pInr (A B b : pterm)
  | pSumElim (A B P hl hr s : pterm)
  | pEl (a : pterm)
  | pcU (e j : lvl)
  | pcNat (e : lvl) | pcEmpty (e : lvl)
  | pcProd (a b : pterm) | pcSig (a b : pterm)
  | pcId (a x y : pterm)
  | pcUnit (e : lvl) | pcBool (e : lvl)
  | pcSum (a b : pterm)
  | pLift (e1 e2 : lvl) (a : pterm).

(** * The instance at an assignment *)

Definition kup (κ : nat -> list nat -> term) : nat -> list nat -> term :=
  fun c ls => ren_term shift (κ c ls).

Fixpoint pinst (s : nat -> nat) (κ : nat -> list nat -> term) (t : pterm) : term :=
  match t with
  | pRel n => tRel n
  | pConst c es => κ c (map (leval s) es)
  | pSort e => tSort (leval s e)
  | pProd A B => tProd (pinst s κ A) (pinst s (kup κ) B)
  | pLambda A t => tLambda (pinst s κ A) (pinst s (kup κ) t)
  | pApp t u => tApp (pinst s κ t) (pinst s κ u)
  | pNat => tNat
  | pZero => tZero
  | pSucc t => tSucc (pinst s κ t)
  | pNatElim P hz hs n => tNatElim (pinst s (kup κ) P) (pinst s κ hz) (pinst s κ hs) (pinst s κ n)
  | pEmpty => tEmpty
  | pEmptyElim P e => tEmptyElim (pinst s (kup κ) P) (pinst s κ e)
  | pSig A B => tSig (pinst s κ A) (pinst s (kup κ) B)
  | pPair A B a b => tPair (pinst s κ A) (pinst s (kup κ) B) (pinst s κ a) (pinst s κ b)
  | pFst p => tFst (pinst s κ p)
  | pSnd p => tSnd (pinst s κ p)
  | pId A x y => tId (pinst s κ A) (pinst s κ x) (pinst s κ y)
  | pRefl A x => tRefl (pinst s κ A) (pinst s κ x)
  | pIdElim A x P hr y e =>
      tIdElim (pinst s κ A) (pinst s κ x) (pinst s (kup (kup κ)) P) (pinst s κ hr) (pinst s κ y) (pinst s κ e)
  | pUnit => tUnit
  | pTt => tTt
  | pBool => tBool
  | pTrue => tTrue
  | pFalse => tFalse
  | pBoolElim P ht hf b => tBoolElim (pinst s (kup κ) P) (pinst s κ ht) (pinst s κ hf) (pinst s κ b)
  | pSum A B => tSum (pinst s κ A) (pinst s κ B)
  | pInl A B a => tInl (pinst s κ A) (pinst s κ B) (pinst s κ a)
  | pInr A B b => tInr (pinst s κ A) (pinst s κ B) (pinst s κ b)
  | pSumElim A B P hl hr t =>
      tSumElim (pinst s κ A) (pinst s κ B) (pinst s (kup κ) P) (pinst s (kup κ) hl) (pinst s (kup κ) hr)
        (pinst s κ t)
  | pEl a => tEl (pinst s κ a)
  | pcU e j => cU (leval s e) (leval s j)
  | pcNat e => cNat (leval s e)
  | pcEmpty e => cEmpty (leval s e)
  | pcProd a b => cProd (pinst s κ a) (pinst s (kup κ) b)
  | pcSig a b => cSig (pinst s κ a) (pinst s (kup κ) b)
  | pcId a x y => cId (pinst s κ a) (pinst s κ x) (pinst s κ y)
  | pcUnit e => cUnit (leval s e)
  | pcBool e => cBool (leval s e)
  | pcSum a b => cSum (pinst s κ a) (pinst s κ b)
  | pLift e1 e2 a => Nat.iter (leval s e2 - leval s e1) cLift (pinst s κ a)
  end.

Lemma kup_ext κ κ' : (forall c ls, κ c ls = κ' c ls) -> forall c ls, kup κ c ls = kup κ' c ls.
Proof. intros Hk c ls; unfold kup; now rewrite Hk. Qed.

Lemma pinst_ext s s' κ κ' t : (forall n, s n = s' n) -> (forall c ls, κ c ls = κ' c ls) ->
  pinst s κ t = pinst s' κ' t.
Proof.
  intros Hs; assert (He : forall e, leval s e = leval s' e) by (intros; apply leval_ext; exact Hs).
  induction t in κ, κ' |- *; intros Hk; cbn; rewrite ?He;
    try (rewrite (map_ext (leval s) (leval s') He); apply Hk);
    pose proof (kup_ext _ _ Hk) as Hk1; pose proof (kup_ext _ _ Hk1) as Hk2; f_equal; auto.
Qed.

(** * Level substitution *)

Fixpoint plsub (th : nat -> lvl) (t : pterm) : pterm :=
  match t with
  | pRel n => pRel n
  | pConst c es => pConst c (map (lsub th) es)
  | pSort e => pSort (lsub th e)
  | pProd A B => pProd (plsub th A) (plsub th B)
  | pLambda A t => pLambda (plsub th A) (plsub th t)
  | pApp t u => pApp (plsub th t) (plsub th u)
  | pNat => pNat
  | pZero => pZero
  | pSucc t => pSucc (plsub th t)
  | pNatElim P hz hs n => pNatElim (plsub th P) (plsub th hz) (plsub th hs) (plsub th n)
  | pEmpty => pEmpty
  | pEmptyElim P e => pEmptyElim (plsub th P) (plsub th e)
  | pSig A B => pSig (plsub th A) (plsub th B)
  | pPair A B a b => pPair (plsub th A) (plsub th B) (plsub th a) (plsub th b)
  | pFst p => pFst (plsub th p)
  | pSnd p => pSnd (plsub th p)
  | pId A x y => pId (plsub th A) (plsub th x) (plsub th y)
  | pRefl A x => pRefl (plsub th A) (plsub th x)
  | pIdElim A x P hr y e =>
      pIdElim (plsub th A) (plsub th x) (plsub th P) (plsub th hr) (plsub th y) (plsub th e)
  | pUnit => pUnit
  | pTt => pTt
  | pBool => pBool
  | pTrue => pTrue
  | pFalse => pFalse
  | pBoolElim P ht hf b => pBoolElim (plsub th P) (plsub th ht) (plsub th hf) (plsub th b)
  | pSum A B => pSum (plsub th A) (plsub th B)
  | pInl A B a => pInl (plsub th A) (plsub th B) (plsub th a)
  | pInr A B b => pInr (plsub th A) (plsub th B) (plsub th b)
  | pSumElim A B P hl hr t =>
      pSumElim (plsub th A) (plsub th B) (plsub th P) (plsub th hl) (plsub th hr) (plsub th t)
  | pEl a => pEl (plsub th a)
  | pcU e j => pcU (lsub th e) (lsub th j)
  | pcNat e => pcNat (lsub th e)
  | pcEmpty e => pcEmpty (lsub th e)
  | pcProd a b => pcProd (plsub th a) (plsub th b)
  | pcSig a b => pcSig (plsub th a) (plsub th b)
  | pcId a x y => pcId (plsub th a) (plsub th x) (plsub th y)
  | pcUnit e => pcUnit (lsub th e)
  | pcBool e => pcBool (lsub th e)
  | pcSum a b => pcSum (plsub th a) (plsub th b)
  | pLift e1 e2 a => pLift (lsub th e1) (lsub th e2) (plsub th a)
  end.

Lemma pinst_plsub s th κ t : pinst s κ (plsub th t) = pinst (lcomp s th) κ t.
Proof.
  induction t in κ |- *; cbn; rewrite ?leval_lsub; f_equal; auto.
  rewrite map_map; apply map_ext; intros; apply leval_lsub.
Qed.

(** * Examples *)

(** A lift across the gap from [u] to [max(u, v)]: at [u := 1] and
    [v := 3], two lifts. *)
Example pinst_lift_gap :
  pinst (fun n => match n with 0 => 1 | _ => 3 end) (fun _ _ => tRel 0)
    (pLift (LVar 0) (LMax (LVar 0) (LVar 1)) (pcNat (LVar 0)))
  = cLift (cLift (cNat 1)).
Proof. reflexivity. Qed.

(** Across no gap, a lift's instance is the code itself. *)
Example pinst_lift_none :
  pinst (fun _ => 2) (fun _ _ => tRel 0) (pLift (LVar 0) (LVar 1) (pcNat (LVar 0))) = cNat 2.
Proof. reflexivity. Qed.

(** A constant used at [u] and [max(u, 1)] under a binder, constants
    standing for variables: its instance is shifted past the binder. *)
Example pinst_const_under_binder :
  pinst (fun _ => 0) (fun c _ => tRel c)
    (pLambda pNat (pConst 0 (LVar 0 :: LMax (LVar 0) (LNum 1) :: nil)))
  = tLambda tNat (tRel 1).
Proof. reflexivity. Qed.
