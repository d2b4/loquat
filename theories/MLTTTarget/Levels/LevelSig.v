(** Signatures of D5-Lvl and their instance (part (l3a) of
    docs/plans/d5-levels.md): declarations that bind level variables
    under constraints ([pentry]), the uses a term makes of constants at
    an assignment ([uses]), lists of uses that fit a signature ([uok]:
    each use meets its declaration's constraints, and the uses a
    declaration makes at those levels are in the list), and the
    instance of a signature at such a list, a signature of D5-Sig with
    one declaration per use ([isig]), a constant at levels being the
    variable of its use ([kappa]). Also the renaming of constants
    ([pcren]), closed terms ([pclosed]), on which a renaming moves only
    the constants of an instance ([pinst_kren]), and the uses that a
    list of uses needs ([ufrom]).

    Source: Written here, following the scratch file `LevelSig.v` of
    the experiment docs/experiments/level-variables.md (batch 2), on
    LevelTerms.v's terms, which have all of D5's formers where that
    file had a fragment; [pinst_kren] is LevelTermSubst.v's
    [pinst_pren] at a renaming that fixes a closed term.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.Signature Require Import Judgments.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelTermSubst.

(** * Constants renamed, and closed terms *)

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

(** A renaming that fixes the bound variables moves only the constants. *)
Lemma pinst_kren s κ ρ d t : pclosed d t -> (forall n, n < d -> ρ n = n) ->
  ren_term ρ (pinst s κ t) = pinst s (kren ρ κ) t.
Proof.
  intros Hc Hr; rewrite <- (pinst_pren s ρ κ (kren ρ κ)) by reflexivity.
  now rewrite (pren_closed _ _ _ Hc Hr).
Qed.

(** * Signatures whose declarations bind level variables *)

(** A declaration binds the level variables of its type and body, under
    constraints between them. *)
Inductive pentry : Type :=
  | PAx (C : list cstr) (A : pterm)
  | PDef (C : list cstr) (A t : pterm).

Definition psig := list pentry.

Definition ecstr (e : pentry) : list cstr := match e with PAx C _ | PDef C _ _ => C end.
Definition etype (e : pentry) : pterm := match e with PAx _ A | PDef _ A _ => A end.

(** ** Uses *)

(** The uses a term makes of constants, at an assignment: a constant and
    its levels. *)
Fixpoint uses (s : nat -> nat) (t : pterm) : list (nat × list nat) :=
  match t with
  | pRel _ => nil
  | pConst c es => cons (c, map (leval s) es) nil
  | pSort _ => nil
  | pProd A B => uses s A ++ uses s B
  | pLambda A t => uses s A ++ uses s t
  | pApp t u => uses s t ++ uses s u
  | pNat => nil
  | pZero => nil
  | pSucc t => uses s t
  | pNatElim P hz hs n => uses s P ++ uses s hz ++ uses s hs ++ uses s n
  | pEmpty => nil
  | pEmptyElim P e => uses s P ++ uses s e
  | pSig A B => uses s A ++ uses s B
  | pPair A B a b => uses s A ++ uses s B ++ uses s a ++ uses s b
  | pFst p => uses s p
  | pSnd p => uses s p
  | pId A x y => uses s A ++ uses s x ++ uses s y
  | pRefl A x => uses s A ++ uses s x
  | pIdElim A x P hr y e => uses s A ++ uses s x ++ uses s P ++ uses s hr ++ uses s y ++ uses s e
  | pUnit => nil
  | pTt => nil
  | pBool => nil
  | pTrue => nil
  | pFalse => nil
  | pBoolElim P ht hf b => uses s P ++ uses s ht ++ uses s hf ++ uses s b
  | pSum A B => uses s A ++ uses s B
  | pInl A B a => uses s A ++ uses s B ++ uses s a
  | pInr A B b => uses s A ++ uses s B ++ uses s b
  | pSumElim A B P hl hr t => uses s A ++ uses s B ++ uses s P ++ uses s hl ++ uses s hr ++ uses s t
  | pEl a => uses s a
  | pcU _ _ => nil
  | pcNat _ => nil
  | pcEmpty _ => nil
  | pcProd a b => uses s a ++ uses s b
  | pcSig a b => uses s a ++ uses s b
  | pcId a x y => uses s a ++ uses s x ++ uses s y
  | pcUnit _ => nil
  | pcBool _ => nil
  | pcSum a b => uses s a ++ uses s b
  | pLift _ _ a => uses s a
  end.

Definition euses (s : nat -> nat) (e : pentry) : list (nat × list nat) :=
  match e with PAx _ A => uses s A | PDef _ A t => uses s A ++ uses s t end.

(** ** Lists of uses *)

(** The levels [ls] as an assignment. *)
Definition tup (ls : list nat) : nat -> nat := fun n => nth n ls 0.

(** A list of uses of a signature: for each declaration, the levels it
    is used at. *)
Definition puses := list (list (list nat)).

Definition covers (s : nat -> nat) (V : puses) (t : pterm) : Prop :=
  forall c ls, In (c, ls) (uses s t) -> In ls (nth c V nil).

(** Each use names a declaration, at levels meeting its constraints. *)
Definition uses_ok (Σ : psig) (s : nat -> nat) (t : pterm) : Prop :=
  forall c ls, In (c, ls) (uses s t) ->
    exists e, nth_error Σ c = Some e /\ csat (tup ls) (ecstr e).

(** [V] fits [Σ]: its uses of a declaration meet the declaration's
    constraints, and the uses that the declaration makes at those levels
    are in [V]. *)
Fixpoint uok (Σ : psig) (V : puses) : Prop :=
  match Σ, V with
  | nil, nil => True
  | cons e Σ', cons us V' => uok Σ' V' /\
      forall ls, In ls us -> csat (tup ls) (ecstr e) /\
        forall c ls', In (c, ls') (euses (tup ls) e) -> In ls' (nth c V' nil)
  | _, _ => False
  end.

(** ** The instance of a signature at a list of uses *)

(** Each use of a declaration is a declaration of D5-Sig: one axiom
    used at several levels is several axioms. A constant at levels
    [ls] is the position of the first [ls] among its uses. *)
Fixpoint index (ls : list nat) (us : list (list nat)) : nat :=
  match us with
  | nil => 0
  | cons ls' us' => if list_eq_dec Nat.eq_dec ls ls' then 0 else S (index ls us')
  end.

Fixpoint upos (V : puses) (c : nat) (ls : list nat) : nat :=
  match V, c with
  | nil, _ => 0
  | cons us _, 0 => index ls us
  | cons us V', S c' => length us + upos V' c' ls
  end.

Definition kappa (V : puses) : nat -> list nat -> term := fun c ls => tRel (upos V c ls).

Definition ientry (e : pentry) (κ : nat -> list nat -> term) (ls : list nat) : sig_entry :=
  match e with
  | PAx _ A => SigAxiom (pinst (tup ls) κ A)
  | PDef _ A t => SigDef (pinst (tup ls) κ A) (pinst (tup ls) κ t)
  end.

(** The uses of one declaration, the first last, each past those after it. *)
Fixpoint ientries (e : pentry) (κ : nat -> list nat -> term) (us : list (list nat)) : signature :=
  match us with
  | nil => nil
  | cons ls us' => cons (ientry e (kren (Nat.add (length us')) κ) ls) (ientries e κ us')
  end.

Fixpoint isig (Σ : psig) (V : puses) : signature :=
  match Σ, V with
  | cons e Σ', cons us V' => ientries e (kappa V') us ++ isig Σ' V'
  | _, _ => nil
  end.

Lemma ientries_length e κ us : length (ientries e κ us) = length us.
Proof. induction us; cbn; congruence. Qed.

(** An axiom used at two levels is two axioms. *)
Example isig_two_levels :
  isig (cons (PAx nil (pSort (LVar 0))) nil) (cons (cons (cons 1 nil) (cons (cons 0 nil) nil)) nil)
  = cons (SigAxiom (tSort 1)) (cons (SigAxiom (tSort 0)) nil).
Proof. reflexivity. Qed.

Lemma uses_plsub s th t : uses s (plsub th t) = uses (lcomp s th) t.
Proof.
  induction t; cbn; try congruence.
  rewrite map_map; erewrite map_ext; [reflexivity | intros; apply leval_lsub].
Qed.

Lemma uses_pcren s f t : uses s (pcren f t) = map (fun p => (f (fst p), snd p)) (uses s t).
Proof. induction t; cbn; rewrite ?map_app; congruence. Qed.

(** The levels of a use, as a level substitution. *)
Definition tupl (es : list lvl) : nat -> lvl := fun n => nth n es (LNum 0).

Lemma lcomp_tupl s es n : lcomp s (tupl es) n = tup (map (leval s) es) n.
Proof.
  unfold lcomp, tupl, tup; change 0 with (leval s (LNum 0)) at 2; now rewrite map_nth.
Qed.

(** ** A list of uses that fits exists *)

(** The uses of a signature that a list of uses needs: the uses of the
    last declaration are those of the list, and the declarations before
    it are used by the list and by the last declaration at its uses. So
    the judgments above are not vacuous. *)
Definition pick0 (p : nat × list nat) : list (list nat) :=
  let '(c, ls) := p in match c with 0 => cons ls nil | S _ => nil end.

Definition pickS (p : nat × list nat) : list (nat × list nat) :=
  let '(c, ls) := p in match c with 0 => nil | S c => cons (c, ls) nil end.

Fixpoint ufrom (Σ : psig) (L : list (nat × list nat)) : puses :=
  match Σ with
  | nil => nil
  | cons e Σ' => let us := flat_map pick0 L in
      cons us (ufrom Σ' (flat_map pickS L ++ flat_map (fun ls => euses (tup ls) e) us))
  end.

Lemma in_pick0 L ls : In ls (flat_map pick0 L) <-> In (0, ls) L.
Proof.
  rewrite in_flat_map; split.
  - intros ([[|c] ls'] & Hin & H); cbn in H; [destruct H as [<- | []]; exact Hin | easy].
  - intros Hin; exists (0, ls); split; [exact Hin | now left].
Qed.

Lemma in_pickS L c ls : In (c, ls) (flat_map pickS L) <-> In (S c, ls) L.
Proof.
  rewrite in_flat_map; split.
  - intros ([[|c'] ls'] & Hin & H); cbn in H; [easy | destruct H as [[= <- <-] | []]; exact Hin].
  - intros Hin; exists (S c, ls); split; [exact Hin | now left].
Qed.

