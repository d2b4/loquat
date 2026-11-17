# Level variables for D5, by instantiation

Owner decision of 2026-11-17, relayed by another session
([decisions](../process/decisions.md)): Quince's universe-polymorphic
theorems are to be checked once each, by a variant of D5 whose
declarations bind level variables, and the first step is this
experiment. No feature is asked yet. Its setup is decided under the
reversible-decision rule (decisions.md, 2026-11-17). Like the
[inductive families](inductive-families.md) experiment, it works on
scratch files outside the repository and changes no file under
`theories/`; they are reproduced in full under "Scratch code", so that
the next batch starts from them.

## Question

Does the route by instantiation give the variant, and at what cost? A
declaration binds level variables under constraints; its judgment
holds when, for every assignment of natural numbers that meets the
constraints, its instance holds in D5 (D5-Sig for a signature). At an
assignment, a maximum is a number and a lift across a gap is that many
`cLift`s. D5, D5-Sig and `LibLogRel` stay unchanged. In particular:

- whether Stab, Safe and Norm follow from D5's and D5-Sig's at an
  instance;
- what a sound checker takes, one that accepts only when every
  instance holds, which is all the bridge that would check Quince's
  terms needs;
- what a decider would need beyond it: complete reasoning on level
  constraints, and conversion that does not depend on the value of a
  level.

Outcomes. If the route works on the small system, the variant is
planned as a feature over D5-Sig by this route. If it fails, the
experiment records where. The other route, `LibLogRel`'s levels drawn
from any well-founded order in place of `nat`, would reopen cells of
D3, D4 and D5, so it is the owner's to decide and is not started here.

What the small system leaves out, which the result therefore does not
show: D5's formers but Π, ℕ, the universes, decoding and the codes of
the universe, ℕ and Π (the others take no level, or one as `cNat`
does, and would add cases, not questions); polymorphic inductive
families, since item 8 is still being built; level inference.

Budget: six batches, from 2026-11-17. Parts, in order:

1. The specification on the fragment, over D5: levels, constraints,
   instances, judgments by instantiation; level substitution; Stab,
   Norm and Safe at an instance. Done, batch 1.
2. Declarations binding level variables in a signature over D5-Sig, a
   use of a constant naming level expressions; what an instance of a
   signature is when one axiom is used at several levels; Stab, Safe
   and Norm from D5-Sig's.
3. A sound decision of the rules' side conditions, entailment of
   `e1 ≤ e2` and `e1 < e2` by the constraints, proved sound against
   assignments.
4. A sound checker for the fragment: inference and checking with level
   expressions, conversion with the lifts' laws, accepting only
   judgments that hold at every instance.
5. What a decider needs beyond it: completeness of the entailment
   (a maximum on the right is a disjunction), and whether conversion at
   every instance is decided by one check on the polymorphic terms.
6. Verdict.

## Batch 1, 2026-11-17

Scratch file `LevelVars.v` (below, 325 lines), compiled against the
built tree; no admitted step.

- Levels are variables, numbers, successor and maximum; constraints
  `<`, `≤` and `=` between level expressions. Bezem, Coquand, Dybjer
  and Escardó (arXiv 2212.03284v5, §5, p. 8) take constraints as lists
  of equations between level expressions; `≤` is such an equation
  through the maximum (`e1 ∨ e2 = e2`), so their form and this one
  express the same constraints, `<` through the successor.
- The fragment's terms are D5's but for level expressions in place of
  D5's numbers (`tSort`, `cU`, `cNat`) and a lift across a gap,
  `pLift e1 e2 a`, whose instance is `leval e2 - leval e1` `cLift`s.
  An instance commutes with renaming and with substitution, each by one
  induction on the fragment's terms (`inst_pren`, `inst_psubst`, 12
  lines), and with level substitution (`inst_plsub`, 2 lines).
- The judgments are D5's at every instance meeting the constraints.
  Level substitution, weakening by a variable and substitution of a
  term follow from D5's at the instance in one or two lines each
  (`ptyping_lsub`, `ptyping_wk1`, `ptyping_subst1`); so do
  normalization (`ptm_norm`) and canonicity at ℕ (`pnat_canonicity`).
  So Stab, Norm and Safe of the fragment follow from D5's at an
  instance, with no lemma of D5 restated.
- Each rule of the fragment is D5's at the instance (`pty_lam`,
  `pty_app`, `pty_cProd` and the others, one line each); the lift's
  rule (`pty_lift`) iterates `wfTermcLift` across the gap. The side
  conditions are semantic, `forall s, csat s C -> leval s e1 <= leval s
  e2`: a checker needs a decision of them (part 3).
- Rocq's `up@{u v | u <= v} (A : Type@{u}) : Type@{v} := A` is typed
  (`up_typed`), and its instance at `a` and `max(a, b)`, which Rocq's
  syntax refuses, follows by level substitution under no constraint
  (`up_at_max`).
- A lift's instance has a shape that depends on the assignment: across
  no gap it is the code itself. So conversions hold by the levels'
  arithmetic (`pconv_lift_refl`, `pconv_lift_lift`), and a checker
  must decide them from the constraints, not from the terms' shapes
  (parts 4 and 5).
- Normalization is per instance: each instance has a normal form, not
  the polymorphic term. Whether one normal form serves every instance
  bears on a decider (part 5).

## Scratch code

`LevelVars.v`, compiled with `rocq compile -R <the build's
theories directory> Loquat`:

```coq
From Stdlib Require Import List Lia PeanoNat.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties Substitution
  Normalisation Consistency.
From Loquat.MLTTTarget.TypingProperties Require Import NormalisationDefinition.
Import DeclarativeTypingData.

(** * Levels and constraints *)

Inductive lvl : Type :=
  | LVar (n : nat) | LNum (k : nat) | LSucc (e : lvl) | LMax (e1 e2 : lvl).

Fixpoint leval (s : nat -> nat) (e : lvl) : nat :=
  match e with
  | LVar n => s n
  | LNum k => k
  | LSucc e => S (leval s e)
  | LMax e1 e2 => Nat.max (leval s e1) (leval s e2)
  end.

Inductive cstr : Type := CLt (e1 e2 : lvl) | CLe (e1 e2 : lvl) | CEq (e1 e2 : lvl).

Definition csat1 (s : nat -> nat) (c : cstr) : Prop :=
  match c with
  | CLt e1 e2 => leval s e1 < leval s e2
  | CLe e1 e2 => leval s e1 <= leval s e2
  | CEq e1 e2 => leval s e1 = leval s e2
  end.

Definition csat (s : nat -> nat) (C : list cstr) : Prop := forall c, In c C -> csat1 s c.

Fixpoint lsub (th : nat -> lvl) (e : lvl) : lvl :=
  match e with
  | LVar n => th n
  | LNum k => LNum k
  | LSucc e => LSucc (lsub th e)
  | LMax e1 e2 => LMax (lsub th e1) (lsub th e2)
  end.

Definition lcomp (s : nat -> nat) (th : nat -> lvl) : nat -> nat := fun n => leval s (th n).

Arguments lcomp : simpl never.

Lemma leval_lsub s th e : leval s (lsub th e) = leval (lcomp s th) e.
Proof. induction e; cbn; try reflexivity; congruence. Qed.

Definition csub (th : nat -> lvl) (c : cstr) : cstr :=
  match c with
  | CLt e1 e2 => CLt (lsub th e1) (lsub th e2)
  | CLe e1 e2 => CLe (lsub th e1) (lsub th e2)
  | CEq e1 e2 => CEq (lsub th e1) (lsub th e2)
  end.

Lemma csat1_csub s th c : csat1 s (csub th c) <-> csat1 (lcomp s th) c.
Proof. destruct c; cbn; rewrite !leval_lsub; reflexivity. Qed.

(** * Terms with level expressions *)

Inductive pterm : Type :=
  | pRel (n : nat)
  | pSort (e : lvl)
  | pProd (A B : pterm)
  | pLambda (A t : pterm)
  | pApp (t u : pterm)
  | pNat | pZero | pSucc (t : pterm)
  | pEl (a : pterm)
  | pcU (e j : lvl)
  | pcNat (e : lvl)
  | pcProd (a b : pterm)
  | pLift (e1 e2 : lvl) (a : pterm).

(** An instance at an assignment: a lift across a gap is that many [cLift]s. *)
Fixpoint inst (s : nat -> nat) (t : pterm) : term :=
  match t with
  | pRel n => tRel n
  | pSort e => tSort (leval s e)
  | pProd A B => tProd (inst s A) (inst s B)
  | pLambda A t => tLambda (inst s A) (inst s t)
  | pApp t u => tApp (inst s t) (inst s u)
  | pNat => tNat
  | pZero => tZero
  | pSucc t => tSucc (inst s t)
  | pEl a => tEl (inst s a)
  | pcU e j => cU (leval s e) (leval s j)
  | pcNat e => cNat (leval s e)
  | pcProd a b => cProd (inst s a) (inst s b)
  | pLift e1 e2 a => Nat.iter (leval s e2 - leval s e1) cLift (inst s a)
  end.

Fixpoint plsub (th : nat -> lvl) (t : pterm) : pterm :=
  match t with
  | pRel n => pRel n
  | pSort e => pSort (lsub th e)
  | pProd A B => pProd (plsub th A) (plsub th B)
  | pLambda A t => pLambda (plsub th A) (plsub th t)
  | pApp t u => pApp (plsub th t) (plsub th u)
  | pNat => pNat
  | pZero => pZero
  | pSucc t => pSucc (plsub th t)
  | pEl a => pEl (plsub th a)
  | pcU e j => pcU (lsub th e) (lsub th j)
  | pcNat e => pcNat (lsub th e)
  | pcProd a b => pcProd (plsub th a) (plsub th b)
  | pLift e1 e2 a => pLift (lsub th e1) (lsub th e2) (plsub th a)
  end.

Lemma inst_plsub s th t : inst s (plsub th t) = inst (lcomp s th) t.
Proof. induction t; cbn; rewrite ?leval_lsub; congruence. Qed.

Fixpoint pren (xi : nat -> nat) (t : pterm) : pterm :=
  match t with
  | pRel n => pRel (xi n)
  | pSort e => pSort e
  | pProd A B => pProd (pren xi A) (pren (upRen_term_term xi) B)
  | pLambda A t => pLambda (pren xi A) (pren (upRen_term_term xi) t)
  | pApp t u => pApp (pren xi t) (pren xi u)
  | pNat => pNat
  | pZero => pZero
  | pSucc t => pSucc (pren xi t)
  | pEl a => pEl (pren xi a)
  | pcU e j => pcU e j
  | pcNat e => pcNat e
  | pcProd a b => pcProd (pren xi a) (pren (upRen_term_term xi) b)
  | pLift e1 e2 a => pLift e1 e2 (pren xi a)
  end.

Lemma iter_cLift_ren k xi a : ren_term xi (Nat.iter k cLift a) = Nat.iter k cLift (ren_term xi a).
Proof. induction k as [|k IH]; [reflexivity|]; rewrite !Nat.iter_succ; cbn [ren_term subst_term]; rewrite IH; reflexivity. Qed.

Lemma iter_cLift_subst k sg a : subst_term sg (Nat.iter k cLift a) = Nat.iter k cLift (subst_term sg a).
Proof. induction k as [|k IH]; [reflexivity|]; rewrite !Nat.iter_succ; cbn [ren_term subst_term]; rewrite IH; reflexivity. Qed.

Lemma inst_pren s xi t : inst s (pren xi t) = ren_term xi (inst s t).
Proof.
  revert xi; induction t; intros xi; cbn; rewrite ?iter_cLift_ren; congruence.
Qed.

Definition pup (tau : nat -> pterm) : nat -> pterm :=
  fun n => match n with 0 => pRel 0 | S n => pren S (tau n) end.

Fixpoint psubst (tau : nat -> pterm) (t : pterm) : pterm :=
  match t with
  | pRel n => tau n
  | pSort e => pSort e
  | pProd A B => pProd (psubst tau A) (psubst (pup tau) B)
  | pLambda A t => pLambda (psubst tau A) (psubst (pup tau) t)
  | pApp t u => pApp (psubst tau t) (psubst tau u)
  | pNat => pNat
  | pZero => pZero
  | pSucc t => pSucc (psubst tau t)
  | pEl a => pEl (psubst tau a)
  | pcU e j => pcU e j
  | pcNat e => pcNat e
  | pcProd a b => pcProd (psubst tau a) (psubst (pup tau) b)
  | pLift e1 e2 a => pLift e1 e2 (psubst tau a)
  end.

Lemma inst_psubst s tau t : inst s (psubst tau t) = subst_term (fun n => inst s (tau n)) (inst s t).
Proof.
  induction t in tau |- *; cbn; rewrite ?iter_cLift_subst; try (f_equal; auto; fail).
  all: f_equal; [auto |]; match goal with IH : forall tau, inst _ (psubst tau ?b) = _ |- context [psubst _ ?b] => rewrite IH end;
    apply ext_term; intros [|n]; cbn; [reflexivity |]; unfold funcomp; rewrite inst_pren; reflexivity.
Qed.

Definition psubst1 (u t : pterm) : pterm := psubst (fun n => match n with 0 => u | S n => pRel n end) t.

Lemma inst_psubst1 s u t : inst s (psubst1 u t) = (inst s t)[(inst s u)..].
Proof.
  unfold psubst1; rewrite inst_psubst; apply ext_term; intros [|n]; reflexivity.
Qed.

(** * Judgments by instantiation *)

Definition pctx (s : nat -> nat) (G : list pterm) : context := map (inst s) G.

Definition PWfCtx C G := forall s, csat s C -> [ |-[de] pctx s G ].
Definition PWfType C G A := forall s, csat s C -> [ pctx s G |-[de] inst s A ].
Definition PTyping C G t A := forall s, csat s C -> [ pctx s G |-[de] inst s t : inst s A ].
Definition PConvTerm C G t u A := forall s, csat s C -> [ pctx s G |-[de] inst s t ≅ inst s u : inst s A ].

(** ** Level substitution *)

Definition lentails (C' : list cstr) (th : nat -> lvl) (C : list cstr) : Prop :=
  forall s, csat s C' -> csat (lcomp s th) C.

Lemma pctx_plsub s th G : pctx s (map (plsub th) G) = pctx (lcomp s th) G.
Proof. unfold pctx; rewrite map_map; apply map_ext; intros; apply inst_plsub. Qed.

Theorem ptyping_lsub C C' th G t A : lentails C' th C -> PTyping C G t A ->
  PTyping C' (map (plsub th) G) (plsub th t) (plsub th A).
Proof. intros H D s Hs; rewrite pctx_plsub, !inst_plsub; exact (D _ (H _ Hs)). Qed.

(** ** Weakening and substitution, from D5's at each instance *)

Theorem ptyping_wk1 C G t A B : PWfCtx C G -> PWfType C G B -> PTyping C G t A ->
  PTyping C (cons B G) (pren S t) (pren S A).
Proof.
  intros HG W D s Hs; rewrite !inst_pren.
  assert (Hw : [pctx s G ,, inst s B |-[de] (inst s t)⟨@wk1 (pctx s G) (inst s B)⟩ : (inst s A)⟨@wk1 (pctx s G) (inst s B)⟩])
    by (apply typing_wk; [exact (D s Hs) | exact (concons (HG s Hs) (W s Hs))]).
  rewrite !wk1_ren_on in Hw; exact Hw.
Qed.

Theorem ptyping_subst1 C G A B t u : PTyping C (cons B G) t A -> PTyping C G u B ->
  PTyping C G (psubst1 u t) (psubst1 u A).
Proof.
  intros D Du s Hs; rewrite !inst_psubst1.
  exact (fst (snd (typing_subst1 _ _ _ (Du s Hs))) _ _ (D s Hs)).
Qed.

(** ** The rules of the fragment *)

Inductive pin_ctx : list pterm -> nat -> pterm -> Type :=
  | pin_here G d : pin_ctx (cons d G) 0 (pren S d)
  | pin_there G d d' n : pin_ctx G n d -> pin_ctx (cons d' G) (S n) (pren S d).

Lemma pin_ctx_inst s G n d : pin_ctx G n d -> in_ctx (pctx s G) n (inst s d).
Proof.
  induction 1; cbn; rewrite inst_pren; constructor; assumption.
Qed.

Lemma pwf_nil C : PWfCtx C nil.
Proof. intros s _; exact connil. Qed.

Lemma pwf_cons C G A : PWfCtx C G -> PWfType C G A -> PWfCtx C (cons A G).
Proof. intros HG HA s Hs; exact (concons (HG s Hs) (HA s Hs)). Qed.

Lemma pwf_sort C G e : PWfCtx C G -> PWfType C G (pSort e).
Proof. intros HG s Hs; exact (wfTypeU (HG s Hs)). Qed.

Lemma pwf_prod C G A B : PWfType C G A -> PWfType C (cons A G) B -> PWfType C G (pProd A B).
Proof. intros HA HB s Hs; exact (wfTypeProd (HA s Hs) (HB s Hs)). Qed.

Lemma pwf_el C G e a : PTyping C G a (pSort e) -> PWfType C G (pEl a).
Proof. intros D s Hs; exact (wfTypeEl (D s Hs)). Qed.

Lemma pty_var C G n d : PWfCtx C G -> pin_ctx G n d -> PTyping C G (pRel n) d.
Proof. intros HG Hn s Hs; exact (wfVar (HG s Hs) (pin_ctx_inst s _ _ _ Hn)). Qed.

Lemma pty_lam C G A B t : PWfType C G A -> PTyping C (cons A G) t B -> PTyping C G (pLambda A t) (pProd A B).
Proof. intros HA D s Hs; exact (wfTermLam (HA s Hs) (D s Hs)). Qed.

Lemma pty_app C G f a A B : PTyping C G f (pProd A B) -> PTyping C G a A -> PTyping C G (pApp f a) (psubst1 a B).
Proof. intros Df Da s Hs; rewrite inst_psubst1; exact (wfTermApp (Df s Hs) (Da s Hs)). Qed.

Lemma pty_cU C G e j : PWfCtx C G -> (forall s, csat s C -> leval s j < leval s e) ->
  PTyping C G (pcU e j) (pSort e).
Proof. intros HG H s Hs; exact (wfTermcU (HG s Hs) (H s Hs)). Qed.

Lemma pty_cNat C G e : PWfCtx C G -> PTyping C G (pcNat e) (pSort e).
Proof. intros HG s Hs; exact (wfTermcNat (HG s Hs)). Qed.

Lemma pty_cProd C G e a b : PTyping C G a (pSort e) -> PTyping C (cons (pEl a) G) b (pSort e) ->
  PTyping C G (pcProd a b) (pSort e).
Proof. intros Da Db s Hs; exact (wfTermcProd (Da s Hs) (Db s Hs)). Qed.

Lemma iter_lift_typed G a l k : [G |-[de] a : U l] -> [G |-[de] Nat.iter k cLift a : U (k + l)].
Proof.
  intros D; induction k as [|k IH]; [exact D |].
  rewrite Nat.iter_succ; exact (wfTermcLift IH).
Qed.

(** A lift across a gap, which the constraints keep open. *)
Lemma pty_lift C G e1 e2 a : (forall s, csat s C -> leval s e1 <= leval s e2) ->
  PTyping C G a (pSort e1) -> PTyping C G (pLift e1 e2 a) (pSort e2).
Proof.
  intros H D s Hs; cbn.
  pose proof (iter_lift_typed _ _ _ (leval s e2 - leval s e1) (D s Hs)) as D'.
  replace (leval s e2 - leval s e1 + leval s e1) with (leval s e2) in D' by (specialize (H s Hs); lia).
  exact D'.
Qed.

(** ** Conversions that hold by the levels' arithmetic *)

(** A lift across no gap is the code itself, at every instance. *)
Lemma pconv_lift_refl C G e a : PTyping C G a (pSort e) -> PConvTerm C G (pLift e e a) a (pSort e).
Proof. intros D s Hs; cbn; rewrite Nat.sub_diag; exact (TermRefl (D s Hs)). Qed.

(** Two lifts in a row are one lift across both gaps. *)
Lemma pconv_lift_lift C G e0 e1 e2 a :
  (forall s, csat s C -> leval s e0 <= leval s e1 /\ leval s e1 <= leval s e2) ->
  PTyping C G a (pSort e0) -> PConvTerm C G (pLift e1 e2 (pLift e0 e1 a)) (pLift e0 e2 a) (pSort e2).
Proof.
  intros H D s Hs; destruct (H s Hs) as (H01 & H12).
  assert (D2 : PTyping C G (pLift e0 e2 a) (pSort e2))
    by (apply pty_lift; [intros s' Hs'; destruct (H s' Hs'); lia | exact D]).
  cbn; rewrite <- Nat.iter_add.
  replace (leval s e2 - leval s e1 + (leval s e1 - leval s e0)) with (leval s e2 - leval s e0) by lia.
  exact (TermRefl (D2 s Hs)).
Qed.

(** ** Norm and Safe at each instance *)

Theorem ptm_norm C G t A : PTyping C G t A -> forall s, csat s C -> inhabited (normalising (inst s t)).
Proof. intros D s Hs; exact (tm_norm (D s Hs)). Qed.

Theorem pnat_canonicity C t : PTyping C nil t pNat -> forall s, csat s C ->
  exists n, inhabited (ConvTermDecl nil tNat (inst s t) (Nat.iter n tSucc tZero)).
Proof. intros D s Hs; exact (nat_canonicity (D s Hs)). Qed.

(** * Examples *)

(** Rocq's [up@{u v | u <= v} (A : Type@{u}) : Type@{v} := A]. *)
Definition up_body : pterm := pLambda (pSort (LVar 0)) (pLift (LVar 0) (LVar 1) (pRel 0)).
Definition up_type : pterm := pProd (pSort (LVar 0)) (pSort (LVar 1)).
Definition up_cstr : list cstr := cons (CLe (LVar 0) (LVar 1)) nil.

Example up_typed : PTyping up_cstr nil up_body up_type.
Proof.
  apply pty_lam; [apply pwf_sort, pwf_nil |].
  apply pty_lift.
  - intros s Hs; exact (Hs _ (or_introl eq_refl)).
  - apply (pty_var _ _ _ (pSort (LVar 0))); [apply pwf_cons; [apply pwf_nil | apply pwf_sort, pwf_nil] | exact (pin_here nil (pSort (LVar 0)))].
Qed.

(** Its instance at [a] and [max(a, b)], which Rocq's syntax refuses, under no
    constraint. *)
Definition up_at : nat -> lvl := fun n => match n with 0 => LVar 0 | _ => LMax (LVar 0) (LVar 1) end.

Example up_at_max : PTyping nil nil (plsub up_at up_body) (plsub up_at up_type).
Proof.
  refine (ptyping_lsub _ _ _ nil _ _ _ up_typed).
  intros s _ c [<- | []]; cbn; unfold lcomp; cbn; lia.
Qed.
```
