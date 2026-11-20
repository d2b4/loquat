(** A checker for D5-Lvl (part (l4b) of docs/plans/d5-levels.md), on
    fuel, over a signature [Σ] and constraints [C]: [pinfer] infers a
    term's type, [pwty] checks a type and returns its decoded form,
    [pdecode] the decoded form of [El a] for a code [a], [pcheck] checks
    a term against a type, and [pcode] infers the level of a code; a
    call at one fuel calls the others at one less. Its fragment is that
    of the rules of LevelCtxJudgments.v and LevelCtxCodes.v: variables,
    constants, Π, λ, application, the universes, ℕ, zero and successor,
    the codes of the universes, ℕ and Π, and lifts. A constant has the
    type its declaration gives, at its levels, when [C] entails the
    declaration's constraints there ([lentails_dec]). A type's decoded
    form applies the laws decoding the codes and a lift; a code that is
    no code former is reduced first, by weak-head reduction on fuel
    ([pwh]), and decoded again if that gives one. Two types are
    convertible when their decoded forms are equal up to levels that
    [C] makes equal ([peqb]); such terms have the same uses and one
    instance at every assignment meeting [C] ([peqb_inst]).
    LevelCheckSound.v proves the checker sound.

    Source: Written here, following the scratch files `LevelCheck.v`
    (batch 4: equality up to levels, the five functions) and
    `LevelReduce.v` (batch 5: reduction by fuel, codes reduced before
    they are decoded) of the experiment
    docs/experiments/level-variables.md. Differences: constants, typed
    from a signature; levels compared by [entails_split], which splits
    a maximum on the right; and a lift decoded only when its code's
    level is its lower end, as LevelCtxCodes.v's rule asks.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat Bool.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelEntail LevelTerms LevelTermSubst LevelConstRen
  LevelSig LevelReduction LevelNormalisation.

(** * Equality up to levels *)

(** Levels that [C] makes equal. *)
Definition leqv (C : list cstr) (e e' : lvl) : bool := entails_split C 0 e e' && entails_split C 0 e' e.

Lemma leqv_sound C e e' : leqv C e e' = true -> forall s, csat s C -> leval s e = leval s e'.
Proof.
  unfold leqv; intros H s Hs; apply andb_prop in H as (H1 & H2).
  pose proof (entails_split_sound _ _ _ _ H1 s Hs); pose proof (entails_split_sound _ _ _ _ H2 s Hs).
  lia.
Qed.

Lemma leqv_sym C e e' : leqv C e e' = true -> leqv C e' e = true.
Proof. unfold leqv; rewrite andb_comm; exact (fun H => H). Qed.

Fixpoint leqvs (C : list cstr) (es es' : list lvl) : bool :=
  match es, es' with
  | nil, nil => true
  | cons e es, cons e' es' => leqv C e e' && leqvs C es es'
  | _, _ => false
  end.

Lemma leqvs_sound C es es' : leqvs C es es' = true -> forall s, csat s C -> map (leval s) es = map (leval s) es'.
Proof.
  revert es'; induction es as [|e es IH]; intros [|e' es'] H s Hs; cbn in H |- *; try discriminate; auto.
  apply andb_prop in H as (H1 & H2); f_equal; [exact (leqv_sound _ _ _ H1 s Hs) | exact (IH _ H2 s Hs)].
Qed.

(** Syntactic equality of the fragment's terms up to levels that [C]
    makes equal. *)
Fixpoint peqb (C : list cstr) (t u : pterm) : bool :=
  match t, u with
  | pRel n, pRel m => Nat.eqb n m
  | pConst c es, pConst c' es' => Nat.eqb c c' && leqvs C es es'
  | pSort e, pSort e' => leqv C e e'
  | pProd A B, pProd A' B' => peqb C A A' && peqb C B B'
  | pLambda A t, pLambda A' t' => peqb C A A' && peqb C t t'
  | pApp t u, pApp t' u' => peqb C t t' && peqb C u u'
  | pNat, pNat | pZero, pZero => true
  | pSucc t, pSucc t' => peqb C t t'
  | pEl a, pEl a' => peqb C a a'
  | pcU e j, pcU e' j' => leqv C e e' && leqv C j j'
  | pcNat e, pcNat e' => leqv C e e'
  | pcProd a b, pcProd a' b' => peqb C a a' && peqb C b b'
  | pLift e1 e2 a, pLift e1' e2' a' => leqv C e1 e1' && leqv C e2 e2' && peqb C a a'
  | _, _ => false
  end.

(** Such terms make the same uses and have one instance at every
    assignment meeting [C]. *)
Lemma peqb_inst C t u : peqb C t u = true -> forall s, csat s C ->
  uses s t = uses s u /\ forall κ, pinst s κ t = pinst s κ u.
Proof.
  intros H σ Hσ; revert u H; induction t; intros [] H; cbn in H |- *; try discriminate;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    repeat match goal with H : leqv _ _ _ = true |- _ => rewrite (leqv_sound _ _ _ H σ Hσ); clear H end;
    repeat match goal with
      | H : peqb _ ?t _ = true, IH : forall u, peqb _ ?t u = true -> _ |- _ =>
          destruct (IH _ H) as [? ?]; clear H
      end;
    try (split; [congruence | intros κ; f_equal; auto]).
  - apply Nat.eqb_eq in H as ->; auto.
  - apply Nat.eqb_eq in H as ->; rewrite (leqvs_sound _ _ _ H0 σ Hσ); auto.
Qed.

(** * Weak-head reduction by fuel *)

Fixpoint pwh (n : nat) (t : pterm) : pterm :=
  match n with
  | 0 => t
  | S n => match pstep t with Some u => pwh n u | None => t end
  end.

Lemma pwh_red n t : PRedStar t (pwh n t).
Proof.
  revert t; induction n as [|n IH]; intros t; cbn; [constructor|].
  pose proof (pstep_spec t) as H; destruct (pstep t); [exact (pred_step H (IH _)) | constructor].
Qed.

(** * The checker *)

Section Checker.
Variables (Σ : psig) (C : list cstr).

(** The decoded form of [El a] for a code [a] that is no code former:
    [a]'s reduct, decoded by [rec] if it is one. *)
Definition pdecode_ne (n : nat) (rec : pterm -> option pterm) (a : pterm) : option pterm :=
  match pwh n a with
  | (pcU _ _ | pcNat _ | pcProd _ _ | pLift _ _ _) as a' => rec a'
  | a' => Some (pEl a')
  end.

Fixpoint pinfer (n : nat) (Γ : list pterm) (t : pterm) {struct n} : option pterm :=
  match n with 0 => None | S n =>
  match t with
  | pRel x => option_map (pren (Nat.add (S x))) (nth_error Γ x)
  | pConst c es =>
      match nth_error Σ c with
      | Some e => if lentails_dec C (tupl es) (ecstr e)
                  then Some (pcren (Nat.add (S c)) (plsub (tupl es) (etype e))) else None
      | None => None end
  | pLambda A b =>
      match pwty n Γ A, pinfer n (cons A Γ) b with
      | Some _, Some B => Some (pProd A B) | _, _ => None end
  | pApp f a =>
      match pinfer n Γ f with
      | Some T => match pwty n Γ T with
                  | Some (pProd A B) => if pcheck n Γ a A then Some (psubst1 a B) else None
                  | _ => None end
      | None => None end
  | pZero => Some pNat
  | pSucc t => if pcheck n Γ t pNat then Some pNat else None
  | pcU e j => if entails_split C 1 j e then Some (pSort e) else None
  | pcNat e => Some (pSort e)
  | pcProd a b =>
      match pcode n Γ a, pcode n (cons (pEl a) Γ) b with
      | Some e1, Some e2 => if leqv C e1 e2 then Some (pSort e1) else None
      | _, _ => None end
  | pLift e1 e2 a =>
      match pcode n Γ a with
      | Some e => if leqv C e e1 && entails_split C 0 e1 e2 then Some (pSort e2) else None
      | None => None end
  | _ => None
  end end
with pwty (n : nat) (Γ : list pterm) (T : pterm) {struct n} : option pterm :=
  match n with 0 => None | S n =>
  match T with
  | pSort e => Some (pSort e)
  | pNat => Some pNat
  | pProd A B =>
      match pwty n Γ A, pwty n (cons A Γ) B with
      | Some A', Some B' => Some (pProd A' B') | _, _ => None end
  | pEl a => match pcode n Γ a with Some _ => pdecode n Γ a | None => None end
  | _ => None
  end end
with pdecode (n : nat) (Γ : list pterm) (a : pterm) {struct n} : option pterm :=
  match n with 0 => None | S n =>
  match a with
  | pcU e j => if entails_split C 1 j e then Some (pSort j) else None
  | pcNat _ => Some pNat
  | pcProd a1 b1 =>
      match pcode n Γ a1, pcode n (cons (pEl a1) Γ) b1 with
      | Some e1, Some e2 =>
          if leqv C e1 e2 then
            match pwty n Γ (pEl a1), pwty n (cons (pEl a1) Γ) (pEl b1) with
            | Some A', Some B' => Some (pProd A' B') | _, _ => None end
          else None
      | _, _ => None end
  | pLift e1 _ a1 =>
      match pcode n Γ a1 with Some e => if leqv C e e1 then pwty n Γ (pEl a1) else None | None => None end
  | _ => pdecode_ne n (pdecode n Γ) a
  end end
with pcheck (n : nat) (Γ : list pterm) (t A : pterm) {struct n} : bool :=
  match n with 0 => false | S n =>
  match pinfer n Γ t, pwty n Γ A with
  | Some B, Some A' => match pwty n Γ B with Some B' => peqb C B' A' | None => false end
  | _, _ => false
  end end
with pcode (n : nat) (Γ : list pterm) (a : pterm) {struct n} : option lvl :=
  match n with 0 => None | S n =>
  match pinfer n Γ a with
  | Some T => match pwty n Γ T with Some (pSort e) => Some e | _ => None end
  | None => None
  end end.

(** A context checked type by type, the last first. *)
Fixpoint pwctx (n : nat) (Γ : list pterm) : bool :=
  match Γ with
  | nil => true
  | cons A Γ => pwctx n Γ && match pwty n Γ A with Some _ => true | None => false end
  end.

End Checker.
