(** The decision of entailment between level constraints, for D5-Lvl
    (part (l1) of docs/plans/d5-levels.md), sound: [entails_split C k
    e1 e2] implies [e1 + k ≤ e2] at every assignment meeting [C]
    ([entails_split_sound]), and [centails] and [lentails_dec] decide a
    constraint and the side condition of level substitution
    ([lentails_dec_sound]). Constraints whose right sides are single
    atoms are decided by shortest paths ([entails_k]); a maximum on a
    constraint's right side is split by cases on the atom attaining it,
    one list of single-atom constraints per choice ([branches]), each
    decided by shortest paths. Completeness is not here (part (l5)).

    Source: Written here, following the scratch files `LevelEntail.v`
    (the decision, the examples) and `LevelSplit.v` (the tabulated
    decision, the split) of the experiment
    docs/experiments/level-variables.md. Difference: [centails] and
    [lentails_dec] decide by the split, where `LevelEntail.v`'s decided
    by shortest paths alone.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia PeanoNat ZArith Bool.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelAtoms LevelPaths.

(** * Single atoms on the right, by shortest paths *)

(** [a + k ≤ b] along a path. *)
Definition aentails (E : list edge) (k : nat) (a b : atom) : bool :=
  match dist E (fuel E) (fst a) (fst b) with
  | Some z => Z.leb (z + Z.of_nat (snd a) + Z.of_nat k) (Z.of_nat (snd b))
  | None => false
  end.

(** A cycle of negative weight: no assignment meets the constraints. *)
Definition incons (E : list edge) : bool :=
  existsb (fun u => match dist E (fuel E) u u with Some z => Z.ltb z 0 | None => false end) (enodes E).

(** [e1 + k ≤ e2] under [C], when [C]'s right sides are single atoms:
    the constraints are inconsistent (a cycle of negative weight), or
    each atom of [e1] plus [k] is below some atom of [e2] along a
    path. *)
Definition entails_k (C : list cstr) (k : nat) (e1 e2 : lvl) : bool :=
  let E := gedges C (map fst (lnf e1 ++ lnf e2)) in
  incons E || forallb (fun a => existsb (fun b => aentails E k a b) (lnf e2)) (lnf e1).

Theorem entails_k_sound C k e1 e2 : entails_k C k e1 e2 = true ->
  forall s, csat s C -> leval s e1 + k <= leval s e2.
Proof.
  unfold entails_k; set (E := gedges _ _); intros H s Hs.
  pose proof (gedges_valid s C (map fst (lnf e1 ++ lnf e2)) Hs) as HE; fold E in HE.
  apply orb_true_iff in H as [H | H].
  - exfalso; apply existsb_exists in H as (u & _ & Hu).
    destruct (dist E (fuel E) u u) as [z |] eqn:Ez; [| discriminate].
    apply Z.ltb_lt in Hu; pose proof (dist_sound _ _ (fuel E) u HE u z Ez); lia.
  - destruct (lnf_attained s e1) as (a & Ha & Ea).
    rewrite forallb_forall in H; specialize (H a Ha).
    apply existsb_exists in H as (b & Hb & Hab); pose proof (lnf_le s _ _ Hb).
    unfold aentails in Hab; destruct (dist E (fuel E) (fst a) (fst b)) as [z |] eqn:Ez; [| discriminate].
    apply Z.leb_le in Hab; pose proof (dist_sound _ _ (fuel E) _ HE _ z Ez).
    unfold aval in *; lia.
Qed.

(** * A maximum on the right of a constraint, by cases on the atom attaining it *)

(** An atom as a level expression. *)
Definition alvl (a : atom) : lvl :=
  match fst a with None => LNum (snd a) | Some x => Nat.iter (snd a) LSucc (LVar x) end.

Lemma leval_alvl s a : leval s (alvl a) = aval s a.
Proof.
  destruct a as [[x|] k]; unfold alvl, aval; cbn [fst snd nval]; [|cbn; lia].
  induction k as [|k IH]; [cbn; lia | rewrite Nat.iter_succ; cbn [leval]; rewrite IH; lia].
Qed.

(** Constraints as inequalities [e1 ≤ e2]. *)
Definition cles (c : cstr) : list (lvl * lvl) :=
  match c with
  | CLt e1 e2 => cons (LSucc e1, e2) nil
  | CLe e1 e2 => cons (e1, e2) nil
  | CEq e1 e2 => cons (e1, e2) (cons (e2, e1) nil)
  end.

(** An assignment meets a list of inequalities. *)
Definition psat (s : nat -> nat) (P : list (lvl * lvl)) : Prop :=
  forall q, In q P -> leval s (fst q) <= leval s (snd q).

Lemma cles_sat s C : csat s C -> psat s (flat_map cles C).
Proof.
  intros H q Hq; apply in_flat_map in Hq as (c & Hc & Hq); specialize (H c Hc).
  destruct c; cbn in H, Hq; repeat destruct Hq as [<- | Hq]; cbn; try lia; contradiction.
Qed.

(** One branch per choice, for each inequality, of the atom of its right side
    that attains the maximum: the left side is below that atom, and so is every
    other atom of the right side. *)
Definition branch1 (p : lvl * lvl) (a : atom) : list (lvl * lvl) :=
  cons (fst p, alvl a) (map (fun b => (alvl b, alvl a)) (lnf (snd p))).

Definition branches (P : list (lvl * lvl)) : list (list (lvl * lvl)) :=
  fold_right (fun p Bs => flat_map (fun a => map (fun B => branch1 p a ++ B) Bs) (lnf (snd p))) (cons nil nil) P.

Lemma branches_cover s P : psat s P -> exists B, In B (branches P) /\ psat s B.
Proof.
  induction P as [|p P IH]; intros H.
  { exists nil; split; [left; reflexivity | intros q []]. }
  destruct IH as (B & HB & HsB); [intros q Hq; apply H; right; exact Hq |].
  destruct (lnf_attained s (snd p)) as (a & Ha & Hav).
  exists (branch1 p a ++ B); split.
  - apply in_flat_map; exists a; split; [exact Ha | apply in_map; exact HB].
  - intros q Hq; apply in_app_or in Hq as [Hq | Hq]; [| exact (HsB q Hq)].
    pose proof (H p (or_introl eq_refl)) as Hp.
    destruct Hq as [<- | Hq]; cbn [fst snd]; rewrite ?leval_alvl; [lia |].
    apply in_map_iff in Hq as (b & <- & Hb); cbn [fst snd]; rewrite !leval_alvl.
    pose proof (lnf_le s _ _ Hb); lia.
Qed.

(** A branch as constraints. *)
Definition pcstr (B : list (lvl * lvl)) : list cstr := map (fun q => CLe (fst q) (snd q)) B.

(** [e1 + k ≤ e2] by shortest paths in every branch. *)
Definition entails_split (C : list cstr) (k : nat) (e1 e2 : lvl) : bool :=
  forallb (fun B => entails_k (pcstr B) k e1 e2) (branches (flat_map cles C)).

Theorem entails_split_sound C k e1 e2 : entails_split C k e1 e2 = true ->
  forall s, csat s C -> leval s e1 + k <= leval s e2.
Proof.
  intros H s Hs; destruct (branches_cover s _ (cles_sat s C Hs)) as (B & HB & HsB).
  unfold entails_split in H; rewrite forallb_forall in H.
  refine (entails_k_sound _ _ _ _ (H B HB) s _).
  intros c Hc; apply in_map_iff in Hc as (q & <- & Hq); exact (HsB q Hq).
Qed.

(** * Constraints and level substitution *)

Definition centails (C : list cstr) (c : cstr) : bool :=
  match c with
  | CLt e1 e2 => entails_split C 1 e1 e2
  | CLe e1 e2 => entails_split C 0 e1 e2
  | CEq e1 e2 => entails_split C 0 e1 e2 && entails_split C 0 e2 e1
  end.

Theorem centails_sound C c : centails C c = true -> forall s, csat s C -> csat1 s c.
Proof.
  destruct c; cbn; intros H s Hs.
  - pose proof (entails_split_sound _ _ _ _ H s Hs); lia.
  - pose proof (entails_split_sound _ _ _ _ H s Hs); lia.
  - apply andb_true_iff in H as [H1 H2].
    pose proof (entails_split_sound _ _ _ _ H1 s Hs); pose proof (entails_split_sound _ _ _ _ H2 s Hs); lia.
Qed.

(** The side condition of level substitution. *)
Definition lentails_dec (C' : list cstr) (th : nat -> lvl) (C : list cstr) : bool :=
  forallb (fun c => centails C' (csub th c)) C.

Theorem lentails_dec_sound C' th C : lentails_dec C' th C = true -> lentails C' th C.
Proof.
  intros H s Hs c Hc; apply csat1_csub.
  unfold lentails_dec in H; rewrite forallb_forall in H; exact (centails_sound _ _ (H c Hc) s Hs).
Qed.

(** * Examples, by [vm_compute] *)

(** Along a path, through a maximum on the left, from a number, under a
    successor, and from inconsistent constraints. *)
Example entails_path :
  entails_k (cons (CLe (LVar 0) (LVar 1)) (cons (CLt (LVar 1) (LVar 2)) nil)) 1 (LVar 0) (LVar 2) = true.
Proof. vm_compute; reflexivity. Qed.

Example entails_max_left :
  entails_k (cons (CLe (LVar 0) (LVar 2)) (cons (CLe (LVar 1) (LVar 2)) nil)) 0
    (LMax (LVar 0) (LVar 1)) (LVar 2) = true.
Proof. vm_compute; reflexivity. Qed.

Example entails_const : entails_k nil 1 (LNum 0) (LSucc (LVar 0)) = true.
Proof. vm_compute; reflexivity. Qed.

Example entails_incons : entails_k (cons (CLt (LVar 0) (LVar 0)) nil) 0 (LNum 5) (LNum 0) = true.
Proof. vm_compute; reflexivity. Qed.

(** A maximum on the right of a constraint gives no edge, so shortest
    paths alone refuse [u ≤ max(v, w)] from itself; the split accepts
    it. *)
Example entails_max_right_refused :
  entails_k (cons (CLe (LVar 0) (LMax (LVar 1) (LVar 2))) nil) 0 (LVar 0) (LMax (LVar 1) (LVar 2)) = false.
Proof. vm_compute; reflexivity. Qed.

Example entails_max_right_split :
  entails_split (cons (CLe (LVar 0) (LMax (LVar 1) (LVar 2))) nil) 0 (LVar 0) (LMax (LVar 1) (LVar 2)) = true.
Proof. vm_compute; reflexivity. Qed.

(** An entailment that needs the cases: [u ≤ max(v, w)], [v ≤ x] and
    [w ≤ x] give [u ≤ x]. *)
Example entails_cases_split :
  entails_split (cons (CLe (LVar 0) (LMax (LVar 1) (LVar 2)))
    (cons (CLe (LVar 1) (LVar 3)) (cons (CLe (LVar 2) (LVar 3)) nil))) 0 (LVar 0) (LVar 3) = true.
Proof. vm_compute; reflexivity. Qed.

Example entails_cases_refused :
  entails_k (cons (CLe (LVar 0) (LMax (LVar 1) (LVar 2)))
    (cons (CLe (LVar 1) (LVar 3)) (cons (CLe (LVar 2) (LVar 3)) nil))) 0 (LVar 0) (LVar 3) = false.
Proof. vm_compute; reflexivity. Qed.

(** Rocq's [up@{u v | u <= v}] used at [w] and [max(w, x)]: the
    instantiated constraint is decided. *)
Example lentails_up_at_max :
  lentails_dec nil (fun n => match n with 0 => LVar 0 | _ => LMax (LVar 0) (LVar 1) end)
    (cons (CLe (LVar 0) (LVar 1)) nil) = true.
Proof. vm_compute; reflexivity. Qed.
