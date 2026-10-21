(** A type checker for the multiplicative linear λ-calculus, proved
    sound and complete against the typing judgment, so typing is
    decidable. Instead of guessing how to split a context, the checker
    passes the variables a subterm leaves unused on to the next
    subterm.

    Source: Written here, following the input/output reading of linear
    contexts of Hodas and Miller (Logic Programming in a Fragment of
    Intuitionistic Linear Logic, Information and Computation 110(2),
    1994), the algorithmic linear typing of Walker, Substructural Type
    Systems, in Pierce (ed.), Advanced Topics in Types and Programming
    Languages, 2005, chapter 1, and the checker of `STLC/Checker.v`.

    System: Linear. Layer: algorithms.
    Dependencies: Linear.Syntax, Linear.Typing, Linear.Contexts, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.Linear Require Import Syntax Typing Contexts.
Import ListNotations.

(** * Type equality *)

Definition ty_eq_dec (A B : ty) : {A = B} + {A <> B}.
Proof. decide equality. Defined. (* computes: a decider, run by reduction *)

(** * Taking a variable *)

(** [take G x] is the type of [x] and [G] without it, when [x] is
    available in [G]. *)
Fixpoint take (G : ctx) (x : nat) : option (ty * ctx) :=
  match G, x with
  | Some A :: G, 0 => Some (A, None :: G)
  | a :: G, S x =>
      match take G x with
      | Some (A, D) => Some (A, a :: D)
      | None => None
      end
  | _, _ => None
  end.

(** * Synthesis with leftover variables *)

(** [infer G t = Some (A, D)]: [t] has type [A] using some of the
    variables available in [G], and [D] holds the rest. *)
Fixpoint infer (G : ctx) (t : tm) : option (ty * ctx) :=
  match t with
  | var x => take G x
  | lam A t =>
      match infer (Some A :: G) t with
      | Some (B, None :: D) => Some (TLolli A B, D)
      | _ => None
      end
  | app t u =>
      match infer G t with
      | Some (TLolli A B, D1) =>
          match infer D1 u with
          | Some (A', D2) => if ty_eq_dec A A' then Some (B, D2) else None
          | None => None
          end
      | _ => None
      end
  | unit => Some (TUnit, G)
  | letu t u =>
      match infer G t with
      | Some (TUnit, D1) => infer D1 u
      | _ => None
      end
  | pair t u =>
      match infer G t with
      | Some (A, D1) =>
          match infer D1 u with
          | Some (B, D2) => Some (TTensor A B, D2)
          | None => None
          end
      | None => None
      end
  | letp t u =>
      match infer G t with
      | Some (TTensor A B, D1) =>
          match infer (Some B :: Some A :: D1) u with
          | Some (C, None :: None :: D2) => Some (C, D2)
          | _ => None
          end
      | _ => None
      end
  end.

Fixpoint all_noneb (G : ctx) : bool :=
  match G with
  | [] => true
  | None :: G => all_noneb G
  | Some _ :: _ => false
  end.

(** [check G t A]: [t] has type [A] and uses every variable of [G]. *)
Definition check (G : ctx) (t : tm) (A : ty) : bool :=
  match infer G t with
  | Some (B, D) => if ty_eq_dec B A then all_noneb D else false
  | None => false
  end.

Example check_rejects_discard A B :
  check [] (lam A (lam B (var 1))) (TLolli A (TLolli B A)) = false.
Proof. reflexivity. Qed.

Lemma all_noneb_spec G : all_noneb G = true <-> all_none G.
Proof.
  induction G as [| [A|] G IH]; simpl.
  - split; [constructor | reflexivity].
  - split; [discriminate | intros H; inversion H].
  - rewrite IH. split; [constructor; assumption | now inversion 1].
Qed.

(** * Soundness *)

Lemma take_sound G x A D :
  take G x = Some (A, D) -> exists G1, sole G1 x A /\ split G G1 D.
Proof.
  revert x A D; induction G as [| a G IH]; intros [|x] A D H; simpl in H;
    try discriminate.
  - destruct a; [| discriminate]. injection H as <- <-.
    exists (Some t :: nones G). split.
    + constructor. apply all_none_nones.
    + constructor. apply split_comm, split_nones.
  - destruct (take G x) as [[B D']|] eqn:E; destruct a; cbn in H;
      try discriminate; injection H as <- <-;
      destruct (IH _ _ _ E) as [G1 [Hs Hsp]];
      exists (None :: G1);
      (split; [now constructor | constructor; assumption]).
Qed.

(** The used variables and the leftover ones split the input. *)
Theorem infer_sound t : forall G A D,
  infer G t = Some (A, D) -> exists G1, split G G1 D /\ has_type G1 t A.
Proof.
  induction t as [x | A t IH | t IHt u IHu | | t IHt u IHu | t IHt u IHu
                 | t IHt u IHu]; intros G T D H; simpl in H.
  - destruct (take_sound _ _ _ _ H) as [G1 [Hs Hsp]].
    exists G1. split; [exact Hsp | now constructor].
  - destruct (infer (Some A :: G) t) as [[B [|[|] D']]|] eqn:E;
      cbn in H; try discriminate.
    injection H as <- <-. destruct (IH _ _ _ E) as [G1 [Hsp Ht]].
    inversion Hsp; subst. eexists; split; [eassumption | now constructor].
  - destruct (infer G t) as [[[| A B |] D1]|] eqn:Et; cbn in H;
      try discriminate.
    destruct (infer D1 u) as [[A' D2]|] eqn:Eu; cbn in H; [| discriminate].
    destruct (ty_eq_dec A A') as [<- |]; [| discriminate].
    injection H as <- <-.
    destruct (IHt _ _ _ Et) as [G1 [Hs1 Ht]].
    destruct (IHu _ _ _ Eu) as [G2 [Hs2 Hu]].
    destruct (split_seq _ _ _ _ _ Hs1 Hs2) as [M [HM1 HM2]].
    exists M. split; [exact HM1 | econstructor; eassumption].
  - injection H as <- <-. exists (nones G).
    split; [apply split_comm, split_nones | constructor; apply all_none_nones].
  - destruct (infer G t) as [[[| |] D1]|] eqn:Et; cbn in H; try discriminate.
    destruct (IHt _ _ _ Et) as [G1 [Hs1 Ht]].
    destruct (IHu _ _ _ H) as [G2 [Hs2 Hu]].
    destruct (split_seq _ _ _ _ _ Hs1 Hs2) as [M [HM1 HM2]].
    exists M. split; [exact HM1 | econstructor; eassumption].
  - destruct (infer G t) as [[A D1]|] eqn:Et; cbn in H; [| discriminate].
    destruct (infer D1 u) as [[B D2]|] eqn:Eu; cbn in H; [| discriminate].
    injection H as <- <-.
    destruct (IHt _ _ _ Et) as [G1 [Hs1 Ht]].
    destruct (IHu _ _ _ Eu) as [G2 [Hs2 Hu]].
    destruct (split_seq _ _ _ _ _ Hs1 Hs2) as [M [HM1 HM2]].
    exists M. split; [exact HM1 | econstructor; eassumption].
  - destruct (infer G t) as [[[| | A B] D1]|] eqn:Et; cbn in H;
      try discriminate.
    destruct (infer (Some B :: Some A :: D1) u)
      as [[C [|[|] [|[|] D2]]]|] eqn:Eu; cbn in H; try discriminate.
    injection H as <- <-.
    destruct (IHt _ _ _ Et) as [G1 [Hs1 Ht]].
    destruct (IHu _ _ _ Eu) as [G2' [Hs2 Hu]].
    inversion Hs2; subst.
    match goal with H : split (Some A :: D1) _ _ |- _ =>
      inversion H; subst end.
    match goal with H : split D1 _ D2 |- _ =>
      destruct (split_seq _ _ _ _ _ Hs1 H) as [M [HM1 HM2]] end.
    exists M. split; [exact HM1 | econstructor; eassumption].
Qed.

(** * Completeness *)

Lemma take_complete G G1 D x A :
  sole G1 x A -> split G G1 D -> take G x = Some (A, D).
Proof.
  intros Hs. revert G D. induction Hs as [G1 A Han | G1 x A Hs IH];
    intros G D Hsp; inversion Hsp; subst; simpl.
  - now rewrite (split_all_none_l _ _ _ ltac:(eassumption) Han).
  - now rewrite (IH _ _ ltac:(eassumption)).
  - now rewrite (IH _ _ ltac:(eassumption)).
Qed.

Theorem infer_complete G1 t A : has_type G1 t A ->
  forall G D, split G G1 D -> infer G t = Some (A, D).
Proof.
  induction 1 as [G1 x A Hx | G1 A B t Ht IH
                 | G1 H1 H2 A B t u Hs Ht IHt Hu IHu
                 | G1 Han | G1 H1 H2 C t u Hs Ht IHt Hu IHu
                 | G1 H1 H2 A B t u Hs Ht IHt Hu IHu
                 | G1 H1 H2 A B C t u Hs Ht IHt Hu IHu];
    intros G D Hsp; simpl;
    try (destruct (split_assoc _ _ _ _ _ Hsp Hs) as [M [HM1 HM2]]).
  - eapply take_complete; eassumption.
  - now rewrite (IH (Some A :: G) (None :: D) (sp_left _ _ _ _ Hsp)).
  - rewrite (IHt _ _ HM2), (IHu _ _ HM1).
    now destruct (ty_eq_dec A A).
  - f_equal. f_equal. eapply split_all_none_l; eassumption.
  - rewrite (IHt _ _ HM2). apply IHu, HM1.
  - now rewrite (IHt _ _ HM2), (IHu _ _ HM1).
  - rewrite (IHt _ _ HM2).
    now rewrite (IHu (Some B :: Some A :: M) (None :: None :: D)
                   (sp_left _ _ _ _ (sp_left _ _ _ _ HM1))).
Qed.

(** * Decidability *)

Theorem check_correct G t A : check G t A = true <-> has_type G t A.
Proof.
  unfold check. split.
  - destruct (infer G t) as [[B D]|] eqn:E; [| discriminate].
    destruct (ty_eq_dec B A) as [<- |]; [| discriminate].
    intros HD. apply all_noneb_spec in HD.
    destruct (infer_sound _ _ _ _ E) as [G1 [Hs Ht]].
    now rewrite (split_all_none_r _ _ _ Hs HD).
  - intros H. rewrite (infer_complete _ _ _ H G (nones G) (split_nones G)).
    destruct (ty_eq_dec A A); [| contradiction].
    apply all_noneb_spec, all_none_nones.
Qed.

Theorem has_type_dec G t A : {has_type G t A} + {~ has_type G t A}.
Proof.
  destruct (check G t A) eqn:E.
  - left. now apply check_correct.
  - right. intros H. apply check_correct in H. congruence.
Defined. (* computes: a decider, run by reduction *)

Example check_swap A B :
  check [] (swap A B) (TLolli (TTensor A B) (TTensor B A)) = true.
Proof. apply check_correct, swap_typed. Qed.
