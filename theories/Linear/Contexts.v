(** Lemmas about linear contexts: splitting is commutative and
    associative, and splitting and the sole available variable commute
    with inserting an entry at an index.

    Source: Written here. Splitting as a ternary relation on contexts
    of one length follows Walker, Substructural Type Systems, in Pierce
    (ed.), Advanced Topics in Types and Programming Languages, 2005,
    chapter 1; the insertion relation is this development's way to
    state weakening and substitution at a de Bruijn index.

    System: Linear. Layer: syntactic metatheory.
    Dependencies: Linear.Syntax, Linear.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.Linear Require Import Syntax Typing.
Import ListNotations.

(** [ins a k G G']: [G'] is [G] with [a] inserted at index [k]. *)
Inductive ins (a : option ty) : nat -> ctx -> ctx -> Prop :=
| ins_here G : ins a 0 G (a :: G)
| ins_there k b G G' : ins a k G G' -> ins a (S k) (b :: G) (b :: G').

(** * Splitting *)

Lemma split_comm G G1 G2 : split G G1 G2 -> split G G2 G1.
Proof. induction 1; constructor; assumption. Qed.

Lemma split_all_none_l G G1 G2 : split G G1 G2 -> all_none G1 -> G = G2.
Proof.
  induction 1; intros Hn; inversion Hn; subst; f_equal; auto.
Qed.

(** [(H1 + H2) + G2 = H1 + (H2 + G2)]. *)
Lemma split_assoc G G1 G2 H1 H2 :
  split G G1 G2 -> split G1 H1 H2 ->
  exists M, split M H2 G2 /\ split G H1 M.
Proof.
  intros HG. revert H1 H2.
  induction HG; intros H1 H2 Hs; inversion Hs; subst;
    try match goal with
    | Hs' : split G1 _ _ |- _ =>
        destruct (IHHG _ _ Hs') as [M [HM1 HM2]]
    end;
    eexists; split; constructor; eassumption.
Qed.

(** Splitting [G] into [G1] and [D1], then [D1] into [G2] and [D2],
    splits [G] into [G1 + G2] and [D2]. *)
Lemma split_seq G G1 D1 G2 D2 :
  split G G1 D1 -> split D1 G2 D2 ->
  exists M, split G M D2 /\ split M G1 G2.
Proof.
  intros H1 H2.
  destruct (split_assoc _ _ _ _ _ (split_comm _ _ _ H1)
              (split_comm _ _ _ H2)) as [M [HM1 HM2]].
  exists M. split; apply split_comm; assumption.
Qed.

(** * Contexts with nothing available *)

Definition nones (G : ctx) : ctx := map (fun _ => None) G.

Lemma split_nones G : split G G (nones G).
Proof. induction G as [| [A|] G IH]; constructor; exact IH. Qed.

Lemma all_none_nones G : all_none (nones G).
Proof. induction G; constructor; assumption. Qed.

Lemma split_all_none_r G G1 G2 : split G G1 G2 -> all_none G2 -> G = G1.
Proof.
  intros Hs Hn. symmetry.
  apply (split_all_none_l _ _ _ (split_comm _ _ _ Hs)) in Hn. congruence.
Qed.

(** * Availability and insertion *)

Lemma all_none_ins G G' k : ins None k G G' -> all_none G -> all_none G'.
Proof.
  induction 1; intros Hn; [constructor; exact Hn |].
  inversion Hn; subst. constructor. auto.
Qed.

Lemma all_none_ins_inv G G' k :
  ins None k G G' -> all_none G' -> all_none G.
Proof.
  induction 1; intros Hn; inversion Hn; subst; [assumption |].
  constructor. auto.
Qed.

Lemma all_none_ins_some G G' k A :
  ins (Some A) k G G' -> all_none G' -> False.
Proof. induction 1; intros Hn; inversion Hn; auto. Qed.

Lemma sole_ins G G' k x A :
  ins None k G G' -> sole G x A -> sole G' (shift_at k x) A.
Proof.
  intros Hi. revert x. induction Hi as [G | k b G G' Hi IH]; intros x Hs.
  - now constructor.
  - inversion Hs; subst.
    + constructor. eapply all_none_ins; eassumption.
    + rewrite <- up_ren_shift_at. simpl. constructor. auto.
Qed.

Lemma sole_ins_inv G G' k x A :
  ins None k G G' -> sole G' x A ->
  (x < k /\ sole G x A) \/ (k < x /\ sole G (pred x) A).
Proof.
  intros Hi. revert x. induction Hi as [G | k b G G' Hi IH]; intros x Hs.
  - inversion Hs; subst. right. split; [lia | assumption].
  - inversion Hs as [G0 A0 Han | G0 y A0 Hs']; subst.
    + left. split; [lia |]. constructor. eapply all_none_ins_inv; eauto.
    + destruct (IH _ Hs') as [[Hy Hy'] | [Hy Hy']].
      * left. split; [lia | now constructor].
      * right. split; [lia |]. destruct y; [lia |]. now constructor.
Qed.

Lemma sole_ins_some G G' k x A B :
  ins (Some A) k G G' -> sole G' x B -> x = k /\ B = A /\ all_none G.
Proof.
  intros Hi. revert x. induction Hi as [G | k b G G' Hi IH]; intros x Hs.
  - now inversion Hs; subst.
  - inversion Hs as [G0 A0 Han | G0 y A0 Hs']; subst.
    + exfalso. eapply all_none_ins_some; eauto.
    + destruct (IH _ Hs') as [-> [-> HG]]. repeat split. now constructor.
Qed.

(** * Splitting and insertion *)

Lemma split_ins G G1 G2 G' k :
  split G G1 G2 -> ins None k G G' ->
  exists G1' G2', ins None k G1 G1' /\ ins None k G2 G2' /\
                  split G' G1' G2'.
Proof.
  intros Hs Hi. revert G1 G2 Hs.
  induction Hi; intros G1 G2 Hs.
  - do 2 eexists. repeat split; [constructor | constructor |].
    now constructor.
  - inversion Hs as [| ? ? ? Hs' | ? ? ? ? Hs' | ? ? ? ? Hs']; subst;
      destruct (IHHi _ _ Hs') as [G1' [G2' [Ha [Hb Hc]]]];
      do 2 eexists; repeat split; constructor; eassumption.
Qed.

Lemma split_ins_inv G' H1 H2 G k :
  split G' H1 H2 -> ins None k G G' ->
  exists H1' H2', ins None k H1' H1 /\ ins None k H2' H2 /\
                  split G H1' H2'.
Proof.
  intros Hs Hi. revert H1 H2 Hs.
  induction Hi; intros H1 H2 Hs;
    inversion Hs as [| ? ? ? Hs' | ? ? ? ? Hs' | ? ? ? ? Hs']; subst.
  - do 2 eexists. repeat split; [constructor | constructor | assumption].
  - destruct (IHHi _ _ Hs') as [H1' [H2' [Ha [Hb Hc]]]].
    do 2 eexists. repeat split; constructor; eassumption.
  - destruct (IHHi _ _ Hs') as [H1' [H2' [Ha [Hb Hc]]]].
    do 2 eexists. repeat split; constructor; eassumption.
  - destruct (IHHi _ _ Hs') as [H1' [H2' [Ha [Hb Hc]]]].
    do 2 eexists. repeat split; constructor; eassumption.
Qed.

Lemma split_ins_some G' H1 H2 G k A :
  split G' H1 H2 -> ins (Some A) k G G' ->
  (exists H1' H2', ins (Some A) k H1' H1 /\ ins None k H2' H2 /\
                   split G H1' H2') \/
  (exists H1' H2', ins None k H1' H1 /\ ins (Some A) k H2' H2 /\
                   split G H1' H2').
Proof.
  intros Hs Hi. revert H1 H2 Hs.
  induction Hi; intros H1 H2 Hs;
    inversion Hs as [| ? ? ? Hs' | ? ? ? ? Hs' | ? ? ? ? Hs']; subst.
  - left. do 2 eexists.
    repeat split; [constructor | constructor | assumption].
  - right. do 2 eexists.
    repeat split; [constructor | constructor | assumption].
  - destruct (IHHi _ _ Hs') as [Hl | Hr]; [left | right].
    + destruct Hl as [H1' [H2' [Ha [Hb Hc]]]].
      do 2 eexists; repeat split; constructor; eassumption.
    + destruct Hr as [H1' [H2' [Ha [Hb Hc]]]].
      do 2 eexists; repeat split; constructor; eassumption.
  - destruct (IHHi _ _ Hs') as [Hl | Hr]; [left | right].
    + destruct Hl as [H1' [H2' [Ha [Hb Hc]]]].
      do 2 eexists; repeat split; constructor; eassumption.
    + destruct Hr as [H1' [H2' [Ha [Hb Hc]]]].
      do 2 eexists; repeat split; constructor; eassumption.
  - destruct (IHHi _ _ Hs') as [Hl | Hr]; [left | right].
    + destruct Hl as [H1' [H2' [Ha [Hb Hc]]]].
      do 2 eexists; repeat split; constructor; eassumption.
    + destruct Hr as [H1' [H2' [Ha [Hb Hc]]]].
      do 2 eexists; repeat split; constructor; eassumption.
Qed.
