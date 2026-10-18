(** Linear typing is stable under weakening and strengthening by an
    unused variable, and under substituting a term for a variable that
    is used once.

    Source: Written here, following the substitution lemma of Walker,
    Substructural Type Systems, in Pierce (ed.), Advanced Topics in
    Types and Programming Languages, 2005, chapter 1, stated at a de
    Bruijn index: the substituted term's context is split off from the
    result's context.

    System: Linear. Layer: syntactic metatheory.
    Dependencies: Linear.Syntax, Linear.Typing, Linear.Contexts, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.Linear Require Import Syntax Typing Contexts.
Import ListNotations.

(** * Weakening by an unused variable *)

Lemma up_up_ren_shift_at k x :
  up_ren (up_ren (shift_at k)) x = shift_at (S (S k)) x.
Proof.
  rewrite (up_ren_ext _ _ (up_ren_shift_at k)). apply up_ren_shift_at.
Qed.

Lemma typing_weaken_at G t A : has_type G t A ->
  forall k G', ins None k G G' -> has_type G' (ren (shift_at k) t) A.
Proof.
  induction 1 as [G x A Hx | G A B t Ht IH | G G1 G2 A B t u Hs Ht IHt Hu IHu
                 | G Han | G G1 G2 C t u Hs Ht IHt Hu IHu
                 | G G1 G2 A B t u Hs Ht IHt Hu IHu
                 | G G1 G2 A B C t u Hs Ht IHt Hu IHu];
    intros k G' Hi; simpl;
    try (destruct (split_ins _ _ _ _ _ Hs Hi)
           as [G1' [G2' [Hi1 [Hi2 Hs']]]]).
  - constructor. eapply sole_ins; eassumption.
  - constructor. rewrite (ren_ext _ _ _ (up_ren_shift_at k)).
    apply IH. now constructor.
  - econstructor; eauto.
  - constructor. eapply all_none_ins; eassumption.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; [eassumption | eauto |].
    rewrite (ren_ext _ _ _ (up_up_ren_shift_at k)).
    apply IHu. now do 2 constructor.
Qed.

Corollary typing_weaken G t A :
  has_type G t A -> has_type (None :: G) (ren S t) A.
Proof.
  intros H.
  replace (ren S t) with (ren (shift_at 0) t) by (apply ren_ext; reflexivity).
  eapply typing_weaken_at; [eassumption | constructor].
Qed.

(** * Strengthening by an unused variable *)

Lemma up_up_subst_at k v x :
  up (up (subst_at k v)) x = subst_at (S (S k)) (ren S (ren S v)) x.
Proof. rewrite (up_ext _ _ (up_subst_at k v)). apply up_subst_at. Qed.

(** Substituting for a variable that is not available changes nothing
    but the indices. *)
Lemma typing_strengthen G' t A : has_type G' t A ->
  forall k G, ins None k G G' ->
  forall v, has_type G (subst (subst_at k v) t) A.
Proof.
  induction 1 as [G' x A Hx | G' A B t Ht IH
                 | G' G1 G2 A B t u Hs Ht IHt Hu IHu
                 | G' Han | G' G1 G2 C t u Hs Ht IHt Hu IHu
                 | G' G1 G2 A B t u Hs Ht IHt Hu IHu
                 | G' G1 G2 A B C t u Hs Ht IHt Hu IHu];
    intros k G0 Hi v; simpl;
    try (destruct (split_ins_inv _ _ _ _ _ Hs Hi)
           as [G1' [G2' [Hi1 [Hi2 Hs']]]]).
  - destruct (sole_ins_inv _ _ _ _ _ Hi Hx) as [[Hlt Hy] | [Hlt Hy]];
      unfold subst_at.
    + apply Nat.compare_lt_iff in Hlt. rewrite Hlt. now constructor.
    + apply Nat.compare_gt_iff in Hlt. rewrite Hlt. now constructor.
  - constructor. rewrite (subst_ext _ _ _ (up_subst_at k v)).
    apply IH. now constructor.
  - econstructor; eauto.
  - constructor. eapply all_none_ins_inv; eassumption.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; [eassumption | eauto |].
    rewrite (subst_ext _ _ _ (up_up_subst_at k v)).
    apply IHu. now do 2 constructor.
Qed.

(** * Linear substitution *)

(** How the contexts of a binary rule meet a substitution: the
    substituted variable is available on exactly one side, and the
    context of the substituted term joins that side. *)
Lemma split_subst G' H1 H2 k G1 A Gv G :
  split G' H1 H2 -> ins (Some A) k G1 G' -> split G G1 Gv ->
  (exists H1' H2' M, ins (Some A) k H1' H1 /\ ins None k H2' H2 /\
     split M H1' Gv /\ split G M H2') \/
  (exists H1' H2' M, ins None k H1' H1 /\ ins (Some A) k H2' H2 /\
     split M H2' Gv /\ split G H1' M).
Proof.
  intros Hs Hi Hv.
  destruct (split_ins_some _ _ _ _ _ _ Hs Hi)
    as [[H1' [H2' [Ha [Hb Hc]]]] | [H1' [H2' [Ha [Hb Hc]]]]].
  - left. destruct (split_assoc _ _ _ _ _ Hv (split_comm _ _ _ Hc))
      as [M [HM1 HM2]].
    exists H1', H2', M. repeat split; auto using split_comm.
  - right. destruct (split_assoc _ _ _ _ _ Hv Hc) as [M [HM1 HM2]].
    exists H1', H2', M. repeat split; auto.
Qed.

Ltac split_subst_case H Hi Hv :=
  destruct (split_subst _ _ _ _ _ _ _ _ H Hi Hv)
    as [[H1' [H2' [M [Ha [Hb [Hc Hd]]]]]]
       | [H1' [H2' [M [Ha [Hb [Hc Hd]]]]]]].

Lemma typing_subst G' t B : has_type G' t B ->
  forall k G1 A, ins (Some A) k G1 G' ->
  forall Gv v G, has_type Gv v A -> split G G1 Gv ->
  has_type G (subst (subst_at k v) t) B.
Proof.
  induction 1 as [G' x A Hx | G' A B t Ht IH
                 | G' G1 G2 A B t u Hsp Ht IHt Hu IHu
                 | G' Han | G' G1 G2 C t u Hsp Ht IHt Hu IHu
                 | G' G1 G2 A B t u Hsp Ht IHt Hu IHu
                 | G' G1 G2 A B C t u Hsp Ht IHt Hu IHu];
    intros k G1' A0 Hi Gv v G0 Hv Hs; simpl;
    try (split_subst_case Hsp Hi Hs).
  - destruct (sole_ins_some _ _ _ _ _ _ Hi Hx) as [-> [-> Han']].
    rewrite (split_all_none_l _ _ _ Hs Han').
    unfold subst_at. now rewrite Nat.compare_refl.
  - constructor. rewrite (subst_ext _ _ _ (up_subst_at k v)).
    eapply IH; [apply ins_there, Hi | apply typing_weaken, Hv |].
    now constructor.
  - econstructor; [exact Hd | eapply IHt; eauto |].
    eapply typing_strengthen; eauto.
  - econstructor; [exact Hd | eapply typing_strengthen; eauto |].
    eapply IHu; eauto.
  - exfalso. eapply all_none_ins_some; eassumption.
  - econstructor; [exact Hd | eapply IHt; eauto |].
    eapply typing_strengthen; eauto.
  - econstructor; [exact Hd | eapply typing_strengthen; eauto |].
    eapply IHu; eauto.
  - econstructor; [exact Hd | eapply IHt; eauto |].
    eapply typing_strengthen; eauto.
  - econstructor; [exact Hd | eapply typing_strengthen; eauto |].
    eapply IHu; eauto.
  - econstructor; [exact Hd | eapply IHt; eauto |].
    rewrite (subst_ext _ _ _ (up_up_subst_at k v)).
    eapply typing_strengthen; [eassumption | do 2 apply ins_there; exact Hb].
  - econstructor; [exact Hd | eapply typing_strengthen; eauto |].
    rewrite (subst_ext _ _ _ (up_up_subst_at k v)).
    eapply IHu;
      [do 2 apply ins_there; exact Hb
      | apply typing_weaken, typing_weaken, Hv |].
    now do 2 constructor.
Qed.

(** Substitution for index 0. *)
Corollary typing_subst1 G1 Gv G t v A B :
  has_type (Some A :: G1) t B -> has_type Gv v A -> split G G1 Gv ->
  has_type G (subst1 v t) B.
Proof.
  intros Ht Hv Hs. unfold subst1.
  replace (subst (scons v var) t) with (subst (subst_at 0 v) t)
    by (apply subst_ext, subst_at_0).
  eapply typing_subst; [eassumption | constructor | eassumption | eassumption].
Qed.
