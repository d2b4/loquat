(** Typing in amortized resource analysis is stable under substituting
    a closed value for a variable: the value's typing cost, which is its
    potential, joins the bound. A variable used several times shares
    its type, so the value's potential is split between its uses.

    Source: Written here, following the potential of values (§5) and its
    preservation under sharing (§6, Lemma 6, p. 8) in Hoffmann, Aehlig
    and Hofmann (Multivariate Amortized Resource Analysis, POPL 2011,
    preprint of 2010-11-08), restated for a substitution semantics: a
    closed value is typed at a cost equal to its potential. Substitution
    at an index as in `Linear/Substitution.v`.

    System: AARA. Layer: syntactic metatheory.
    Dependencies: AARA.Syntax, AARA.Typing, AARA.Contexts, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.AARA Require Import Syntax Typing Contexts.
Import ListNotations.

Section Substitution.
Variable sig : nat -> fdecl.
Local Notation has_type := (has_type sig).

(** * Weakening at the end of the context *)

Lemma typing_app G t A q :
  has_type G t A q -> forall D, has_type (G ++ D) t A q.
Proof.
  induction 1 as [G x A Hx | G | G | G | G G1 G2 A B t u q1 q2 Hs Ht IHt Hu IHu
                 | G p A | G G1 G2 p A t u q1 q2 Hs Ht IHt Hu IHu
                 | G G1 G2 B c t e q1 q2 Hs Hc IHc Ht IHt He IHe
                 | G G1 G2 A B C t u q1 q2 Hs Ht IHt Hu IHu
                 | G G1 G2 p A C t u v q1 q2 Hs Ht IHt Hu IHu Hv IHv
                 | G G1 G2 A B t u q1 q2 Hs Ht IHt Hu IHu
                 | G f t q Ht IHt | G n | G t A q q' Ht IHt Hle];
    intros D;
    try (pose proof (split_app _ _ _ _ _ _ Hs (split_zeros D)) as Hs').
  - constructor. rewrite nth_error_app1; [exact Hx |].
    apply nth_error_Some. congruence.
  - constructor.
  - constructor.
  - constructor.
  - eapply T_pair; [exact Hs' | apply IHt | apply IHu].
  - constructor.
  - eapply T_cons; [exact Hs' | apply IHt | apply IHu].
  - eapply T_ite; [exact Hs' | apply IHc | apply IHt | apply IHe].
  - eapply T_matchp; [exact Hs' | apply IHt | apply (IHu (zeros D))].
  - eapply T_matchl;
      [exact Hs' | apply IHt | apply IHu | apply (IHv (zeros D))].
  - eapply T_let; [exact Hs' | apply IHt | apply (IHu (zeros D))].
  - constructor. apply IHt.
  - constructor.
  - eapply T_sub; [apply IHt | exact Hle].
Qed.

Corollary typing_closed G t A q : has_type [] t A q -> has_type G t A q.
Proof. intros H. exact (typing_app _ _ _ _ H G). Qed.

(** * Values *)

(** A value has no variables. *)
Lemma ren_value v xi : value v -> ren xi v = v.
Proof. induction 1; simpl; congruence. Qed.

Lemma up_subst_at_value k v y :
  value v -> up (subst_at k v) y = subst_at (S k) v y.
Proof. intros Hv. rewrite up_subst_at, ren_value; auto. Qed.

Lemma up_up_subst_at_value k v y :
  value v -> up (up (subst_at k v)) y = subst_at (S (S k)) v y.
Proof.
  intros Hv. rewrite (up_ext _ _ (fun x => up_subst_at_value k v x Hv)).
  now apply up_subst_at_value.
Qed.

(** The potential of a value splits along a sharing of its type. *)
Lemma value_share v A c : value v -> has_type [] v A c ->
  forall A1 A2, share A A1 A2 ->
  exists c1 c2, c1 + c2 <= c /\ has_type [] v A1 c1 /\ has_type [] v A2 c2.
Proof.
  intros Hv Ht. remember ([] : ctx) as G eqn:HG. revert Hv.
  induction Ht as [G x A Hx | G | G | G | G G1 G2 A B t u q1 q2 Hs Ht IHt Hu IHu
                  | G p A | G G1 G2 p A t u q1 q2 Hs Ht IHt Hu IHu
                  | | | | | | | G t A q q' Ht IHt Hle];
    intros Hv A1 A2 Hsh; subst; try (inversion Hv; fail).
  - inversion Hsh; subst. exists 0, 0. repeat split; [lia | constructor ..].
  - inversion Hsh; subst. exists 0, 0. repeat split; [lia | constructor ..].
  - inversion Hsh; subst. exists 0, 0. repeat split; [lia | constructor ..].
  - destruct (split_nil _ _ Hs) as [-> ->]. inversion Hv; subst.
    inversion Hsh as [| | A0 B0 A1' A2' B1 B2 HA HB | ]; subst.
    destruct (IHt eq_refl ltac:(assumption) _ _ HA)
      as (a1 & a2 & Ha & Ha1 & Ha2).
    destruct (IHu eq_refl ltac:(assumption) _ _ HB)
      as (b1 & b2 & Hb & Hb1 & Hb2).
    exists (a1 + b1), (a2 + b2). split; [lia |].
    split; eapply T_pair; eauto; constructor.
  - inversion Hsh; subst. exists 0, 0. repeat split; [lia | constructor ..].
  - destruct (split_nil _ _ Hs) as [-> ->]. inversion Hv; subst.
    inversion Hsh as [| | | p0 p1 p2 A0 A1' A2' Hp HA]; subst.
    destruct (IHt eq_refl ltac:(assumption) _ _ HA)
      as (a1 & a2 & Ha & Ha1 & Ha2).
    destruct (IHu eq_refl ltac:(assumption) _ _ Hsh)
      as (b1 & b2 & Hb & Hb1 & Hb2).
    exists (a1 + b1 + p1), (a2 + b2 + p2). split; [lia |].
    split; eapply T_cons; eauto; constructor.
  - destruct (IHt eq_refl Hv _ _ Hsh) as (c1 & c2 & Hc & H1 & H2).
    exists c1, c2. split; [lia | auto].
Qed.

(** * Substitution *)

Lemma typing_subst G' t B q : has_type G' t B q ->
  forall k G A, ins A k G G' -> forall v c, value v -> has_type [] v A c ->
  has_type G (subst (subst_at k v) t) B (q + c).
Proof.
  induction 1 as [G' x B Hx | G' | G' | G'
                 | G' G1 G2 A0 B t u q1 q2 Hs Ht IHt Hu IHu
                 | G' p A0 | G' G1 G2 p A0 t u q1 q2 Hs Ht IHt Hu IHu
                 | G' G1 G2 B c t e q1 q2 Hs Hc IHc Ht IHt He IHe
                 | G' G1 G2 A0 B C t u q1 q2 Hs Ht IHt Hu IHu
                 | G' G1 G2 p A0 C t u w q1 q2 Hs Ht IHt Hu IHu Hw IHw
                 | G' G1 G2 A0 B t u q1 q2 Hs Ht IHt Hu IHu
                 | G' f t q Ht IHt | G' n | G' t B q q' Ht IHt Hle];
    intros k G A Hi v c0 Hval Hv; simpl;
    try (destruct (split_ins_inv _ _ _ _ _ _ Hs Hi)
           as (A1 & A2 & H1 & H2 & Hsh & Hi1 & Hi2 & Hsp);
         destruct (value_share _ _ _ Hval Hv _ _ Hsh)
           as (c1 & c2 & Hc12 & Hv1 & Hv2));
    try (eapply T_sub; [constructor | lia]; fail).
  - unfold subst_at.
    destruct (nth_ins_inv _ _ _ _ _ _ Hi Hx)
      as [[-> ->] | [[Hlt Hy] | [Hlt Hy]]].
    + rewrite Nat.compare_refl. now apply typing_closed.
    + apply Nat.compare_lt_iff in Hlt. rewrite Hlt.
      eapply T_sub; [constructor; exact Hy | lia].
    + apply Nat.compare_gt_iff in Hlt. rewrite Hlt.
      eapply T_sub; [constructor; exact Hy | lia].
  - pose proof (IHt _ _ _ Hi1 _ _ Hval Hv1) as Ht'.
    pose proof (IHu _ _ _ Hi2 _ _ Hval Hv2) as Hu'.
    eapply T_sub; [eapply T_pair; [exact Hsp | exact Ht' | exact Hu'] | lia].
  - pose proof (IHt _ _ _ Hi1 _ _ Hval Hv1) as Ht'.
    pose proof (IHu _ _ _ Hi2 _ _ Hval Hv2) as Hu'.
    eapply T_sub; [eapply T_cons; [exact Hsp | exact Ht' | exact Hu'] | lia].
  - pose proof (IHc _ _ _ Hi1 _ _ Hval Hv1) as Hc'.
    pose proof (IHt _ _ _ Hi2 _ _ Hval Hv2) as Ht'.
    pose proof (IHe _ _ _ Hi2 _ _ Hval Hv2) as He'.
    eapply T_sub;
      [eapply T_ite; [exact Hsp | exact Hc' | exact Ht' | exact He'] | lia].
  - rewrite (subst_ext _ _ _ (fun y => up_up_subst_at_value k v y Hval)).
    pose proof (IHt _ _ _ Hi1 _ _ Hval Hv1) as Ht'.
    pose proof (IHu _ _ _ (ins_there _ _ _ _ _ (ins_there _ _ _ _ _ Hi2))
                  _ _ Hval Hv2) as Hu'.
    eapply T_sub; [eapply T_matchp; [exact Hsp | exact Ht' | exact Hu'] | lia].
  - rewrite (subst_ext _ _ _ (fun y => up_up_subst_at_value k v y Hval)).
    pose proof (IHt _ _ _ Hi1 _ _ Hval Hv1) as Ht'.
    pose proof (IHu _ _ _ Hi2 _ _ Hval Hv2) as Hu'.
    pose proof (IHw _ _ _ (ins_there _ _ _ _ _ (ins_there _ _ _ _ _ Hi2))
                  _ _ Hval Hv2) as Hw'.
    replace (q2 + p + c2) with (q2 + c2 + p) in Hw' by lia.
    eapply T_sub;
      [eapply T_matchl; [exact Hsp | exact Ht' | exact Hu' | exact Hw'] | lia].
  - rewrite (subst_ext _ _ _ (fun y => up_subst_at_value k v y Hval)).
    pose proof (IHt _ _ _ Hi1 _ _ Hval Hv1) as Ht'.
    pose proof (IHu _ _ _ (ins_there _ _ _ _ _ Hi2) _ _ Hval Hv2) as Hu'.
    eapply T_sub; [eapply T_let; [exact Hsp | exact Ht' | exact Hu'] | lia].
  - eapply T_sub; [apply T_call; eapply IHt; eauto | lia].
  - eapply T_sub; [eapply IHt; eauto | lia].
Qed.

(** Substitution for index 0. *)
Corollary typing_subst1 G t v A B q c :
  has_type (A :: G) t B q -> value v -> has_type [] v A c ->
  has_type G (subst1 v t) B (q + c).
Proof.
  intros Ht Hval Hv. unfold subst1.
  replace (subst (scons v var) t) with (subst (subst_at 0 v) t)
    by (apply subst_ext, subst_at_0).
  eapply typing_subst; [exact Ht | constructor | exact Hval | exact Hv].
Qed.

End Substitution.
