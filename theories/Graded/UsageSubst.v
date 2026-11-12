(** Usage is stable under weakening by an unused variable and under
    substituting a term for a variable: the substituted term's usage is
    scaled by the grade of the variable it replaces.

    Source: Written here, following the weakening and substitution
    lemmas for usage of Atkey (Syntax and Semantics of Quantitative Type
    Theory, LICS 2018, the author's copy: Lemmas 2.4 and 2.5, p. 5),
    where substituting for a variable of grade ρ adds ρ times the
    resources of the substituted term, and Theorem 5.3 of
    `graded-type-theory` (Abel, Danielsson and Eriksson, PACMPL 7
    (ICFP), 2023, article 220, p. 220:16), its form for a whole
    substitution given as a matrix. Usage is apart from typing here, so
    Atkey's side condition relating the grades of the two terms'
    judgements to ρ has no counterpart; one variable at a de Bruijn
    index is substituted, as in `Linear/Substitution.v`. The vectors at
    an index, and the identities that rearrange them, are in
    `LibGrades/VectorsAt.v`.

    System: Graded. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.LibGrades Require Import VectorsAt.
From Loquat.Graded Require Import Semiring Syntax Usage.

Section UsageSubst.
Context {R : semiring}.
Implicit Types (r a b c e x : R) (t u v : @tm R) (g d : @vec R).

(** * Operations at an index *)

Definition subst_at (k : nat) v (y : nat) : tm :=
  match Nat.compare y k with
  | Lt => var y
  | Eq => v
  | Gt => var (pred y)
  end.

Lemma up_subst_at k v y : up (subst_at k v) y = subst_at (S k) (ren S v) y.
Proof.
  destruct y as [|y]; [reflexivity |]. unfold up, subst_at; simpl.
  destruct (Nat.compare y k) eqn:E; [reflexivity | reflexivity |].
  apply Nat.compare_gt_iff in E. destruct y; [inversion E | reflexivity].
Qed.

(** * Usage at equal vectors *)

Lemma usage_eq g d t : usage d t -> (forall y, g y = d y) -> usage g t.
Proof. intros H He. eapply U_sub; [exact H | now apply vle_eq]. Qed.

(** * Weakening *)

Lemma usage_weaken_at g t : usage g t ->
  forall k, usage (ins_at k gzero g) (ren (shift_at k) t).
Proof.
  induction 1 as [y | r A t g Ht IH | r t u g d Ht IHt Hu IHu |
                 | r t g Ht IH | r t u g d Ht IHt Hu IHu
                 | g d t Ht IH Hle]; intros k; simpl.
  - eapply usage_eq; [apply U_var |]. intros z. unfold ins_at, vunit, shift_at.
    destruct (Nat.compare_spec z k), (Nat.ltb_spec y k);
      repeat match goal with |- context [?a =? ?b] =>
        destruct (Nat.eqb_spec a b) end; subst; try lia; reflexivity.
  - constructor. rewrite (ren_ext _ _ _ (up_ren_shift_at k)).
    eapply usage_eq; [apply (IH (S k)) | apply ins_at_cons].
  - eapply usage_eq; [apply U_app; [apply IHt | apply IHu] |].
    intros z. unfold ins_at, vadd, vscale.
    destruct (Nat.compare z k); [| reflexivity | reflexivity].
    now rewrite mul_zero_r, add_zero_l.
  - eapply usage_eq; [apply U_unit |]. intros z. unfold ins_at, vzero.
    now destruct (Nat.compare z k).
  - eapply usage_eq; [apply U_box, IH |]. intros z. unfold ins_at, vscale.
    destruct (Nat.compare z k); [| reflexivity | reflexivity].
    now rewrite mul_zero_r.
  - eapply usage_eq; [apply U_letbox; [apply IHt |] |].
    + rewrite (ren_ext _ _ _ (up_ren_shift_at k)).
      eapply usage_eq; [apply (IHu (S k)) | apply ins_at_cons].
    + intros z. unfold ins_at, vadd.
      destruct (Nat.compare z k); [| reflexivity | reflexivity].
      now rewrite add_zero_l.
  - eapply U_sub; [apply IH |]. intros z. unfold ins_at.
    destruct (Nat.compare z k); [apply le_refl | apply Hle | apply Hle].
Qed.

Corollary usage_weaken g t : usage g t -> usage (vcons gzero g) (ren S t).
Proof.
  intros H. replace (ren S t) with (ren (shift_at 0) t)
    by (apply ren_ext; reflexivity).
  eapply usage_eq; [apply usage_weaken_at, H |].
  intros [|y]; reflexivity.
Qed.

(** * Substitution *)

(** Substituting [v] for [k]: the variables of [t] keep their grades,
    less [k], and the variables of [v] are used [g k] times. *)
Lemma usage_subst_at g t : usage g t -> forall k v d, usage d v ->
  usage (vadd (del_at k g) (vscale (g k) d)) (subst (subst_at k v) t).
Proof.
  induction 1 as [y | r A t g Ht IH | r t u g e Ht IHt Hu IHu |
                 | r t g Ht IH | r t u g e Ht IHt Hu IHu
                 | g e t Ht IH Hle]; intros k v d Hv; simpl.
  - unfold subst_at. destruct (Nat.compare_spec y k) as [-> | Hy | Hy].
    + eapply usage_eq; [exact Hv |]. intros z.
      unfold vadd, vscale, del_at, vunit. rewrite Nat.eqb_refl.
      destruct (Nat.ltb_spec z k); destruct (Nat.eqb_spec z k);
        try destruct (Nat.eqb_spec (S z) k); try lia;
        now rewrite mul_one_l, add_zero_l.
    + eapply usage_eq; [apply U_var |]. intros z.
      unfold vadd, vscale, del_at, vunit.
      replace (k =? y) with false by (symmetry; apply Nat.eqb_neq; lia).
      rewrite mul_zero_l, add_zero_r.
      destruct (Nat.ltb_spec z k); [reflexivity |].
      destruct (Nat.eqb_spec (S z) y), (Nat.eqb_spec z y); try lia;
        reflexivity.
    + eapply usage_eq; [apply U_var |]. intros z.
      unfold vadd, vscale, del_at, vunit.
      replace (k =? y) with false by (symmetry; apply Nat.eqb_neq; lia).
      rewrite mul_zero_l, add_zero_r.
      destruct (Nat.ltb_spec z k).
      * destruct (Nat.eqb_spec z y), (Nat.eqb_spec z (pred y)); try lia;
          reflexivity.
      * destruct (Nat.eqb_spec (S z) y), (Nat.eqb_spec z (pred y)); try lia;
          reflexivity.
  - constructor. rewrite (subst_ext _ _ _ (up_subst_at k v)).
    eapply usage_eq;
      [apply (IH (S k) (ren S v) (vcons gzero d)), usage_weaken, Hv |].
    intros y. symmetry. apply del_at_cons.
  - eapply usage_eq; [apply U_app; [apply IHt, Hv | apply IHu, Hv] |].
    intros z. unfold vadd, vscale, del_at.
    destruct (z <? k); symmetry; apply alg_app.
  - eapply usage_eq; [apply U_unit |]. intros z.
    unfold vadd, vscale, del_at, vzero.
    destruct (z <? k); now rewrite mul_zero_l, add_zero_l.
  - eapply usage_eq; [apply U_box, IH, Hv |].
    intros z. unfold vadd, vscale, del_at.
    destruct (z <? k); symmetry; apply alg_box.
  - eapply usage_eq; [apply U_letbox; [apply IHt, Hv |] |].
    + rewrite (subst_ext _ _ _ (up_subst_at k v)).
      eapply usage_eq;
        [apply (IHu (S k) (ren S v) (vcons gzero d)), usage_weaken, Hv |].
      intros y. symmetry. apply del_at_cons.
    + intros z. unfold vadd, vscale, del_at.
      destruct (z <? k); symmetry; apply alg_letbox.
  - eapply U_sub; [apply IH, Hv |]. intros z. unfold vadd, vscale, del_at.
    apply add_mono; [destruct (z <? k); apply Hle |].
    apply mul_mono; [apply Hle | apply le_refl].
Qed.

(** Substitution for index 0. *)
Corollary usage_subst1 r g d t v :
  usage (vcons r g) t -> usage d v -> usage (vadd g (vscale r d)) (subst1 v t).
Proof.
  intros Ht Hv. unfold subst1.
  replace (subst (scons v var) t) with (subst (subst_at 0 v) t)
    by (apply subst_ext; intros [|y]; reflexivity).
  eapply usage_eq; [apply (usage_subst_at _ _ Ht 0 v d Hv) |].
  intros y. reflexivity.
Qed.

End UsageSubst.
