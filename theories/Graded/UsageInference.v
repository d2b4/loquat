(** Usage inference for the graded λ-calculus: the grade vector a term
    uses, with a side condition at each binder. A term is well-used at
    a vector exactly when its side conditions hold and the vector is
    below the inferred one, so usage is decided by comparing grades.

    Source: Written here, following the usage inference function [|t|]
    of `graded-type-theory` (Abel, Danielsson and Eriksson, A Graded
    Modal Dependent Type Theory with a Universe and Erasure, Formalized,
    PACMPL 7 (ICFP), 2023, article 220: Definition B.1 and Theorem B.2,
    p. 220:33), where [γ ▸ t] for some [γ] gives [|t| ▸ t] and [γ] below
    [|t|]. The paper's function checks no annotations, so its
    Theorem B.2 assumes the term well-resourced at some vector; here
    [uok] checks at each binder that its grade is below the body's use
    of the bound variable, so that [usage_inference] holds of every
    term, its converse being the subsumption rule.

    System: Graded. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool Arith Lia.
From Loquat.Graded Require Import Semiring Syntax Typing Usage.

Section UsageInference.
Context {R : semiring}.
Variable gle_dec : forall a b : R, {gle a b} + {~ gle a b}.
Implicit Types (G : @ctx R) (t u : @tm R) (g d : @vec R) (A : @ty R).

(** * Usage inference *)

(** [uvec t] is the grade vector [t] uses: a variable is used once, and
    the other rules add and scale as the usage rules do. A binder drops
    its variable from the vector. *)
Fixpoint uvec t : vec :=
  match t with
  | var x => vunit x
  | lam _ _ t => vtail (uvec t)
  | app t r u => vadd (uvec t) (vscale r (uvec u))
  | unit => vzero
  | box r t => vscale r (uvec t)
  | letbox _ t u => vadd (uvec t) (vtail (uvec u))
  end.

(** [uok t]: at each binder, the declared grade is below the grade at
    which the body uses the bound variable. *)
Fixpoint uok t : bool :=
  match t with
  | var _ | unit => true
  | lam r _ t => (if gle_dec r (uvec t 0) then true else false) && uok t
  | app t _ u => uok t && uok u
  | box _ t => uok t
  | letbox r t u =>
      uok t && (if gle_dec r (uvec u 0) then true else false) && uok u
  end.

Lemma vcons_tail_le r g : gle r (g 0) -> vle (vcons r (vtail g)) g.
Proof. intros H [|y]; [exact H | apply le_refl]. Qed.

Lemma uok_usage t : uok t = true -> usage (uvec t) t.
Proof.
  induction t as [x | r A t IH | t IHt r u IHu | | r t IH | r t IHt u IHu];
    simpl; intros H.
  - constructor.
  - destruct (gle_dec r (uvec t 0)) as [Hr|]; [|discriminate].
    constructor. eapply U_sub; [apply IH, H | now apply vcons_tail_le].
  - apply andb_true_iff in H as [H1 H2]. constructor; auto.
  - constructor.
  - constructor; auto.
  - apply andb_true_iff in H as [H H2]. apply andb_true_iff in H as [H1 H].
    destruct (gle_dec r (uvec u 0)) as [Hr|]; [|discriminate].
    constructor; [now apply IHt |].
    eapply U_sub; [apply IHu, H2 | now apply vcons_tail_le].
Qed.

Lemma usage_uok g t : usage g t -> uok t = true /\ vle g (uvec t).
Proof.
  induction 1 as [x | r A t g Ht [Ho Hle]
                 | r t u g d Ht [Ho1 Hle1] Hu [Ho2 Hle2]
                 | | r t g Ht [Ho Hle]
                 | r t u g d Ht [Ho1 Hle1] Hu [Ho2 Hle2]
                 | g d t Ht [Ho Hle] Hgd]; simpl.
  - split; [reflexivity | apply vle_refl].
  - destruct (gle_dec r (uvec t 0)) as [|Hr]; [| exfalso; apply Hr, (Hle 0)].
    split; [exact Ho |]. intros y. apply (Hle (S y)).
  - rewrite Ho1, Ho2. split; [reflexivity |]. intros y. unfold vadd, vscale.
    apply add_mono; [apply Hle1 |].
    apply mul_mono; [apply le_refl | apply Hle2].
  - split; [reflexivity | apply vle_refl].
  - split; [exact Ho |]. intros y. unfold vscale.
    apply mul_mono; [apply le_refl | apply Hle].
  - destruct (gle_dec r (uvec u 0)) as [|Hr]; [| exfalso; apply Hr, (Hle2 0)].
    rewrite Ho1, Ho2. split; [reflexivity |]. intros y. unfold vadd, vtail.
    apply add_mono; [apply Hle1 | apply (Hle2 (S y))].
  - split; [exact Ho | eapply vle_trans; eauto].
Qed.

(** A term is well-used at [g] exactly when its side conditions hold
    and [g] is below its inferred vector. *)
Theorem usage_inference g t : usage g t <-> uok t = true /\ vle g (uvec t).
Proof.
  split; [apply usage_uok |]. intros [Ho Hle].
  eapply U_sub; [apply uok_usage, Ho | exact Hle].
Qed.

(** A term typed in [G] uses no variable outside [G]. *)
Lemma uvec_scoped G t A :
  has_type G t A -> forall y, length G <= y -> uvec t y = gzero.
Proof.
  induction 1 as [G x A Hx | G r A B t Ht IH | G r A B t u Ht IHt Hu IHu
                 | G | G r A t Ht IH | G r A C t u Ht IHt Hu IHu];
    intros y Hy; simpl.
  - unfold vunit. destruct (Nat.eqb_spec y x); [| reflexivity].
    subst. assert (Hx' : nth_error G x <> None) by congruence.
    apply nth_error_Some in Hx'. lia.
  - apply IH. simpl. lia.
  - unfold vadd, vscale. rewrite IHt, IHu by exact Hy.
    now rewrite mul_zero_r, add_zero_l.
  - reflexivity.
  - unfold vscale. rewrite IH by exact Hy. apply mul_zero_r.
  - unfold vadd, vtail. rewrite IHt, IHu by (simpl; lia).
    apply add_zero_l.
Qed.

End UsageInference.
