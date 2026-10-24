(** The laws of C3's relation [cs1] at the circle (NbePerS1.v): a
    computation reads at most one normal form from some fuel on, at
    most one stuck composition's dimensions and cofibration, and not
    both; so [cs1] is symmetric and transitive, by induction on it.

    Source: Written here, for C3; the cases of [cs1] follow the
    computability at the circle of Sterling and Angiuli (arXiv
    2101.11479v2, Fig. 10, p. 21), as NbePerS1.v's header says, and the
    laws are those that C2's NbePerLaws.v proves at [bool] from
    [cnf_unique].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbePer, CartesianInterval.Semantics,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianCircle Require Export NbePer.

(** * What a computation reads from some fuel on *)

Lemma crnf_unique c t t' : crnf c t -> crnf c t' -> t = t'.
Proof.
  intros (m & H) (m' & H').
  pose proof (H _ (Nat.le_max_l m m')) as E; rewrite (H' _ (Nat.le_max_r m m')) in E.
  congruence.
Qed.

Lemma crnf_chcom c t r r' a : crnf c t -> chcom c r r' a -> False.
Proof.
  intros (m & H) (m' & H').
  destruct (H' _ (Nat.le_max_r m m')) as (u & v & E).
  rewrite (H _ (Nat.le_max_l m m')) in E; discriminate.
Qed.

Lemma chcom_unique c r1 r1' a1 r2 r2' a2 :
  chcom c r1 r1' a1 -> chcom c r2 r2' a2 -> r1 = r2 /\ r1' = r2' /\ a1 = a2.
Proof.
  intros (m & H) (m' & H').
  destruct (H _ (Nat.le_max_l m m')) as (t1 & u1 & E1).
  destruct (H' _ (Nat.le_max_r m m')) as (t2 & u2 & E2).
  rewrite E1 in E2; injection E2 as -> -> -> _ _; auto.
Qed.

(** * Symmetry and transitivity *)

Lemma cs1_sym c c' : cs1 c c' -> cs1 c' c.
Proof.
  induction 1 as [c c' t H H' S S' | c c' r r' a a' H H' Ha _ IHt _ IHu Hc _ Hc' _ Kc _ Uc Kc' _ Uc'].
  - exact (cs1_nf _ _ t H' H S' S).
  - apply (cs1_hcom c' c r r' a' a H' H); [| | exact IHu | exact Hc' | exact Hc | exact Kc' | exact Uc'
      | exact Kc | exact Uc].
    + intros sigma; symmetry; apply Ha.
    + intros sigma x Hs; apply IHt, Ha, Hs.
Qed.

Lemma cs1_trans c c' c'' : cs1 c c' -> cs1 c' c'' -> cs1 c c''.
Proof.
  intros H; revert c''.
  induction H as [c c' t H H' S S' | c c' r r' a a' H H' Ha _ IHt _ IHu Hc _ Hc' _ Kc _ Uc Kc' _ Uc'];
    intros c'' H2;
    inversion H2 as [d d' t2 G G' T T' | d d' r2 r2' a2 a2' G G' Ga Gt Gu Gd Gd' Ld Vd Ld' Vd'];
    subst.
  - rewrite (crnf_unique _ _ _ H' G) in H, S; exact (cs1_nf _ _ t2 H G' S T').
  - destruct (crnf_chcom _ _ _ _ _ H' G).
  - destruct (crnf_chcom _ _ _ _ _ G H').
  - destruct (chcom_unique _ _ _ _ _ _ _ H' G) as (<- & <- & <-).
    apply (cs1_hcom c c'' r r' a a2' H G'); [| | | exact Hc | exact Gd' | exact Kc | exact Uc
      | exact Ld' | exact Vd'].
    + intros sigma; rewrite (Ha sigma); apply Ga.
    + intros sigma x Hs; apply IHt; [exact Hs | apply Gt, Ha, Hs].
    + intros sigma; apply IHu, Gu.
Qed.

(** * Examples *)

(** [cs1] relates [base] to itself, and so, by symmetry and
    transitivity, any computation it relates to [base]. *)
Example cs1_base_refl c : cs1 c (fun _ => vbase) -> cs1 c c.
Proof. intros H; exact (cs1_trans _ _ _ H (cs1_sym _ _ H)). Qed.
