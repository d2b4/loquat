(** Closure of C2-Plain's gluing relation (Gluing.v) under judgmental
    equality: a term glued at a type is glued at every type equal to
    it, and a typed term judgmentally equal to a glued one is glued to
    the same reading. A Glue type whose cofibration holds equals its
    [T], so the two closures are proved together, by induction on the
    sizes of the two types; off their cofibrations two equal Glue types
    have equal bases and equal open terms (Injectivity.v), so their
    [unglue]s are equal. Part (q4) of the experiment "Soundness of (a′)
    on C2-Plain" (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's GluingConv.v (CartesianGlue)
    for the fragment, after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §7.2.
    Departure: the induction is on the sizes of the types, not of
    shapes, as the relation is defined by recursion on the type.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.Gluing,
    CartesianGlue_Plain.Stability, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianGlue_Plain Require Export Gluing.
From Loquat.CartesianGlue_Plain Require Import Stability.
Import ListNotations.

(** * Sizes of types *)

Fixpoint ty_size (A : ty) : nat :=
  match A with
  | TGlue _ T _ B => S (ty_size T + ty_size B)
  | _ => 1
  end.

Lemma decide_false_not phi a : decide phi a = false -> ~ entails phi a.
Proof. intros H He; rewrite (decide_complete _ _ He) in H; discriminate. Qed.

(** * The two closures together *)

Theorem rglued_conv_tm_eq n : forall Delta T T' u u' a, ty_size T + ty_size T' <= n ->
  ty_eq [] Delta T T' -> tm_eq [] Delta u u' T -> rglued Delta T u a -> rglued Delta T' u' a.
Proof.
  induction n as [| n IH]; intros Delta T T' u u' a Hn E Eu G.
  { destruct T; cbn in Hn; lia. }
  pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ (E_conv _ _ _ _ _ _ Eu E))) as Hu'.
  destruct (ty_eq_wf_ty _ _ _ _ E) as [HT HT'].
  pose proof (ty_eq_head _ _ _ E) as Hh; unfold head_eq in Hh.
  destruct T as [| | | | c T1 e B]; try solve [inversion HT];
    destruct T' as [| | | | c' T1' e' B']; try solve [inversion HT'];
    cbn [rglued] in G |- *; split; try exact Hu'.
  - destruct G as [_ [Hr Hnf]]; split; [exact Hr |].
    intros t Ht; exact (nf_conv _ _ _ _ _ _ (Hnf t Ht) Eu (TE_refl _ _ _ HT)).
  - destruct (decide [] c') eqn:Hc'.
    + apply (IH _ TBool T1' u u' a); [cbn in Hn |- *; lia | | exact Eu |].
      * exact (TE_trans _ _ _ _ _ E (TE_glue_face _ _ _ _ _ _ HT' (decide_sound _ _ Hc'))).
      * exact (conj (proj1 G) (proj2 G)).
    + exfalso; rewrite (whd_glue_out _ _ _ _ _ (decide_false_not _ _ Hc')) in Hh.
      exact Hh.
  - destruct G as [Hu G]; destruct (decide [] c) eqn:Hc.
    + pose proof (TE_glue_face _ _ _ _ _ _ HT (decide_sound _ _ Hc)) as EF.
      pose proof (IH _ T1 TBool u u' a ltac:(cbn in Hn |- *; lia)
        (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EF) E) (E_conv _ _ _ _ _ _ Eu EF) G) as H.
      exact (proj2 H).
    + exfalso; rewrite (whd_glue_out _ _ _ _ _ (decide_false_not _ _ Hc)) in Hh.
      exact Hh.
  - destruct G as [Hu G]; destruct (decide [] c) eqn:Hc.
    + pose proof (TE_glue_face _ _ _ _ _ _ HT (decide_sound _ _ Hc)) as EF.
      pose proof (IH _ T1 (TGlue c' T1' e' B') u u' a ltac:(cbn in Hn |- *; lia)
        (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EF) E) (E_conv _ _ _ _ _ _ Eu EF) G) as H.
      cbn [rglued] in H; exact (proj2 H).
    + destruct (decide [] c') eqn:Hc'.
      * pose proof (TE_glue_face _ _ _ _ _ _ HT' (decide_sound _ _ Hc')) as EF.
        pose proof (IH _ (TGlue c T1 e B) T1' u u' a ltac:(cbn in Hn |- *; lia)
          (TE_trans _ _ _ _ _ E EF) Eu) as H.
        apply H; cbn [rglued]; rewrite Hc; exact (conj Hu G).
      * destruct (glue_eq_inv _ _ _ _ _ _ _ _ _ (decide_false_not _ _ Hc)
          (decide_false_not _ _ Hc') E) as (Ha & Ha' & EB & _ & f & g & f' & g' & -> & -> & Ef & Eg).
        refine (IH _ B B' _ _ _ ltac:(cbn in Hn |- *; lia) EB _ G).
        exact (E_unglue _ _ _ _ _ _ _ _ _ _ _ _ HT Hu Ha Ha' Ef Eg Eu).
Qed.

Corollary rglued_conv Delta T T' u a :
  ty_eq [] Delta T T' -> rglued Delta T u a -> rglued Delta T' u a.
Proof.
  intros E G; apply (rglued_conv_tm_eq _ Delta T T' u u a (le_n _) E); [| exact G].
  exact (E_refl _ _ _ _ (rglued_typed _ _ _ _ G)).
Qed.

Corollary rglued_tm_eq Delta T u u' a :
  tm_eq [] Delta u u' T -> rglued Delta T u a -> rglued Delta T u' a.
Proof.
  intros Eu G; apply (rglued_conv_tm_eq _ Delta T T u u' a (le_n _)); [| exact Eu | exact G].
  exact (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ (rglued_typed _ _ _ _ G))).
Qed.

Corollary glued_conv Delta T T' u v :
  ty_eq [] Delta T T' -> glued Delta T u v -> glued Delta T' u v.
Proof.
  intros E G sigma; apply (rglued_conv _ (ty_dsubst sigma T)); [| exact (G sigma)].
  exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ E sigma).
Qed.

Corollary glued_tm_eq Delta T u u' v :
  tm_eq [] Delta u u' T -> glued Delta T u v -> glued Delta T u' v.
Proof.
  intros Eu G sigma; apply (rglued_tm_eq _ _ (tm_dsubst sigma u)); [| exact (G sigma)].
  exact (tm_eq_dsubst sigma _ _ _ _ _ Eu).
Qed.
