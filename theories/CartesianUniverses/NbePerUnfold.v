(** Unfolding in C4's equality of type closures (NbePer.v): a derivation
    whose left closure is a Glue type on its cofibration, or the
    decoding of a code, comes from the unfolded closure; and a
    derivation's right closure may be folded back into a Glue type on
    its cofibration, or into the decoding of a code, whatever the left
    closure, not only at its head as [teq_glue_r] and [teq_el_r] ask.
    Symmetry (part (n3d4c) of C4's Norm, docs/plans/c4-norm.md) swaps a
    derivation that unfolds its left closure into one that unfolds its
    right. Part (n3d4b) of C4's Norm.

    Source: Written here. C3's [cteq] (NbePer.v, CartesianCircle) reads
    the right closure at its head ([ty_head]) whatever the left, so it
    needs none of these.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerIrrel, CartesianInterval.Decision,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbePerIrrel.
Import ListNotations.

Section Unfold.

Variables (l : nat) (U : nat -> crel).

(** * Inversion at an unfolded left closure *)

Lemma teq_glue_l_inv a T f B rho delta Y rho' delta' R :
  decide [] (csubst delta a) = true -> teq_ l U (TGlue a T f B) rho delta Y rho' delta' R ->
  teq_ l U T rho delta Y rho' delta' R.
Proof.
  intros Ha H; inversion H; subst; try (unfold lhead in *; congruence); assumption.
Qed.

Lemma teq_el_l_inv t rho delta A1 delta1 Y rho' delta' R :
  cenv_mono rho -> ccode (ceval t rho delta) dvar A1 delta1 ->
  teq_ l U (TEl t) rho delta Y rho' delta' R ->
  teq_ l U A1 (ccode_env (ceval t rho delta) dvar) delta1 Y rho' delta' R.
Proof.
  intros Hr Hc H; inversion H; subst.
  all: try (match goal with Hl : lhead (TEl _) _ _ |- _ => destruct (Hl _ _ Hc) end).
  - auto.
  - destruct H1 as (e & ? & He & _). destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr) He Hc).
Qed.

(** * Folding a right closure *)

(** A right closure that is the unfolding of a Glue type on its
    cofibration may be folded back. *)
Lemma teq_glue_r_any A rho delta T' rho' delta' R :
  teq_ l U A rho delta T' rho' delta' R -> cenv_mono rho ->
  forall a' f' B', decide [] (csubst delta' a') = true ->
  teq_ l U A rho delta (TGlue a' T' f' B') rho' delta' R.
Proof.
  intros H; pose proof H as H'; revert H'; induction H; intros H' Hr a2 f2 B2 Ha2.
  all: try solve [apply teq_glue_r; [exact I | exact Ha2 | exact H'] |
                  apply teq_glue_r; [assumption | exact Ha2 | exact H']].
  - apply teq_glue_l; [exact H | exact (IHteq_ H0 Hr _ _ _ Ha2)].
  - apply (teq_el_l _ _ _ _ _ _ _ _ Rn); [exact H | | exact H2 | exact H4 | exact H6]. intros A1 d1 Hc.
    apply H1; [exact Hc | exact (H0 _ _ Hc) | apply cenv_mono_code, cmono_eval, Hr | exact Ha2].
  - destruct H as (e & ? & He & _).
    apply teq_glue_r; [exact (lhead_ne _ _ _ e Hr He) | exact Ha2 | exact H'].
Qed.

(** A left closure related to every decoding of the codes that [t']
    reads at the identity stage is related to [TEl t'], when [t']
    reads at every stage a code equal to the shift of those, or a
    neutral code, where [TEl t'] is related to their shifts. The first hypothesis gives the induction its shape; any
    derivation from the left closure does. *)
Lemma teq_el_r_any A rho delta Y rho1 delta1 R1 :
  teq_ l U A rho delta Y rho1 delta1 R1 -> cenv_mono rho ->
  forall t' rho' delta' Rn R,
  ccodes (ceval t' rho' delta') ->
  (forall A1 delta1, ccode (ceval t' rho' delta') dvar A1 delta1 ->
     teq_ l U A rho delta A1 (ccode_env (ceval t' rho' delta') dvar) delta1 R) ->
  (forall sigma A1 delta1 A2 delta2, ccode (ceval t' rho' delta') dvar A1 delta1 ->
     ccode (ceval t' rho' delta') sigma A2 delta2 ->
     teq_ l U A2 (ccode_env (ceval t' rho' delta') sigma) delta2
       A1 (cenv_shift sigma (ccode_env (ceval t' rho' delta') dvar)) (dcomp sigma delta1) (Rn sigma)) ->
  (forall sigma A1 delta1 e, ccode (ceval t' rho' delta') dvar A1 delta1 -> ccne (ceval t' rho' delta') sigma e ->
     teq_ l U (TEl t') (cenv_shift sigma rho') (dcomp sigma delta')
       A1 (cenv_shift sigma (ccode_env (ceval t' rho' delta') dvar)) (dcomp sigma delta1) (Rn sigma)) ->
  cheads (ceval t' rho' delta') ->
  teq_ l U A rho delta (TEl t') rho' delta' R.
Proof.
  induction 1; intros Hr t2 r2 d2 Rn2 R2 Hex Hall Hnat Hne Hhd.
  all: try solve [apply (teq_el_r _ _ _ _ _ _ _ _ Rn2); [exact I | exact Hex | exact Hall | exact Hnat | exact Hne | exact Hhd] |
                  apply (teq_el_r _ _ _ _ _ _ _ _ Rn2); [assumption | exact Hex | exact Hall | exact Hnat | exact Hne | exact Hhd]].
  - apply teq_glue_l; [exact H |].
    apply (IHteq_ Hr _ _ _ Rn2); [exact Hex | | exact Hnat | exact Hne | exact Hhd].
    intros A1 d1 Hc; exact (teq_glue_l_inv _ _ _ _ _ _ _ _ _ _ H (Hall _ _ Hc)).
  - apply (teq_el_l _ _ _ _ _ _ _ _ Rn); [exact H | | exact H2 | exact H4 | exact H6]. intros B1 e1 Hc.
    apply (H1 _ _ Hc (cenv_mono_code _ _ (cmono_eval _ _ _ Hr)) _ _ _ Rn2); [exact Hex | | exact Hnat | exact Hne | exact Hhd].
    intros A1 d1 Hc'; exact (teq_el_l_inv _ _ _ _ _ _ _ _ _ Hr Hc (Hall _ _ Hc')).
  - destruct H as (e & ? & He & _).
    apply (teq_el_r _ _ _ _ _ _ _ _ Rn2); [exact (lhead_ne _ _ _ e Hr He) | exact Hex | exact Hall | exact Hnat | exact Hne | exact Hhd].
Qed.

End Unfold.

(** * Examples *)

(** [bool] is equal to a Glue type over [bool] on the true
    cofibration, which unfolds to its part. *)
Example teq_bool_glue_top l rho delta rho' delta' f B :
  cenv_mono rho -> teq l TBool rho delta (TGlue ctop TBool f B) rho' delta' bool_rel.
Proof. intros Hr; apply teq_glue_r_any; [apply teq_bool_any | exact Hr | reflexivity]. Qed.
