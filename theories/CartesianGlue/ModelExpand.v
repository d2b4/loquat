(** Closure of the relations of C2's model (Model.v) under reduction:
    two terms are equal at a type exactly when their reducts are.

    Source: Written here, following C1c's ModelPer.v (CartesianPiSigma),
    whose closure under reduction this file extends with Glue types,
    and through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, §3: the Expansion Lemma (Lemma 3.11, p. 13), here for
    the untyped reduction of [ModelReduction.v]. At a Glue type off its
    cofibration, a step keeps a term reducing to the same [glue], which
    takes no step ([whnf_glue]).

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.ModelUnfold, CartesianGlue.NormalForms,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianGlue Require Export ModelUnfold.
From Loquat.CartesianGlue Require NormalForms.
Import ListNotations.

(** * Reduction to a [glue] *)

Lemma glue_red_step t t1 u : whstep t t1 -> glue_red t u <-> glue_red t1 u.
Proof.
  intros H; split; intros (a & t0 & Ha & H'); exists a, t0; split; [exact Ha | | exact Ha |].
  - exact (whsteps_step_inv _ _ _ H H' (whnf_glue _ _ _ Ha)).
  - exact (whs_step _ _ _ H H').
Qed.

Lemma glue_red_unique t u u' : glue_red t u -> glue_red t u' -> u = u'.
Proof.
  intros (a & t0 & Ha & H) (a' & t0' & Ha' & H').
  assert (E := whsteps_nf_unique _ _ _ H H' (whnf_glue _ _ _ Ha) (whnf_glue _ _ _ Ha')).
  now injection E.
Qed.

(** * Closure under reduction *)

Lemma whsteps_bool_step t t1 c :
  whstep t t1 -> ConstSystems.is_bool c -> whsteps t c <-> whsteps t1 c.
Proof.
  intros H Hc; split; [| eauto using whsteps].
  intros H'; apply (whsteps_step_inv _ _ _ H H').
  destruct Hc as [-> | ->]; auto using whnf_true, whnf_false.
Qed.

Theorem sty_whstep A : forall t t1 t', whstep t t1 ->
  (sty A t t' <-> sty A t1 t') /\ (sty A t' t <-> sty A t' t1).
Proof.
  induction A as [A IH] using ty_msize_ind; intros t t1 t' Hs.
  destruct A as [| A B | A B | A a0 a1 | a T f B].
  - assert (E := fun c Hc => whsteps_bool_step _ _ c Hs Hc).
    rewrite !sty_bool; split; split; intros (c & Hc & H1 & H2); exists c;
      rewrite (E c Hc) in *; auto.
  - rewrite !sty_pi.
    assert (EB := fun u w x =>
      IH (ty_subst1 u B) ltac:(size_le) _ _ x (WH_app _ _ w Hs)).
    split; split; intros H u u' Hu; specialize (H u u' Hu);
      destruct (EB u u (app t' u')) as [E1 _];
      destruct (EB u u' (app t' u)) as [_ E2]; tauto.
  - rewrite !sty_sigma.
    pose proof (fun x => IH A ltac:(size_le) _ _ x (WH_fst _ _ Hs)) as EA.
    pose proof (fun u x => IH (ty_subst1 u B) ltac:(size_le) _ _ x (WH_snd _ _ Hs)) as EB.
    assert (EAl := fun x => proj1 (EA x)); assert (EAr := fun x => proj2 (EA x)).
    assert (EBl := fun u x => proj1 (EB u x)); assert (EBr := fun u x => proj2 (EB u x)).
    split; split; intros [H1 H2]; split;
      first [ apply EAl; exact H1 | apply EAr; exact H1
            | intros u Hu; apply EBl, H2, EAr, Hu | intros u Hu; apply EBr, H2, Hu ].
  - rewrite !sty_path.
    destruct (IH (ty_dsubst1 d0 A) ltac:(size_le) _ _ a0 (WH_papp _ _ d0 Hs)) as [E0 _].
    destruct (IH (ty_dsubst1 d1 A) ltac:(size_le) _ _ a1 (WH_papp _ _ d1 Hs)) as [E1 _].
    assert (ER := fun r x => IH (ty_dsubst1 r A) ltac:(size_le) _ _ x (WH_papp _ _ r Hs)).
    split; split; intros (H0 & H1 & H2 & H3 & H4);
      (split; [intros r; specialize (H0 r); destruct (ER r (papp t' r)); tauto |]);
      repeat split; first [assumption | apply E0; assumption | apply E1; assumption].
  - destruct (sat_dec dvar a) as [Ha | Ha].
    + rewrite !(sty_glue_face a T f B _ _ Ha); apply IH; [size_le | exact Hs].
    + rewrite !(sty_glue a T f B _ _ Ha).
      assert (E := fun u => glue_red_step _ _ u Hs).
      split; split; intros (u & u' & H1 & H2 & H3); exists u, u';
        rewrite ?E in *; auto.
Qed.

Corollary sty_whsteps A t t1 t' :
  whsteps t t1 -> (sty A t t' <-> sty A t1 t') /\ (sty A t' t <-> sty A t' t1).
Proof.
  intros H; induction H as [| t u v Hu _ [IH1 IH2]]; [tauto |].
  destruct (sty_whstep A _ _ t' Hu) as [E1 _].
  destruct (sty_whstep A _ _ t' Hu) as [_ E2]; rewrite E1, E2; tauto.
Qed.

(** Expansion on the left and on the right. *)
Corollary sty_expand_l A t t1 t' : whsteps t t1 -> sty A t1 t' -> sty A t t'.
Proof. intros H; apply (sty_whsteps A _ _ t' H). Qed.

Corollary sty_expand_r A t t' t1 : whsteps t' t1 -> sty A t t1 -> sty A t t'.
Proof. intros H; apply (sty_whsteps A _ _ t H). Qed.

Corollary sty_reduce_r A t t' t1 : whsteps t' t1 -> sty A t t' -> sty A t t1.
Proof. intros H; apply (sty_whsteps A _ _ t H). Qed.

(** * Examples *)

(** The identity applied to [glue_true] is equal to it at
    [glue_bot]. *)
Example sty_glue_true_beta : sty glue_bot (app (lam (var 0)) glue_true) glue_true.
Proof.
  apply (sty_expand_l _ _ _ _ (whs_step _ _ _ (WH_app_beta _ _) (whs_refl _))).
  exact sty_glue_true.
Qed.
