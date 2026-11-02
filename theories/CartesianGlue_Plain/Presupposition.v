(** Presupposition for the judgments of C2-Plain: the type of a typed
    term is well formed, both sides of an equation of types are well
    formed, and both sides of an equation of terms are typed at its
    type. Part (q2) of the experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's Presupposition.v
    (CartesianGlue) for the rules the fragment keeps, after the
    presupposition of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, whose rules for Glue types are in §2.11 (pp. 447–449). By
    one induction on derivations; the right side of [TE_glue] converts
    the binders of the equivalence's open terms and the Glue type's
    cofibration (Inversion.v), and the right sides of [E_glue] and
    [E_unglue_face] substitute into [f] (Substitution.v,
    Functionality.v). C2's clause for a path abstraction's body has no
    counterpart, as the fragment has no paths.

    System: CartesianGlue_Plain. Layer: syntactic metatheory.
    Dependencies: CartesianGlue_Plain.Inversion, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Export Inversion.
Import ListNotations.

Theorem judg_presup :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> True) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> wf_ty phi Gamma A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> wf_ty phi Gamma A /\ wf_ty phi Gamma B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A ->
     wf_ty phi Gamma A /\ has_ty phi Gamma t A /\ has_ty phi Gamma u A).
Proof.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le)))) as Lty.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le)))) as Ltm.
  pose proof (proj1 (proj2 (proj2 judg_cof_le))) as Lhas.
  pose proof (proj1 (proj2 judg_cof_le)) as Lwf.
  apply judg_mut; try (intros; exact I).
  (* Typing: the type. *)
  - (* T_var *)
    intros phi Gamma n A HG _ Hn; exact (in_ctx_wf _ _ _ _ HG Hn).
  - (* T_true *)
    intros phi Gamma HG _; now apply W_bool.
  - (* T_false *)
    intros phi Gamma HG _; now apply W_bool.
  - (* T_if *)
    intros phi Gamma C u v1 v2 HC _ Hu _ _ _ _ _.
    exact (wf_ty_subst1 _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hu) HC Hu).
  - (* T_glue *)
    intros phi Gamma a T f g B t u Hw _ _ _ _ _ _ _; exact Hw.
  - (* T_unglue *)
    intros phi Gamma a T f g B h Hw _ _ _; exact (wf_glue_inv_B _ _ _ _ _ _ Hw).
  - (* T_abort *)
    intros phi Gamma A _ HA _; exact HA.
  - (* T_split *)
    intros phi Gamma A a t b u _ HA _ _ _ _ _ _ _; exact HA.
  - (* T_conv *)
    intros phi Gamma t A B _ _ _ [_ HB]; exact HB.
  (* Equality of types: both sides. *)
  - (* TE_refl *)
    intros phi Gamma A HA _; now split.
  - (* TE_sym *)
    intros phi Gamma A B _ [HA HB]; now split.
  - (* TE_trans *)
    intros phi Gamma A B C _ [HA _] _ [_ HC]; now split.
  - (* TE_glue *)
    intros phi Gamma a a' T T' f f' g g' B B' Hw _ Ha Ha' HTT [_ HT'] _ (_ & _ & Hf')
      _ (_ & _ & Hg') HBB [_ HB'].
    split; [exact Hw |].
    destruct (wf_glue_inv _ _ _ _ _ _ _ Hw) as (HB & HT & _ & _).
    pose proof (wf_ctx_cof_weaken _ a _ (wf_ty_wf_ctx _ _ _ Hw)) as HGa.
    pose proof (Lwf _ _ _ HB _ (cof_le_tl _ a)) as HBa.
    pose proof (Lwf _ _ _ HB' _ (cof_le_tl _ a)) as HB'a.
    pose proof (Lty _ _ _ _ HBB _ (cof_le_tl _ a)) as HBBa.
    assert (Hle : cof_le (a' :: phi) (a :: phi)) by exact (cof_le_swap _ _ _ Ha').
    apply W_glue; [exact HB' | exact (Lwf _ _ _ HT' _ Hle) | |].
    + apply (fun H => Lhas _ _ _ _ H _ Hle).
      apply (has_ty_binder _ _ _ _ HGa HT' (TE_sym _ _ _ _ HTT)).
      exact (T_conv _ _ _ _ _ Hf' (ty_eq_weaken _ _ _ _ _ (C_cons _ _ _ HGa HT) HBBa)).
    + apply (fun H => Lhas _ _ _ _ H _ Hle).
      apply (has_ty_binder _ _ _ _ HGa HB'a (TE_sym _ _ _ _ HBBa)).
      exact (T_conv _ _ _ _ _ Hg' (ty_eq_weaken _ _ _ _ _ (C_cons _ _ _ HGa HBa) HTT)).
  - (* TE_glue_face *)
    intros phi Gamma a T e B Hw _ Ha; split; [exact Hw |].
    exact (Lwf _ _ _ (wf_glue_inv_T _ _ _ _ _ _ Hw) _ (cof_le_cons_r _ _ _ (cof_le_refl _) Ha)).
  - (* TE_absurd *)
    intros phi Gamma A B _ HA _ HB _; now split.
  - (* TE_split *)
    intros phi Gamma A B a b _ HA _ HB _ _ _ _ _; now split.
  (* Equality of terms: the type and both sides. *)
  - (* E_refl *)
    intros phi Gamma t A Ht HA; now repeat split.
  - (* E_sym *)
    intros phi Gamma t u A _ (HA & Ht & Hu); now repeat split.
  - (* E_trans *)
    intros phi Gamma t u v A _ (HA & Ht & _) _ (_ & _ & Hv); now repeat split.
  - (* E_conv *)
    intros phi Gamma t u A B _ (_ & Ht & Hu) HAB [_ HB].
    repeat split; [exact HB | apply T_conv with A; assumption | apply T_conv with A; assumption].
  - (* E_if *)
    intros phi Gamma C C' u u' v1 v1' v2 v2' HCC' [HC HC'] Hu (_ & Hu1 & Hu2)
      _ (_ & Hv11 & Hv12) _ (_ & Hv21 & Hv22).
    pose proof (has_ty_wf_ctx _ _ _ _ Hu1) as HG.
    repeat split; [exact (wf_ty_subst1 _ _ _ _ _ HG HC Hu1) | now apply T_if |].
    apply T_conv with (ty_subst1 u' C').
    + apply T_if; [exact HC' | exact Hu2 | |].
      * apply T_conv with (ty_subst1 ttrue C); [exact Hv12 |].
        exact (ty_eq_subst1 _ _ _ _ _ _ HG HCC' (T_true _ _ HG)).
      * apply T_conv with (ty_subst1 tfalse C); [exact Hv22 |].
        exact (ty_eq_subst1 _ _ _ _ _ _ HG HCC' (T_false _ _ HG)).
    + apply TE_trans with (ty_subst1 u C').
      * exact (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HG HC' Hu1 Hu)).
      * exact (TE_sym _ _ _ _ (ty_eq_subst1 _ _ _ _ _ _ HG HCC' Hu1)).
  - (* E_split *)
    intros phi Gamma A a a' t t' b b' u u' Hs HA Haa' Ha'a Hbb' Hb'b Ht (_ & _ & Ht2)
      Hu (_ & _ & Hu2).
    destruct (split_inv _ _ _ _ _ _ _ Hs) as (Hab & _ & _ & Htu).
    repeat split; [exact HA | exact Hs |].
    assert (Hle : cof_le (b' :: a' :: phi) (b :: a :: phi)).
    { intros c [<- | [<- | Hc]].
      - apply (entails_weaken _ _ Hb'b); intros x [<- | Hx]; [now left | now right; right].
      - apply (entails_weaken _ _ Ha'a); intros x [<- | Hx]; [now right; left | now right; right].
      - now apply Entailment.E_hyp; right; right. }
    apply T_split.
    + apply (Entailment.E_or_elim _ a b); [| | exact Hab].
      * apply Entailment.E_or_l, Haa'.
      * apply Entailment.E_or_r, Hbb'.
    + exact HA.
    + exact (Lhas _ _ _ _ Ht2 _ (cof_le_swap _ _ _ Ha'a)).
    + exact (Lhas _ _ _ _ Hu2 _ (cof_le_swap _ _ _ Hb'b)).
    + apply E_trans with t; [apply E_sym |].
      { apply (Ltm _ _ _ _ _ Ht); intros c [<- | Hc]; [| now apply Entailment.E_hyp; right; right].
        apply (entails_weaken _ _ Ha'a); intros x [<- | Hx]; [now right; left | now right; right]. }
      apply E_trans with u; [exact (Ltm _ _ _ _ _ Htu _ Hle) |].
      apply (Ltm _ _ _ _ _ Hu); intros c [<- | Hc]; [| now apply Entailment.E_hyp; right; right].
      apply (entails_weaken _ _ Hb'b); intros x [<- | Hx]; [now left | now right; right].
  - (* E_glue *)
    intros phi Gamma a a' T f g B t t' u u' Hw _ Ha Ha' Htt (_ & Ht1 & Ht2) Huu (_ & Hu1 & Hu2)
      Htu _.
    destruct (wf_glue_inv _ _ _ _ _ _ _ Hw) as (_ & _ & Hf & _).
    destruct (glue_cof_conv _ _ _ _ _ _ _ _ Hw Ha Ha') as [Hw' HE].
    pose proof (wf_ctx_cof_weaken _ a _ (wf_ty_wf_ctx _ _ _ Hw)) as HGa.
    assert (Hle : cof_le (a' :: phi) (a :: phi)) by exact (cof_le_swap _ _ _ Ha').
    repeat split; [exact Hw | now apply T_glue |].
    apply T_conv with (TGlue a' T (qeqv f g) B); [| exact HE].
    apply T_glue; [exact Hw' | exact Hu2 | exact (Lhas _ _ _ _ Ht2 _ Hle) |].
    apply (fun H => Ltm _ _ _ _ _ H _ Hle).
    apply E_trans with (tm_subst1 t f).
    + apply E_sym; pose proof (tm_eq_subst1_arg _ _ _ _ _ _ _ HGa Hf Ht1 Htt) as H.
      now rewrite ty_subst1_shift in H.
    + apply E_trans with u; [exact Htu |].
      exact (Ltm _ _ _ _ _ Huu _ (cof_le_tl _ _)).
  - (* E_unglue *)
    intros phi Gamma a a' T f f' g g' B h h' Hw _ Hh _ Ha Ha' Hff (_ & _ & Hf2) Hgg
      (_ & _ & Hg2) _ (_ & _ & Hh2).
    destruct (wf_glue_inv _ _ _ _ _ _ _ Hw) as (HB & HT & _ & _).
    assert (Hle : cof_le (a' :: phi) (a :: phi)) by exact (cof_le_swap _ _ _ Ha').
    repeat split; [exact HB | exact (T_unglue _ _ _ _ _ _ _ _ Hw Hh) |].
    apply (T_unglue _ _ a' T f' g' B).
    + apply W_glue; [exact HB | exact (Lwf _ _ _ HT _ Hle) | exact (Lhas _ _ _ _ Hf2 _ Hle)
        | exact (Lhas _ _ _ _ Hg2 _ Hle)].
    + apply T_conv with (TGlue a T (qeqv f g) B); [exact Hh2 |].
      apply TE_glue; [exact Hw | exact Ha | exact Ha' | now apply TE_refl | exact Hff
        | exact Hgg | now apply TE_refl].
  - (* E_if_true *)
    intros phi Gamma C v1 v2 Hif HT.
    destruct (if_inv _ _ _ _ _ _ _ Hif) as (_ & _ & Hv1 & _); now repeat split.
  - (* E_if_false *)
    intros phi Gamma C v1 v2 Hif HT.
    destruct (if_inv _ _ _ _ _ _ _ Hif) as (_ & _ & _ & Hv2); now repeat split.
  - (* E_glue_face *)
    intros phi Gamma a T e B t u Hg HG Ha; repeat split; [exact HG | exact Hg |].
    destruct (glue_inv _ _ _ _ _ _ Hg) as (T1 & f1 & g1 & B1 & Hw1 & Ht & HE).
    apply T_conv with (TGlue a T1 (qeqv f1 g1) B1); [| exact HE].
    apply T_conv with T1; [exact (has_ty_cof_cut _ _ _ _ _ Ha Ht) |].
    apply TE_sym, TE_glue_face; [exact Hw1 | exact Ha].
  - (* E_unglue_face *)
    intros phi Gamma a T f g B h Hh HG Ha.
    destruct (wf_glue_inv _ _ _ _ _ _ _ HG) as (HB & _ & Hf & _).
    repeat split; [exact HB | exact (T_unglue _ _ _ _ _ _ _ _ HG Hh) |].
    pose proof (has_ty_subst1 _ _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Hh)
      (has_ty_cof_cut _ _ _ _ _ Ha Hf)
      (T_conv _ _ _ _ _ Hh (TE_glue_face _ _ _ _ _ _ HG Ha))) as H.
    now rewrite ty_subst1_shift in H.
  - (* E_unglue_beta *)
    intros phi Gamma a T f g B t u Hw _ Hu _ Ht _ Htu _.
    repeat split; [exact (wf_glue_inv_B _ _ _ _ _ _ Hw) | | exact Hu].
    exact (T_unglue _ _ _ _ _ _ _ _ Hw (T_glue _ _ _ _ _ _ _ _ _ Hw Hu Ht Htu)).
  - (* E_glue_eta *)
    intros phi Gamma a T f g B h Hh HG.
    assert (Hga : has_ty (a :: phi) Gamma h (TGlue a T (qeqv f g) B))
      by exact (Lhas _ _ _ _ Hh _ (cof_le_tl _ _)).
    assert (Haa : entails (a :: phi) a) by (apply E_hyp; now left).
    repeat split; [exact HG | exact Hh |].
    apply T_glue; [exact HG | exact (T_unglue _ _ _ _ _ _ _ _ HG Hh) | |].
    + apply (T_conv _ _ _ _ _ Hga), TE_glue_face; [| exact Haa].
      exact (Lwf _ _ _ HG _ (cof_le_tl _ _)).
    + apply E_sym; exact (E_unglue_face _ _ _ _ _ _ _ _ Hga Haa).
  - (* E_absurd *)
    intros phi Gamma t A Hbot Ht HA; repeat split; [exact HA | exact Ht | now apply T_abort].
  - (* E_split_l *)
    intros phi Gamma A a t b u Hs HA Ha.
    destruct (split_inv _ _ _ _ _ _ _ Hs) as (_ & Ht & _ & _).
    repeat split; [exact HA | exact Hs | exact (has_ty_cof_cut _ _ _ _ _ Ha Ht)].
  - (* E_split_r *)
    intros phi Gamma A a t b u Hs HA Hb.
    destruct (split_inv _ _ _ _ _ _ _ Hs) as (_ & _ & Hu & _).
    repeat split; [exact HA | exact Hs | exact (has_ty_cof_cut _ _ _ _ _ Hb Hu)].
  - (* E_split_eta *)
    intros phi Gamma A a t b Ht HA Hab; repeat split; [exact HA | exact Ht |].
    apply T_split; [exact Hab | exact HA | now apply has_ty_cof_weaken | now apply has_ty_cof_weaken |].
    apply E_refl, has_ty_cof_weaken, has_ty_cof_weaken, Ht.
Qed.

(** * Corollaries *)

Corollary has_ty_wf_ty phi Gamma t A : has_ty phi Gamma t A -> wf_ty phi Gamma A.
Proof. intros H; exact (proj1 (proj2 (proj2 judg_presup)) _ _ _ _ H). Qed.

Corollary ty_eq_wf_ty phi Gamma A B :
  ty_eq phi Gamma A B -> wf_ty phi Gamma A /\ wf_ty phi Gamma B.
Proof. apply judg_presup. Qed.

Corollary tm_eq_has_ty phi Gamma t u A :
  tm_eq phi Gamma t u A -> has_ty phi Gamma t A /\ has_ty phi Gamma u A.
Proof. intros H; exact (proj2 (proj2 (proj2 (proj2 (proj2 judg_presup))) _ _ _ _ _ H)). Qed.

(** An equality of instances of two equal families at equal terms. *)
Lemma ty_eq_subst1_both Gamma A B B' u u' :
  ty_eq [] (A :: Gamma) B B' -> tm_eq [] Gamma u u' A ->
  ty_eq [] Gamma (ty_subst1 u B) (ty_subst1 u' B').
Proof.
  intros EB Eu; pose proof (tm_eq_has_ty _ _ _ _ _ Eu) as [Hu _].
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
  apply (TE_trans _ _ _ _ _ (ty_eq_subst1 _ _ _ _ _ _ HG EB Hu)).
  exact (ty_eq_subst1_arg _ _ _ _ _ _ HG (proj2 (ty_eq_wf_ty _ _ _ _ EB)) Hu Eu).
Qed.
