(** The fundamental lemma of C2-Plain's completeness model: every
    judgment of C2-Plain yields its motive (NbeFundMotive.v), so a
    typing and an equality of terms hold in the semantic judgments of
    NbeSemJudg.v, with their types valid at every depth, and an
    equality of types is semantic, both sides valid at every depth.
    Each case applies the semantic rule of its rule (NbeSemForm.v,
    NbeSemIf.v, NbeSemSplit.v, NbeSemGlueTy.v, NbeSemGlue.v,
    NbeSemUnglue.v) to the motives of its premises, and the parts of a
    Glue type valid at every depth supply the premises that Typing.v's
    rules leave to the Glue type.

    Source: Written here, following C2's NbeFundamental.v
    (CartesianGlue) for the fragment, without its instances at
    substitutions of dimensions (NbeFundMotive.v). C2's file follows
    Hu, Jang and Pientka, Normalization by evaluation for modal
    dependent type theory, JFP 33, 2023, §6.4, Theorem 6.7
    (fundamental), p. 29, published version.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeFundMotive, CartesianGlue_Plain.NbeSemIf,
    CartesianGlue_Plain.NbeSemSplit, CartesianGlue_Plain.Typing,
    CartesianInterval.Entailment, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Entailment Stability.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export NbeFundMotive NbeSemIf NbeSemSplit.
Import ListNotations.

(** The hypotheses of a context, from a valid type in it. *)
Notation cv_ctx H := (proj1 (proj1 H)).

(** * The fundamental lemma *)

Theorem cfundamental :
  (forall phi Gamma, wf_ctx phi Gamma -> cvctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> cv_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> cv_typing phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> cv_tyeq phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> cv_tmeq phi Gamma t u A).
Proof.
  apply judg_mut.
  - (* C_nil *) intros; exact I.
  - (* C_cons *) intros phi Gamma A _ HG _ HA; exact (conj HG HA).
  - (* W_bool *) intros phi Gamma _ HG; exact (conj (csem_bool _ _ (cvctx_csem _ _ HG)) I).
  - (* W_glue *)
    intros phi Gamma a T f g B _ HB _ HT _ Hf _ Hg.
    split; [exact (csem_wf_glue _ _ _ _ _ _ _ (proj1 HB) (proj1 HT) (proj1 Hf) (proj1 Hg)) |].
    split; [exact HT | split; [exact HB |]]; exists f, g; split; [reflexivity | exact (proj1 Hf)].
  - (* T_var *)
    intros phi Gamma n A _ HG Hin.
    apply cv_typing_intro; [exact (csem_var _ _ _ _ (cvctx_csem _ _ HG) Hin)
                           | exact (cvctx_var _ _ _ _ HG Hin) | intros * E; discriminate E].
  - (* T_true *)
    intros phi Gamma _ HG; pose proof (cvctx_csem _ _ HG) as HG'.
    apply cv_typing_intro; [exact (csem_true _ _ HG') | exact (conj (csem_bool _ _ HG') I)
                           | intros * E; discriminate E].
  - (* T_false *)
    intros phi Gamma _ HG; pose proof (cvctx_csem _ _ HG) as HG'.
    apply cv_typing_intro; [exact (csem_false _ _ HG') | exact (conj (csem_bool _ _ HG') I)
                           | intros * E; discriminate E].
  - (* T_if *)
    intros phi Gamma C u v1 v2 _ HC _ Hu _ Hv1 _ Hv2.
    apply cv_typing_intro; [| exact (cv_ty_subst1 _ _ _ _ _ (proj1 Hu) HC) | intros * E; discriminate E].
    exact (csem_if _ _ _ _ _ _ _ _ _ _ (proj1 HC) (proj1 Hu) (proj1 Hv1) (proj1 Hv2)).
  - (* T_glue *)
    intros phi Gamma a T f g B t u _ HW _ Hu _ Ht _ Hfu.
    destruct (cv_glue_parts _ _ _ _ _ _ _ HW) as (HT & HB & Hf).
    apply cv_typing_intro; [| exact HW | intros * E; discriminate E].
    exact (csem_glue _ _ _ _ _ _ _ _ _ _ _ _ (proj1 HW) (proj1 HT) (proj1 HB) Hf
             (entails_head _ _) (entails_head _ _) (proj1 Ht) (proj1 Hu) (proj1 Hfu)).
  - (* T_unglue *)
    intros phi Gamma a T f g B h _ _ _ Hh.
    destruct (cv_glue_parts _ _ _ _ _ _ _ (proj2 (proj2 Hh))) as (HT & HB & Hf).
    apply cv_typing_intro; [| exact HB | intros * E; discriminate E].
    exact (csem_unglue _ _ _ _ _ _ _ _ _ _ _ _ (entails_head _ _) (entails_head _ _) (proj1 HB) Hf
             (proj1 (proj2 (proj2 Hh))) (proj1 Hh)).
  - (* T_abort *)
    intros phi Gamma A Hb _ HA.
    apply cv_typing_intro; [exact (csem_tm_absurd _ _ _ _ _ (cv_ctx HA) Hb) | exact HA
                           | intros * E; discriminate E].
  - (* T_split *)
    intros phi Gamma A a t b u Hab _ HA _ Ht _ Hu _ Htu.
    split; [exact (csem_split _ _ _ _ _ _ _ Hab (proj1 HA) (proj1 Ht) (proj1 Hu) (proj1 Htu)) |].
    split; [| exact HA].
    intros a1 t1 b1 u1 E; injection E as -> -> -> ->.
    exact (conj Hab (conj (proj1 Hu) (proj1 Htu))).
  - (* T_conv *) intros phi Gamma t A B _ Ht _ HAB; exact (cv_typing_conv _ _ _ _ _ HAB Ht).
  - (* TE_refl *) intros phi Gamma A _ HA; exact (cv_tyeq_refl _ _ _ HA).
  - (* TE_sym *) intros phi Gamma A B _ H; exact (cv_tyeq_sym _ _ _ _ H).
  - (* TE_trans *) intros phi Gamma A B C _ H _ H'; exact (cv_tyeq_trans _ _ _ _ _ H H').
  - (* TE_glue *)
    intros phi Gamma a a' T T' f f' g g' B B' _ HW Ha Ha' _ HT _ Hf _ Hg _ HB.
    pose proof (csem_ty_glue _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' (proj1 HT) (proj1 Hf) (proj1 Hg)
                  (proj1 HB)) as H.
    split; [exact H | split; [exact HW |]].
    split; [exact (csem_ty_wf_r _ _ _ _ H) |].
    split; [exact (cv_ty_le _ _ _ _ (cof_le_swap _ _ _ Ha') (proj2 (proj2 HT))) |].
    split; [exact (proj2 (proj2 HB)) |].
    exists f', g'; split; [reflexivity |].
    apply (csem_tm_le _ _ _ _ _ _ (cof_le_swap _ _ _ Ha')).
    exact (csem_open_conv _ _ _ _ _ _ _ (proj1 HT) (csem_ty_le _ _ _ _ _ (cof_le_tl phi a) (proj1 HB))
             (csem_tm_r _ _ _ _ _ (proj1 Hf))).
  - (* TE_glue_face *)
    intros phi Gamma a T e B _ HW Ha.
    split; [exact (csem_ty_glue_face _ _ _ _ _ _ (proj1 HW) Ha) | split; [exact HW |]].
    destruct HW as (_ & HT & _); exact (cv_ty_le _ _ _ _ (cof_le_cut _ _ Ha) HT).
  - (* TE_absurd *)
    intros phi Gamma A B Hb _ HA _ HB.
    exact (conj (csem_ty_absurd _ _ _ _ (cv_ctx HA) Hb) (conj HA HB)).
  - (* TE_split *)
    intros phi Gamma A B a b Hab _ HA _ HB _ H1 _ H2.
    exact (conj (csem_ty_split _ _ _ _ _ _ (cv_ctx HA) Hab (proj1 H1) (proj1 H2)) (conj HA HB)).
  - (* E_refl *) intros phi Gamma t A _ H; exact (conj (proj1 H) (proj2 (proj2 H))).
  - (* E_sym *) intros phi Gamma t u A _ H; exact (cv_tmeq_sym _ _ _ _ _ H).
  - (* E_trans *) intros phi Gamma t u v A _ H _ H'; exact (cv_tmeq_trans _ _ _ _ _ _ H H').
  - (* E_conv *) intros phi Gamma t u A B _ H _ HAB; exact (cv_tmeq_conv _ _ _ _ _ _ HAB H).
  - (* E_if *)
    intros phi Gamma C C' u u' v1 v1' v2 v2' _ HC _ Hu _ Hv1 _ Hv2.
    split; [exact (csem_if _ _ _ _ _ _ _ _ _ _ (proj1 HC) (proj1 Hu) (proj1 Hv1) (proj1 Hv2)) |].
    exact (cv_ty_subst1 _ _ _ _ _ (csem_tm_l _ _ _ _ _ (proj1 Hu)) (proj1 (proj2 HC))).
  - (* E_split *)
    intros phi Gamma A a a' t t' b b' u u' _ Hs Ha Ha' Hb Hb' _ Ht _ Hu.
    destruct Hs as (Hs & Hc & HA); destruct (Hc _ _ _ _ eq_refl) as (Hab & Hu0 & Htu).
    exact (conj (csem_split_cong _ _ _ _ _ _ _ _ _ _ _ Hs Hab Hu0 Htu Ha Ha' Hb Hb'
                   (proj1 Ht) (proj1 Hu)) HA).
  - (* E_glue *)
    intros phi Gamma a a' T f g B t t' u u' _ HW Ha Ha' _ Ht _ Hu _ Hfu.
    destruct (cv_glue_parts _ _ _ _ _ _ _ HW) as (HT & HB & Hf).
    split; [| exact HW].
    exact (csem_glue _ _ _ _ _ _ _ _ _ _ _ _ (proj1 HW) (proj1 HT) (proj1 HB) Hf Ha Ha'
             (proj1 Ht) (proj1 Hu) (proj1 Hfu)).
  - (* E_unglue *)
    intros phi Gamma a a' T f f' g g' B h h' _ HW _ _ Ha Ha' _ Hf _ Hg _ Hh.
    destruct (cv_glue_parts _ _ _ _ _ _ _ HW) as (HT & HB & _).
    split; [| exact HB].
    exact (csem_unglue _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' (proj1 HB) (proj1 Hf)
             (csem_ty_glue _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' (proj1 HT) (proj1 Hf) (proj1 Hg) (proj1 HB))
             (proj1 Hh)).
  - (* E_if_true *)
    intros phi Gamma C v1 v2 _ H; exact (conj (csem_if_true _ _ _ _ _ (proj1 H)) (proj2 (proj2 H))).
  - (* E_if_false *)
    intros phi Gamma C v1 v2 _ H; exact (conj (csem_if_false _ _ _ _ _ (proj1 H)) (proj2 (proj2 H))).
  - (* E_glue_face *)
    intros phi Gamma a T e B t u _ H Ha.
    exact (conj (csem_glue_face _ _ _ _ _ _ _ _ (proj1 H) Ha) (proj2 (proj2 H))).
  - (* E_unglue_face *)
    intros phi Gamma a T f g B h _ H Ha.
    destruct (cv_glue_parts _ _ _ _ _ _ _ (proj2 (proj2 H))) as (_ & HB & Hf).
    exact (conj (csem_unglue_face _ _ _ _ _ _ _ _ (proj1 HB) Hf (proj1 H) Ha) HB).
  - (* E_unglue_beta *)
    intros phi Gamma a T f g B t u _ HW _ Hu _ Ht _ Hfu.
    destruct (cv_glue_parts _ _ _ _ _ _ _ HW) as (_ & HB & Hf).
    exact (conj (csem_unglue_beta _ _ _ _ _ _ _ _ _ (proj1 HB) Hf (proj1 Ht) (proj1 Hu) (proj1 Hfu))
             HB).
  - (* E_glue_eta *)
    intros phi Gamma a T f g B h _ H.
    destruct (cv_glue_parts _ _ _ _ _ _ _ (proj2 (proj2 H))) as (HT & HB & Hf).
    exact (conj (csem_glue_eta _ _ _ _ _ _ _ _ (proj1 HT) (proj1 HB) Hf (proj1 H))
             (proj2 (proj2 H))).
  - (* E_absurd *)
    intros phi Gamma t A Hb _ H.
    exact (conj (csem_tm_absurd _ _ _ _ _ (cv_ctx (proj2 (proj2 H))) Hb) (proj2 (proj2 H))).
  - (* E_split_l *)
    intros phi Gamma A a t b u _ H Ha.
    exact (conj (csem_split_l _ _ _ _ _ _ _ (proj1 H) Ha) (proj2 (proj2 H))).
  - (* E_split_r *)
    intros phi Gamma A a t b u _ H Hb.
    destruct H as (H & Hc & HA); destruct (Hc _ _ _ _ eq_refl) as (_ & Hu & Htu).
    exact (conj (csem_split_r _ _ _ _ _ _ _ H Hu Htu Hb) HA).
  - (* E_split_eta *)
    intros phi Gamma A a t b _ H _.
    exact (conj (csem_split_eta _ _ _ _ _ _ (proj1 H)) (proj2 (proj2 H))).
Qed.
