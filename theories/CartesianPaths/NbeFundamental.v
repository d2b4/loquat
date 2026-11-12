(** The fundamental lemma of C1b's model in the domain of its
    evaluation: every judgment of C1b holds in the semantic judgments
    of NbeSemantic.v, under its cofibration hypotheses.

    Source: Written here, following CartesianPaths_SNe's Completeness.v
    (C1b-SNe), whose source is Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4,
    Theorem 6.7 (fundamental), p. 29. Departure from C1b-SNe: a typing
    also yields [split_coh] and [com_coh] (NbeSemCof.v, NbeSemCom.v),
    the premises of a split and of a composition that the rules reading
    them need.

    Departure from the paper: Theorem 6.7 also states [⊨ Γ ≈ Γ'],
    [Γ ⊨ σ : Δ] and [Γ ⊨ σ ≈ σ' : Δ], judgments this syntax does not
    have, and its clause for contexts is [⊨ Γ], where the one here is
    trivial.

    System: CartesianPaths. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export NbeSemCof NbeSemPaths NbeSemIf NbeSemCom.
From Loquat.CartesianPaths Require Import Induction.
Import ListNotations.

(** What a typing yields in the model. *)
Definition sem_typing phi Gamma t A : Prop :=
  sem_has_ty phi Gamma t A /\ split_coh phi Gamma t /\ com_coh phi Gamma t.

(** A typing of a term that is neither a split nor a composition. *)
Lemma sem_typing_intro phi Gamma t A :
  sem_has_ty phi Gamma t A ->
  (forall a t1 b u, t <> tsplit a t1 b u) -> (forall B r r' a t1 b, t <> com B r r' a t1 b) ->
  sem_typing phi Gamma t A.
Proof.
  intros H Hs Hc; split; [exact H | split].
  - intros a t1 b u E; destruct (Hs _ _ _ _ E).
  - intros B r r' a t1 b E; destruct (Hc _ _ _ _ _ _ E).
Qed.

Ltac typing_intro := apply sem_typing_intro; [| intros * E; discriminate E ..].

Theorem nbe_fundamental :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> sem_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> sem_typing phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> sem_ty_eq phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> sem_tm_eq phi Gamma t u A).
Proof.
  apply judg_mut; unfold sem_typing; auto.
  - (* W_bool *) intros; apply fund_W_bool.
  - (* W_path *) intros phi Gamma A a0 a1 _ HA _ [H0 _] _ [H1 _]; now apply fund_W_path.
  - (* T_var *) intros phi Gamma n A _ _ Hin; typing_intro; now apply fund_T_var.
  - (* T_true *) intros; typing_intro; apply fund_T_true.
  - (* T_false *) intros; typing_intro; apply fund_T_false.
  - (* T_if *)
    intros phi Gamma C u v1 v2 _ HC _ [Hu _] _ [H1 _] _ [H2 _]; typing_intro.
    now apply fund_T_if.
  - (* T_plam *)
    intros phi Gamma A t a0 a1 _ [Ht _] _ H0 _ H1; typing_intro; now apply fund_T_plam.
  - (* T_papp *)
    intros phi Gamma A a0 a1 t r _ [Ht _]; typing_intro; exact (fund_T_papp _ _ _ _ _ _ _ Ht).
  - (* T_com *)
    intros phi Gamma A r r' a t b _ HA _ [Ht _] _ [Hb _] _ Htb; split; [| split].
    + now apply fund_T_com.
    + intros ? ? ? ? E; discriminate E.
    + now apply coh_T_com.
  - (* T_abort *) intros phi Gamma A Hc _ _; typing_intro; now apply fund_T_abort.
  - (* T_split *)
    intros phi Gamma A a t b u Hab _ _ _ [Ht _] _ [Hu _] _ Htu; split; [| split].
    + now apply fund_T_split.
    + now apply (coh_T_split _ _ A).
    + intros ? ? ? ? ? ? E; discriminate E.
  - (* T_conv *)
    intros phi Gamma t A B _ (Ht & Hs & Hc) _ HAB; split; [| split]; auto.
    exact (fund_T_conv _ _ _ _ _ Ht HAB).
  - (* TE_refl *) intros; now apply fund_TE_refl.
  - (* TE_sym *) intros; now apply fund_TE_sym.
  - (* TE_trans *) intros; eapply fund_TE_trans; eassumption.
  - (* TE_path *) intros; now apply fund_TE_path.
  - (* TE_absurd *) intros; now apply fund_TE_absurd.
  - (* TE_split *) intros; eapply fund_TE_split; eassumption.
  - (* E_refl *) intros phi Gamma t A _ [Ht _]; now apply fund_E_refl.
  - (* E_sym *) intros; now apply fund_E_sym.
  - (* E_trans *) intros; eapply fund_E_trans; eassumption.
  - (* E_conv *) intros; eapply fund_E_conv; eassumption.
  - (* E_if *) intros; now apply fund_E_if.
  - (* E_plam *) intros phi Gamma A t t' a0 a1 _ [Hp _] _ Ht; now apply fund_E_plam.
  - (* E_papp *) intros phi Gamma A a0 a1 t t' r r' _ Ht Hr; now apply (fund_E_papp _ _ _ a0 a1).
  - (* E_com *) intros phi Gamma A A' r r1 r' r1' a a' t t' b b' _ [H _]; intros.
    now apply fund_E_com.
  - (* E_split *)
    intros phi Gamma A a a' t t' b b' u u' _ (H & Hs & _); intros.
    now apply fund_E_split.
  - (* E_if_true *) intros phi Gamma C v1 v2 _ [H _]; now apply fund_E_if_true.
  - (* E_if_false *) intros phi Gamma C v1 v2 _ [H _]; now apply fund_E_if_false.
  - (* E_path_beta *) intros phi Gamma A a0 a1 t r _ [H _]; eapply fund_E_path_beta; exact H.
  - (* E_path_eta *) intros phi Gamma A a0 a1 t _ [H _]; eapply fund_E_path_eta; exact H.
  - (* E_papp0 *) intros phi Gamma A a0 a1 t _ [H _]; eapply fund_E_papp0; exact H.
  - (* E_papp1 *) intros phi Gamma A a0 a1 t _ [H _]; eapply fund_E_papp1; exact H.
  - (* E_com_refl *)
    intros phi Gamma A r r' a t b _ (H & _ & Hc) Hr; now apply fund_E_com_refl.
  - (* E_com_tube *)
    intros phi Gamma A r r' a t b _ (H & _ & Hc) Ha; now apply fund_E_com_tube.
  - (* E_com_true *)
    intros phi Gamma r r' a t b _ [H _] _ Ht _ Hb; apply fund_E_com_canon; auto.
  - (* E_com_false *)
    intros phi Gamma r r' a t b _ [H _] _ Ht _ Hb; apply fund_E_com_canon; auto.
  - (* E_com_path *) intros phi Gamma A a0 a1 r r' a t b _ [H _]; now apply fund_E_com_path.
  - (* E_absurd *) intros phi Gamma t A Hc _ [H _]; now apply fund_E_absurd.
  - (* E_split_l *) intros phi Gamma A a t b u _ [H _] Ha; now apply fund_E_split_l.
  - (* E_split_r *)
    intros phi Gamma A a t b u _ (H & Hs & _) Hb; now apply fund_E_split_r.
  - (* E_split_eta *) intros phi Gamma A a t b _ [H _] _; now apply fund_E_split_eta.
Qed.
