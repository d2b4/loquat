(** Closure of the relations of [Model.v] under reduction, and their
    symmetry and transitivity at types equal to some type, proved
    together by induction on size.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3: the Expansion Lemma (Lemma 3.11,
    p. 13), and Lemma 3.8 (pp. 10–11): the invariance of forced equality
    of terms under forced equality of types (its (1)(b)), and the
    transitivity (its (2) and (3)) and symmetry (its (4) and (5)) of
    forced equality of types and of terms; here for the untyped reduction of
    [ModelReduction.v] and the relations of [Model.v], which need no
    typing, and for types with no reduction, where the paper's induction
    on the derivation of a type is induction on its size.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianPiSigma Require Export Model.
Import ListNotations.

(** * Closure under reduction *)

Lemma whsteps_bool_step t t1 c :
  whstep t t1 -> is_bool c -> whsteps t c <-> whsteps t1 c.
Proof.
  intros H Hc; split; [| eauto using whsteps].
  intros H'; apply (whsteps_step_inv _ _ _ H H').
  destruct Hc as [-> | ->]; auto using whnf_true, whnf_false.
Qed.

Theorem sty_whstep A : forall t t1 t', whstep t t1 ->
  (sty A t t' <-> sty A t1 t') /\ (sty A t' t <-> sty A t' t1).
Proof.
  induction A as [A IH] using ty_size_ind; intros t t1 t' Hs.
  destruct A as [| A B | A B | A a0 a1].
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
    split; split; intros (H1 & H2 & H3 & H4); repeat split;
      first [assumption | apply E0; assumption | apply E1; assumption].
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

(** * Symmetry and transitivity *)

Definition sty_per (A : ty) : Prop :=
  (forall t t', sty A t t' -> sty A t' t) /\
  (forall t t' t'', sty A t t' -> sty A t' t'' -> sty A t t'').

(** What an equality of types gives, proved by induction on size. *)
Definition core (A : ty) : Prop :=
  forall A', teq A A' ->
    (forall t t', sty A t t' <-> sty A' t t') /\ teq A' A /\
    (forall A'', teq A' A'' -> teq A A'') /\ sty_per A.

Lemma sty_refl_l A t t' : sty_per A -> sty A t t' -> sty A t t.
Proof. intros [Hs Ht] H; exact (Ht _ _ _ H (Hs _ _ H)). Qed.

Lemma sty_refl_r A t t' : sty_per A -> sty A t t' -> sty A t' t'.
Proof. intros [Hs Ht] H; exact (Ht _ _ _ (Hs _ _ H) H). Qed.

(** Relatedness to an endpoint, across equal types. *)
Lemma rel_end A A' a a' x :
  (forall t t', sty A t t' <-> sty A' t t') -> sty_per A -> sty A a a' ->
  sty A x a <-> sty A' x a'.
Proof.
  intros E [Hs Ht] Ha; rewrite <- E; split; intros H; [exact (Ht _ _ _ H Ha) |].
  exact (Ht _ _ _ H (Hs _ _ Ha)).
Qed.

Ltac no_mixed H := try (destruct (teq_head _ _ H); fail).

Lemma core_bool : core TBool.
Proof.
  intros A' HA; destruct A'; no_mixed HA; split; [tauto | split; [exact I | split]].
  - intros A'' H; destruct A''; no_mixed H; exact I.
  - split; [intros t t'; rewrite !sty_bool; firstorder |].
    intros t t' t''; rewrite !sty_bool.
    intros (c & Hc & H1 & H2) (c' & Hc' & H1' & H2'); exists c; split; auto.
    split; [exact H1 |].
    rewrite (whsteps_nf_unique _ _ _ H2 H1');
      [exact H2' | destruct Hc as [-> | ->] | destruct Hc' as [-> | ->]];
      auto using whnf_true, whnf_false.
Qed.

(** The family of a Π or Σ type equal to another sends equal terms to
    equal types. *)
Lemma family_eq A B B' :
  sty_per A ->
  (forall u, core (ty_subst1 u B)) ->
  (forall u u', sty A u u' -> teq (ty_subst1 u B) (ty_subst1 u' B')) ->
  forall u u', sty A u u' -> teq (ty_subst1 u B) (ty_subst1 u' B).
Proof.
  intros PA IB HBB u u' Hu.
  destruct (IB u' _ (HBB u' u' (sty_refl_r _ _ _ PA Hu))) as (_ & S1 & _).
  destruct (IB u _ (HBB u u' Hu)) as (_ & _ & T1 & _).
  exact (T1 _ S1).
Qed.

Lemma core_pi A B :
  (forall C, ty_size C < ty_size (TPi A B) -> core C) -> core (TPi A B).
Proof.
  intros IH A' HA; destruct A' as [| A' B' | | ]; no_mixed HA.
  apply teq_pi in HA as [HAA HBB].
  destruct (IH A ltac:(size_le) A' HAA) as (EA & SA & TA & PA).
  assert (IB : forall u, core (ty_subst1 u B)) by (intros u; apply IH; size_le).
  assert (BB := family_eq _ _ _ PA IB HBB).
  split; [| split; [| split]].
  - intros t t'; rewrite !sty_pi; split; intros H u u' Hu.
    + apply EA in Hu as Hu'.
      destruct (IB u _ (HBB u u (sty_refl_l _ _ _ PA Hu'))) as (E & _).
      apply E, H, Hu'.
    + destruct (IB u _ (HBB u u (sty_refl_l _ _ _ PA Hu))) as (E & _).
      apply E, H, EA, Hu.
  - apply teq_pi; split; [exact SA |]; intros u u' Hu; apply EA in Hu.
    destruct (IB u' _ (HBB u' u (proj1 PA _ _ Hu))) as (_ & S & _); exact S.
  - intros A'' H; destruct A'' as [| A'' B'' | | ]; no_mixed H.
    apply teq_pi in H as [HA'' HB''].
    apply teq_pi; split; [apply TA, HA'' |]; intros u u' Hu.
    destruct (IB u _ (HBB u u' Hu)) as (_ & _ & T & _).
    apply T, HB'', EA, (sty_refl_r _ _ _ PA Hu).
  - split.
    + intros t t' H; apply sty_pi; intros u u' Hu.
      assert (Hu' := proj1 PA _ _ Hu); rewrite sty_pi in H.
      destruct (IB u' _ (BB u' u Hu')) as (E & _ & _ & [Hs _]).
      apply E, Hs, H, Hu'.
    + intros t t' t'' H1 H2; apply sty_pi; intros u u' Hu.
      rewrite sty_pi in H1, H2.
      destruct (IB u _ (BB u u' Hu)) as (E & _ & _ & [_ Ht]).
      apply (Ht _ _ _ (H1 u u' Hu)), E, H2, (sty_refl_r _ _ _ PA Hu).
Qed.

Lemma core_sigma A B :
  (forall C, ty_size C < ty_size (TSigma A B) -> core C) -> core (TSigma A B).
Proof.
  intros IH A' HA; destruct A' as [| | A' B' | ]; no_mixed HA.
  apply teq_sigma in HA as [HAA HBB].
  destruct (IH A ltac:(size_le) A' HAA) as (EA & SA & TA & PA).
  assert (IB : forall u, core (ty_subst1 u B)) by (intros u; apply IH; size_le).
  assert (BB := family_eq _ _ _ PA IB HBB).
  split; [| split; [| split]].
  - intros t t'; rewrite !sty_sigma; split; intros [H1 H2]; (split; [apply EA, H1 |]);
      intros u Hu.
    + apply EA in Hu.
      destruct (IB u _ (HBB u u (sty_refl_l _ _ _ PA Hu))) as (E & _).
      apply E, H2, Hu.
    + destruct (IB u _ (HBB u u (sty_refl_l _ _ _ PA Hu))) as (E & _).
      apply E, H2, EA, Hu.
  - apply teq_sigma; split; [exact SA |]; intros u u' Hu; apply EA in Hu.
    destruct (IB u' _ (HBB u' u (proj1 PA _ _ Hu))) as (_ & S & _); exact S.
  - intros A'' H; destruct A'' as [| | A'' B'' | ]; no_mixed H.
    apply teq_sigma in H as [HA'' HB''].
    apply teq_sigma; split; [apply TA, HA'' |]; intros u u' Hu.
    destruct (IB u _ (HBB u u' Hu)) as (_ & _ & T & _).
    apply T, HB'', EA, (sty_refl_r _ _ _ PA Hu).
  - split.
    + intros t t' H; rewrite sty_sigma in *; destruct H as [H1 H2].
      split; [apply (proj1 PA), H1 |]; intros u Hu.
      assert (Hu' := proj2 PA _ _ _ Hu (proj1 PA _ _ H1)).
      destruct (IB u _ (BB u u (sty_refl_l _ _ _ PA Hu'))) as (_ & _ & _ & [Hs _]).
      apply Hs, H2, Hu'.
    + intros t t' t'' H H'; rewrite sty_sigma in *.
      destruct H as [H1 H2], H' as [H1' H2'].
      split; [apply (proj2 PA _ _ _ H1 H1') |]; intros u Hu.
      destruct (IB u _ (BB u u (sty_refl_l _ _ _ PA Hu))) as (_ & _ & _ & [_ Ht]).
      apply (Ht _ _ _ (H2 u Hu)), H2', (proj2 PA _ _ _ Hu H1).
Qed.

Lemma core_path A a0 a1 :
  (forall C, ty_size C < ty_size (TPath A a0 a1) -> core C) ->
  core (TPath A a0 a1).
Proof.
  intros IH A' HA; destruct A' as [| | | A' a0' a1']; no_mixed HA.
  apply teq_path in HA as (HZ & H0 & H1).
  destruct (IH (ty_dsubst1 d0 A) ltac:(size_le) _ (HZ false)) as (E0 & S0 & T0 & P0).
  destruct (IH (ty_dsubst1 d1 A) ltac:(size_le) _ (HZ true)) as (E1 & S1 & T1 & P1).
  split; [| split; [| split]].
  - intros t t'; rewrite !sty_path.
    rewrite !(rel_end _ _ _ _ _ E0 P0 H0), !(rel_end _ _ _ _ _ E1 P1 H1); reflexivity.
  - apply teq_path; split; [| split].
    + intros z; destruct (IH (ty_dsubst1 (bdim z) A) ltac:(size_le) _ (HZ z))
        as (_ & S & _); exact S.
    + apply E0, (proj1 P0), H0.
    + apply E1, (proj1 P1), H1.
  - intros A'' H; destruct A'' as [| | | A'' a0'' a1'']; no_mixed H.
    apply teq_path in H as (HZ' & H0' & H1').
    apply teq_path; split; [| split].
    + intros z; destruct (IH (ty_dsubst1 (bdim z) A) ltac:(size_le) _ (HZ z))
        as (_ & _ & T & _); exact (T _ (HZ' z)).
    + apply E0 in H0'; exact (proj2 P0 _ _ _ H0 H0').
    + apply E1 in H1'; exact (proj2 P1 _ _ _ H1 H1').
  - split; intros t t'; [rewrite !sty_path; tauto |].
    intros t''; rewrite !sty_path; tauto.
Qed.

Theorem core_all A : core A.
Proof.
  induction A as [[| A B | A B | A a0 a1] IH] using ty_size_ind;
    auto using core_bool, core_pi, core_sigma, core_path.
Qed.

(** * Consequences *)

Corollary teq_sty A A' t t' : teq A A' -> sty A t t' <-> sty A' t t'.
Proof. intros H; exact (proj1 (core_all A A' H) t t'). Qed.

Corollary teq_sym A A' : teq A A' -> teq A' A.
Proof. intros H; exact (proj1 (proj2 (core_all A A' H))). Qed.

Corollary teq_trans A A' A'' : teq A A' -> teq A' A'' -> teq A A''.
Proof. intros H; exact (proj1 (proj2 (proj2 (core_all A A' H))) A''). Qed.

Corollary teq_refl_l A A' : teq A A' -> teq A A.
Proof. intros H; exact (teq_trans _ _ _ H (teq_sym _ _ H)). Qed.

Corollary teq_per A A' : teq A A' -> sty_per A.
Proof. intros H; exact (proj2 (proj2 (proj2 (core_all A A' H)))). Qed.

Corollary sty_sym A A' t t' : teq A A' -> sty A t t' -> sty A t' t.
Proof. intros H; exact (proj1 (teq_per _ _ H) t t'). Qed.

Corollary sty_trans A A' t t' t'' :
  teq A A' -> sty A t t' -> sty A t' t'' -> sty A t t''.
Proof. intros H; exact (proj2 (teq_per _ _ H) t t' t''). Qed.

(** * Examples *)

(** The identity on [bool] is equal to itself at [bool → bool]. *)
Example sty_id_bool : sty (TPi TBool TBool) id_bool id_bool.
Proof.
  apply sty_pi; intros u u' Hu.
  apply (sty_expand_l _ _ _ _ (whs_step _ _ _ (WH_app_beta _ _) (whs_refl _))).
  apply (sty_expand_r _ _ _ _ (whs_step _ _ _ (WH_app_beta _ _) (whs_refl _))).
  exact Hu.
Qed.
