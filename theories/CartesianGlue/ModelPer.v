(** Symmetry and transitivity of the relations of C2's model
    (Model.v), and the invariance of equality of terms under equality
    of types, proved together by induction on size.

    Source: Written here, following C1c's ModelPer.v (CartesianPiSigma),
    whose induction this file extends with Glue types, and through it
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §3:
    the invariance of forced equality under forced equality of types
    and its transitivity (Lemma 3.8, p. 10), with symmetry beside them.
    The induction on the left type takes a face on the left by
    ModelPerFaces.v's [core_face]; for a left type without a face, an
    inner induction on the right type peels the right type's faces
    ([core_at_face]), and the cases below take types without faces,
    head by head. Path types are compared at every dimension, and two
    Glue types off their faces at every instance where their
    cofibrations hold, so the induction also covers those instances
    of the partial and equivalence types ([core_glue]), and the
    domain of a Π type, related after every substitution of
    dimensions, at each of its instances ([core_pi]).

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.ModelPerFaces, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianGlue Require Export ModelPerFaces.
Import ListNotations.

(** * Types without faces, head by head *)

Ltac no_mixed H :=
  try (match type of H with teq ?X ?Y =>
         let Hh := fresh in
         assert (Hh : same_head X Y)
           by (apply teq_head; first [exact H | reflexivity | assumption]);
         destruct Hh; fail end).

Lemma core_bool A' : face A' = None -> teq TBool A' -> core_at TBool A'.
Proof.
  intros EA' HA; destruct A'; no_mixed HA; split; [tauto | split; [exact I | split]].
  - apply trans_lift; intros A'' EA'' H; destruct A''; no_mixed H; exact I.
  - split; [intros t t'; rewrite !sty_bool; firstorder |].
    intros t t' t''; rewrite !sty_bool.
    intros (c & Hc & H1 & H2) (c' & Hc' & H1' & H2'); exists c; split; auto.
    split; [exact H1 |].
    rewrite (whsteps_nf_unique _ _ _ H2 H1');
      [exact H2' | destruct Hc as [-> | ->] | destruct Hc' as [-> | ->]];
      auto using whnf_true, whnf_false.
Qed.

(** The family of a Π or Σ type equal to another sends terms equal
    at its domain, [ksty] for Π and [sty] for Σ, to equal types. *)
Lemma family_eq (R : tm -> tm -> Prop) B B' :
  (forall u u', R u u' -> R u' u') ->
  (forall u, core (ty_subst1 u B)) ->
  (forall u u', R u u' -> teq (ty_subst1 u B) (ty_subst1 u' B')) ->
  forall u u', R u u' -> teq (ty_subst1 u B) (ty_subst1 u' B).
Proof.
  intros PA IB HBB u u' Hu.
  destruct (IB u' _ (HBB u' u' (PA _ _ Hu))) as (_ & S1 & _).
  destruct (IB u _ (HBB u u' Hu)) as (_ & _ & T1 & _).
  exact (T1 _ S1).
Qed.

Lemma core_pi A B A' :
  (forall C, ty_msize C < ty_msize (TPi A B) -> core C) ->
  face A' = None -> teq (TPi A B) A' -> core_at (TPi A B) A'.
Proof.
  intros IH EA' HA; destruct A' as [| A' B' | | |]; no_mixed HA.
  apply teq_pi in HA as [HAA HBB].
  destruct (kcore A A' (fun sigma => IH (ty_dsubst sigma A) ltac:(size_le)) HAA) as (EA & SA & TA & PA).
  assert (IB : forall u, core (ty_subst1 u B)) by (intros u; apply IH; size_le).
  assert (BB := family_eq _ _ _ (fun u u' => ksty_refl_r A u u' PA) IB HBB).
  split; [| split; [| split]].
  - intros t t'; rewrite !sty_pi; split; intros H u u' Hu.
    + apply EA in Hu as Hu'.
      destruct (IB u _ (HBB u u (ksty_refl_l _ _ _ PA Hu'))) as (E & _).
      apply E, H, Hu'.
    + destruct (IB u _ (HBB u u (ksty_refl_l _ _ _ PA Hu))) as (E & _).
      apply E, H, EA, Hu.
  - apply teq_pi; split; [exact SA |]; intros u u' Hu; apply EA in Hu.
    destruct (IB u' _ (HBB u' u (proj1 PA _ _ Hu))) as (_ & S & _); exact S.
  - apply trans_lift; intros A'' EA'' H; destruct A'' as [| A'' B'' | | |]; no_mixed H.
    apply teq_pi in H as [HA'' HB''].
    apply teq_pi; split; [apply TA, HA'' |]; intros u u' Hu.
    destruct (IB u _ (HBB u u' Hu)) as (_ & _ & T & _).
    apply T, HB'', EA, (ksty_refl_r _ _ _ PA Hu).
  - split.
    + intros t t' H; apply sty_pi; intros u u' Hu.
      assert (Hu' := proj1 PA _ _ Hu); rewrite sty_pi in H.
      destruct (IB u' _ (BB u' u Hu')) as (E & _ & _ & [Hs _]).
      apply E, Hs, H, Hu'.
    + intros t t' t'' H1 H2; apply sty_pi; intros u u' Hu.
      rewrite sty_pi in H1, H2.
      destruct (IB u _ (BB u u' Hu)) as (E & _ & _ & [_ Ht]).
      apply (Ht _ _ _ (H1 u u' Hu)), E, H2, (ksty_refl_r _ _ _ PA Hu).
Qed.

Lemma core_sigma A B A' :
  (forall C, ty_msize C < ty_msize (TSigma A B) -> core C) ->
  face A' = None -> teq (TSigma A B) A' -> core_at (TSigma A B) A'.
Proof.
  intros IH EA' HA; destruct A' as [| | A' B' | |]; no_mixed HA.
  apply teq_sigma in HA as [HAA HBB].
  destruct (IH A ltac:(size_le) A' HAA) as (EA & SA & TA & PA).
  assert (IB : forall u, core (ty_subst1 u B)) by (intros u; apply IH; size_le).
  assert (BB := family_eq _ _ _ (fun u u' => sty_refl_r A u u' PA) IB HBB).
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
  - apply trans_lift; intros A'' EA'' H; destruct A'' as [| | A'' B'' | |]; no_mixed H.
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

Lemma core_path A a0 a1 A' :
  (forall C, ty_msize C < ty_msize (TPath A a0 a1) -> core C) ->
  face A' = None -> teq (TPath A a0 a1) A' -> core_at (TPath A a0 a1) A'.
Proof.
  intros IH EA' HA; destruct A' as [| | | A' a0' a1' |]; no_mixed HA.
  apply teq_path in HA as (HZ & H0 & H1).
  assert (IZ : forall r, core_at (ty_dsubst1 r A) (ty_dsubst1 r A'))
    by (intros r; apply IH; [size_le | exact (HZ r)]).
  assert (ER : forall r t t', sty (ty_dsubst1 r A) t t' <-> sty (ty_dsubst1 r A') t t')
    by (intros r; apply (IZ r)).
  destruct (IZ d0) as (E0 & S0 & T0 & P0).
  destruct (IZ d1) as (E1 & S1 & T1 & P1).
  split; [| split; [| split]].
  - intros t t'; rewrite !sty_path.
    rewrite !(rel_end _ _ _ _ _ E0 P0 H0), !(rel_end _ _ _ _ _ E1 P1 H1).
    split; intros (HR & R); (split; [intros r; apply ER, HR | exact R]).
  - apply teq_path; split; [| split].
    + intros r; destruct (IZ r) as (_ & S & _); exact S.
    + apply E0, (proj1 P0), H0.
    + apply E1, (proj1 P1), H1.
  - apply trans_lift; intros A'' EA'' H; destruct A'' as [| | | A'' a0'' a1'' |];
      no_mixed H.
    apply teq_path in H as (HZ' & H0' & H1').
    apply teq_path; split; [| split].
    + intros r; destruct (IZ r) as (_ & _ & T & _); exact (T _ (HZ' r)).
    + apply E0 in H0'; exact (proj2 P0 _ _ _ H0 H0').
    + apply E1 in H1'; exact (proj2 P1 _ _ _ H1 H1').
  - split.
    + intros t t'; rewrite !sty_path; intros (HR & R); split; [| tauto].
      intros r; destruct (IZ r) as (_ & _ & _ & [Ps _]); exact (Ps _ _ (HR r)).
    + intros t t' t''; rewrite !sty_path; intros (HR & R) (HR' & R'); split; [| tauto].
      intros r; destruct (IZ r) as (_ & _ & _ & [_ Pt]); exact (Pt _ _ _ (HR r) (HR' r)).
Qed.

(** A Glue type off its cofibration: equality at it is that of the
    bases of the [glue]s its terms reduce to. *)
Lemma core_glue a T f B A' :
  ~ sat dvar a -> (forall C, ty_msize C < ty_msize (TGlue a T f B) -> core C) ->
  face A' = None -> teq (TGlue a T f B) A' -> core_at (TGlue a T f B) A'.
Proof.
  intros Ha IH EA' HA.
  assert (EA : face (TGlue a T f B) = None) by (apply face_glue_off, Ha).
  destruct A' as [| | | | a' T' f' B']; no_mixed HA.
  pose proof (face_none_glue _ _ _ _ EA') as Ha'.
  rewrite (teq_glue _ _ _ _ _ _ _ _ Ha Ha') in HA; destruct HA as (HB & Hc & HT).
  destruct (IH B ltac:(size_le) _ HB) as (E & S & Tr & [Ps Pt]).
  assert (IT : forall tau, sat dvar (csubst tau a) ->
    core_at (ty_dsubst tau T) (ty_dsubst tau T') /\
    core_at (equiv (ty_dsubst tau T) (ty_dsubst tau B)) (equiv (ty_dsubst tau T') (ty_dsubst tau B'))).
  { intros tau Ht; destruct (HT tau Ht) as (H1 & H2 & _).
    split; apply IH; first [size_le | assumption]. }
  assert (G := fun t t' => sty_glue a T f B t t' Ha).
  split; [| split; [| split]].
  - intros t t'; rewrite G, (sty_glue _ _ _ _ _ _ Ha').
    split; intros (u & u' & H1 & H2 & H3); exists u, u';
      (split; [exact H1 | split; [exact H2 | apply E, H3]]).
  - apply teq_glue; [exact Ha' | exact Ha |]; split; [exact S |].
    split; [intros tau; symmetry; apply Hc |]; intros tau Ht'.
    assert (Ht : sat dvar (csubst tau a)) by (apply Hc, Ht').
    destruct (HT tau Ht) as (_ & _ & H3).
    destruct (IT tau Ht) as [(_ & ST & _) (EE & SE & _ & [PEs _])].
    split; [exact ST | split; [exact SE |]].
    apply EE, PEs, H3.
  - apply trans_lift; intros A'' EA'' H; destruct A'' as [| | | | a'' T'' f'' B'']; no_mixed H.
    pose proof (face_none_glue _ _ _ _ EA'') as Ha''.
    rewrite (teq_glue _ _ _ _ _ _ _ _ Ha' Ha'') in H; destruct H as (HB' & Hc' & HT').
    apply teq_glue; [exact Ha | exact Ha'' |]; split; [apply Tr, HB' |].
    split; [intros tau; rewrite Hc; apply Hc' |]; intros tau Ht.
    assert (Ht' : sat dvar (csubst tau a')) by (apply Hc, Ht).
    destruct (HT tau Ht) as (_ & _ & H3); destruct (HT' tau Ht') as (H1' & H2' & H3').
    destruct (IT tau Ht) as [(_ & _ & TT & _) (EE & _ & TE & [_ PEt])].
    split; [exact (TT _ H1') | split; [exact (TE _ H2') |]].
    exact (PEt _ _ _ H3 (proj2 (EE _ _) H3')).
  - split.
    + intros t t'; rewrite !G; intros (u & u' & H1 & H2 & H3); exists u', u; auto.
    + intros t t' t''; rewrite !G; intros (u & u1 & H1 & H2 & H3) (u2 & u' & H1' & H2' & H3').
      rewrite (glue_red_unique _ _ _ H2 H1') in H3; exists u, u'; eauto.
Qed.

Theorem core_all A : core A.
Proof.
  induction A as [A IH] using ty_msize_ind.
  destruct (face A) as [[[T f] B] |] eqn:EA.
  { destruct (face_some _ _ _ _ EA) as (a & -> & Ha).
    apply core_face; [exact Ha | apply IH; size_le]. }
  intros A'; induction A' as [A' IH'] using ty_msize_ind; intros HA.
  destruct (face A') as [[[T' f'] B'] |] eqn:EA'.
  { destruct (face_some _ _ _ _ EA') as (a' & -> & Ha').
    apply (core_at_face _ _ _ _ _ Ha' HA), IH'; size_le. }
  destruct A as [| A B | A B | A a0 a1 | a T f B].
  - exact (core_bool _ EA' HA).
  - exact (core_pi _ _ _ IH EA' HA).
  - exact (core_sigma _ _ _ IH EA' HA).
  - exact (core_path _ _ _ _ IH EA' HA).
  - exact (core_glue _ _ _ _ _ (face_none_glue _ _ _ _ EA) IH EA' HA).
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

(** Symmetry at a Glue type off its cofibration. *)
Example sty_glue_true_sym : sty glue_bot glue_true (app (lam (var 0)) glue_true).
Proof.
  assert (H : teq glue_bot glue_bot) by (apply teq_glue; [apply sat_cbot.. |];
     split; [exact teq_bool | split; [reflexivity | intros tau Ht; destruct (sat_cbot Ht)]]).
  exact (sty_sym _ _ _ _ H sty_glue_true_beta).
Qed.
