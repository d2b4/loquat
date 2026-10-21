(** The typing of the right sides of C1c's Kan equations of Σ and Π
    types: the premises and the type of filling and coercion; the
    premises of the two [com]s in [com_sigma] and of the [com] under
    [λa] in [com_pi], when the left side has the premises of a [com];
    and [com_sigma] and [com_pi] have the type of the left side.

    Source: Written here, for the equations of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 (filling, p. 442), §2.8
    (Σ, p. 445) and §2.9 (Π, p. 446), which state them with the typing
    of their left sides only. The paper says why the second component
    of [com_sigma] has its type (p. 445): the filler is [fst b] at [r],
    [fst t] on [α], and the first component at [r']; and why the base of
    the [com] in [com_pi] does (p. 446): at [r] the filler is the
    coercion of [a] to [r]. At [r'] it is [a] itself, so the body has
    the codomain at [a].

    System: CartesianPiSigma. Layer: syntactic metatheory.
    Dependencies: CartesianPiSigma.KanTyping, CartesianPiSigma.Injectivity,
    CartesianPiSigma.Functionality, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export KanTyping.
From Loquat.CartesianPiSigma Require Import Injectivity Functionality.
Import ListNotations.

(** * Filling and coercion *)

Lemma kan_ok_fill phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  kan_ok (cshift_ctx phi) (dshift_ctx Gamma) (ty_dsubst (dup dshift) A)
    (dshift_dim r) (dvar 0) (cshift a) (tm_dsubst (dup dshift) t) (tm_dshift b).
Proof. intros H; exact (kan_ok_dsubst dshift _ _ _ _ _ _ _ _ H). Qed.

Lemma ty_dsubst1_fill A : ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) A) = A.
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_comp; etransitivity; [| apply ty_dsubst_id];
    apply ty_dsubst_ext; intros [|n]; reflexivity.
Qed.

Lemma has_ty_fill phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) A.
Proof.
  intros H; pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_fill _ _ _ _ _ _ _ _ H)) as Hf.
  now rewrite ty_dsubst1_fill in Hf.
Qed.

Lemma fill_dsubst1 A r a t b s :
  tm_dsubst1 s (fill A r a t b) = com A r s a t b.
Proof.
  unfold fill, tm_dsubst1; cbn [tm_dsubst].
  change (tm_dsubst (dscons s dvar) (tm_dshift b)) with (tm_dsubst1 s (tm_dshift b)).
  rewrite tm_dsubst1_shift, csubst1_dshift_dim; unfold cshift; rewrite csubst_comp; cbn.
  f_equal; [rewrite ty_dsubst_comp | apply csubst_id | rewrite tm_dsubst_comp];
    try (etransitivity; [| first [apply ty_dsubst_id | apply tm_dsubst_id]];
         first [apply ty_dsubst_ext | apply tm_dsubst_ext]; intros [|n]; reflexivity).
Qed.

Lemma tm_dsubst1_fill_tube t : tm_dsubst1 (dvar 0) (tm_dsubst (dup dshift) t) = t.
Proof.
  unfold tm_dsubst1; rewrite tm_dsubst_comp; etransitivity; [| apply tm_dsubst_id];
    apply tm_dsubst_ext; intros [|n]; reflexivity.
Qed.

(** At [r] the filler is the base, and on [α] the tube. *)
Lemma fill_base phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  tm_eq phi Gamma (tm_dsubst1 r (fill A r a t b)) b (ty_dsubst1 r A).
Proof.
  intros H; rewrite fill_dsubst1.
  apply E_com_refl; [exact (has_ty_kan phi Gamma A r r a t b H) | apply Entailment.E_refl].
Qed.

Lemma fill_tube phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (fill A r a t b) t A.
Proof.
  intros H; assert (Hf : has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma)
    (fill A r a t b) (ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) A)))
    by (rewrite ty_dsubst1_fill; apply has_ty_cof_weaken, (has_ty_fill _ _ _ _ _ _ _ _ H)).
  pose proof (E_com_tube _ _ _ _ _ _ _ _ Hf (E_hyp _ _ (in_eq _ _))) as He.
  rewrite tm_dsubst1_fill_tube, ty_dsubst1_fill in He; exact He.
Qed.

Lemma kan_ok_coe phi Gamma A r r' b :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> has_ty phi Gamma b (ty_dsubst1 r A) ->
  kan_ok phi Gamma A r r' cbot abort b.
Proof.
  intros HA Hb; repeat split; [exact HA | | exact Hb |].
  - apply T_abort; [apply E_hyp; now left |].
    apply (proj1 (proj2 judg_cof_le) _ _ _ HA); apply cof_le_incl; intros c Hc; now right.
  - apply E_sym, E_absurd; [apply E_hyp; now left | now apply has_ty_cof_weaken].
Qed.

Lemma has_ty_coe phi Gamma A r r' b :
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> has_ty phi Gamma b (ty_dsubst1 r A) ->
  has_ty phi Gamma (coe A r r' b) (ty_dsubst1 r' A).
Proof. intros HA Hb; exact (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_coe _ _ _ _ r' _ HA Hb)). Qed.

(** * Σ types *)

Lemma ty_dsubst1_subst1 s u C :
  ty_dsubst1 s (ty_subst1 u C) = ty_subst1 (tm_dsubst1 s u) (ty_dsubst1 s C).
Proof. apply ty_dsubst_subst1. Qed.

Lemma kan_ok_sigma_fst phi Gamma A B r r' a t b :
  kan_ok phi Gamma (TSigma A B) r r' a t b -> kan_ok phi Gamma A r r' a (fst t) (fst b).
Proof.
  intros (HS & Ht & Hb & Htb); apply wf_sigma_inv in HS as [HA HB].
  unfold ty_dsubst1 in *; cbn [ty_dsubst] in Hb, Htb.
  repeat split; [exact HA | eapply T_fst, Ht | eapply T_fst, Hb | eapply E_fst, Htb].
Qed.

Theorem kan_ok_sigma_snd phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  kan_ok phi Gamma (ty_subst1 (fill A r a (fst t) (fst b)) B) r r' a (snd t) (snd b).
Proof.
  intros HG H; pose proof (kan_ok_sigma_fst _ _ _ _ _ _ _ _ _ H) as H1.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ H1) as HF.
  pose proof (fill_tube _ _ _ _ _ _ _ _ H1) as HFt.
  pose proof (fill_base _ _ _ _ _ _ _ _ H1) as HFb.
  set (F := fill A r a (fst t) (fst b)) in *.
  pose proof (wf_ctx_dshift _ _ HG) as HG'.
  destruct H as (HS & Ht & Hb & Htb); pose proof (wf_ty_dsubst1 _ _ _ r HS) as HSr.
  apply wf_sigma_inv in HS as [HA HB].
  unfold ty_dsubst1 in HSr, Hb, Htb |- *; cbn [ty_dsubst] in HSr, Hb, Htb.
  apply wf_sigma_inv in HSr as [HAr HBr].
  unfold kan_ok, ty_dsubst1; rewrite ty_dsubst_subst1.
  fold (tm_dsubst1 r F); unfold ty_dsubst1 in HFb.
  repeat split.
  - exact (wf_ty_subst1 _ _ _ _ _ HG' HB HF).
  - (* On [α] the filler is [fst t]. *)
    eapply T_conv; [eapply T_snd, Ht |].
    apply ty_eq_subst1_arg with A;
      [now apply wf_ctx_cof_weaken | now apply wf_ty_cof_cons | eapply T_fst, Ht
      | now apply E_sym].
  - (* At [r] the filler is [fst b]. *)
    eapply T_conv; [eapply T_snd, Hb |].
    apply ty_eq_subst1_arg with (ty_dsubst (dscons r dvar) A);
      [exact HG | exact HBr | eapply T_fst, Hb | now apply E_sym].
  - eapply E_conv; [eapply E_snd, Htb |].
    apply ty_eq_subst1_arg with (ty_dsubst (dscons r dvar) A);
      [now apply wf_ctx_cof_weaken | now apply wf_ty_cof_cons | |].
    + exact (has_ty_dsubst1 (a :: phi) _ _ _ r (T_fst _ _ _ _ _ Ht)).
    + eapply E_trans; [eapply E_fst, Htb |].
      apply E_sym; apply (tm_eq_cof_le _ _ _ _ _ _ HFb); intros c Hc; apply E_hyp; now right.
Qed.

(** At [r'] the filler is the first component, so the second
    component has the type of the left side's second projection. *)
Theorem has_ty_com_sigma phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TSigma A B) r r' a t b ->
  has_ty phi Gamma (com_sigma A B r r' a t b) (ty_dsubst1 r' (TSigma A B)).
Proof.
  intros HG H.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_sigma_fst _ _ _ _ _ _ _ _ _ H)) as H1.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (kan_ok_sigma_snd _ _ _ _ _ _ _ _ _ HG H)) as H2.
  rewrite ty_dsubst1_subst1, fill_dsubst1 in H2.
  destruct H as (HS & _); pose proof (wf_ty_dsubst1 _ _ _ r' HS) as HSr.
  unfold ty_dsubst1 in HSr, H1 |- *; cbn [ty_dsubst] in HSr |- *.
  apply wf_sigma_inv in HSr as [HAr HBr].
  unfold com_sigma; apply T_pair; assumption.
Qed.

(** * Π types *)

Lemma ty_subst_scons_shift u B :
  ty_subst (scons u (fun n => var (S n))) B = ty_subst1 u (ty_ren (up_ren S) B).
Proof. unfold ty_subst1; rewrite ty_subst_ren; apply ty_subst_ext; now intros [|n]. Qed.

(** The argument [a] under [λa], coerced from [r'] along the domain. *)
Lemma kan_ok_pi_arg phi Gamma A B r r' r'' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  kan_ok phi (ty_dsubst1 r' A :: Gamma) (ty_ren S A) r' r'' cbot abort (var 0).
Proof.
  intros HG (HP & _); pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  apply wf_pi_inv in HP as [HA _].
  unfold ty_dsubst1 in HPr; cbn [ty_dsubst] in HPr; apply wf_pi_inv in HPr as [HAr _].
  fold (ty_dsubst1 r' A) in HAr; pose proof (C_cons _ _ _ HG HAr) as HG1.
  apply kan_ok_coe.
  - apply wf_ty_weaken; [exact HA | exact (wf_ctx_dshift _ _ HG1)].
  - rewrite <- ty_ren_dsubst1; apply T_var; [exact HG1 | constructor].
Qed.

(** The [com] under [λa]: its line is [B] at the filler of the
    coercion of [a] from [r']. *)
Theorem kan_ok_pi_body phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  let F := fill (ty_ren S A) r' cbot abort (var 0) in
  kan_ok phi (ty_dsubst1 r' A :: Gamma) (ty_subst (scons F (fun n => var (S n))) B) r r' a
    (app (tm_ren S t) F) (app (tm_ren S b) (coe (ty_ren S A) r' r (var 0))).
Proof.
  intros HG H F; pose proof (kan_ok_pi_arg _ _ _ _ _ _ r' _ _ _ HG H) as HK.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ HK) as HF; fold F in HF.
  pose proof (has_ty_coe _ _ _ r' r _ (proj1 HK) (proj1 (proj2 (proj2 HK)))) as HC.
  rewrite <- ty_ren_dsubst1 in HC; rewrite ty_subst_scons_shift.
  destruct H as (HP & Ht & Hb & Htb); pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  apply wf_pi_inv in HP as [HA HB].
  unfold ty_dsubst1 in HPr, Hb, Htb; cbn [ty_dsubst] in HPr, Hb, Htb.
  apply wf_pi_inv in HPr as [HAr _]; fold (ty_dsubst1 r' A) in HAr.
  pose proof (C_cons _ _ _ HG HAr) as HG1; pose proof (wf_ctx_dshift _ _ HG1) as HG1'.
  assert (HB' : wf_ty (cshift_ctx phi) (ty_ren S A :: dshift_ctx (ty_dsubst1 r' A :: Gamma))
                  (ty_ren (up_ren S) B)).
  { apply (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ A (ren_ok_shift _ _))); [| exact HB].
    apply C_cons; [exact HG1' | exact (proj1 HK)]. }
  unfold kan_ok; repeat split.
  - exact (wf_ty_subst1 _ _ _ _ _ HG1' HB' HF).
  - eapply T_app; [| apply has_ty_cof_weaken, HF].
    exact (has_ty_weaken _ _ _ _ _ Ht (wf_ctx_cof_weaken _ _ _ HG1')).
  - (* At [r] the filler is the coercion of [a] to [r]. *)
    rewrite ty_dsubst1_subst1, <- ty_ren_dsubst1; unfold F; rewrite fill_dsubst1.
    change (com (ty_ren S A) r' r cbot abort (var 0)) with (coe (ty_ren S A) r' r (var 0)).
    eapply T_app; [exact (has_ty_weaken _ _ _ _ _ Hb HG1) | exact HC].
  - rewrite ty_dsubst1_subst1, <- ty_ren_dsubst1.
    unfold tm_dsubst1 at 1; cbn [tm_dsubst]; rewrite tm_dsubst_ren.
    fold (tm_dsubst1 r t) (tm_dsubst1 r F); unfold F; rewrite fill_dsubst1.
    change (com (ty_ren S A) r' r cbot abort (var 0)) with (coe (ty_ren S A) r' r (var 0)).
    eapply E_app; [| apply E_refl, has_ty_cof_weaken, HC].
    exact (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_shift _ _) (wf_ctx_cof_weaken _ _ _ HG1) Htb).
Qed.

(** At [r'] the filler is [a] itself, so the body has the codomain at
    [a]. *)
Theorem has_ty_com_pi phi Gamma A B r r' a t b :
  wf_ctx phi Gamma -> kan_ok phi Gamma (TPi A B) r r' a t b ->
  has_ty phi Gamma (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B)).
Proof.
  intros HG H.
  pose proof (has_ty_kan _ _ _ _ r' _ _ _ (kan_ok_pi_body _ _ _ _ _ _ _ _ _ HG H)) as Hbody.
  pose proof (has_ty_kan _ _ _ _ r' _ _ _ (kan_ok_pi_arg _ _ _ _ _ _ r' _ _ _ HG H)) as Hid.
  pose proof (E_com_refl _ _ _ _ _ _ _ _ Hid (Entailment.E_refl _ _)) as HE.
  rewrite <- ty_ren_dsubst1 in Hid, HE.
  rewrite ty_subst_scons_shift, ty_dsubst1_subst1, <- ty_ren_dsubst1, fill_dsubst1 in Hbody.
  destruct H as (HP & _); pose proof (wf_ty_dsubst1 _ _ _ r' HP) as HPr.
  unfold ty_dsubst1 in HPr; cbn [ty_dsubst] in HPr; apply wf_pi_inv in HPr as [HAr HBr].
  fold (ty_dsubst1 r' A) (ty_dsubst1 r' B) in HAr, HBr; pose proof (C_cons _ _ _ HG HAr) as HG1.
  unfold com_pi; cbv zeta; rewrite ty_subst_scons_shift; unfold ty_dsubst1; cbn [ty_dsubst].
  fold (ty_dsubst1 r' A) (ty_dsubst1 r' B).
  apply T_lam; [exact HAr |]; eapply T_conv; [exact Hbody |].
  eapply TE_trans;
    [eapply ty_eq_subst1_arg with (u' := var 0); [exact HG1 | | exact Hid | exact HE] |].
  - apply (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ _ (ren_ok_shift _ _))); [| exact HBr].
    apply C_cons; [exact HG1 | exact (wf_ty_weaken _ _ _ _ HAr HG1)].
  - rewrite ty_subst1_var0_shift; apply TE_refl, HBr.
Qed.
