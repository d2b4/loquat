(** The Kan predicate of C4's completeness model at a Π type of decodings
    of codes related at [TU j], against every right side (C4's Norm, part
    (n3d8h3c6a), docs/plans/c4-norm.md). The right side is Kan as its head
    along the line (NbeKanGlueOn.v's [ckan_at_head_r]). At a Π type it
    is [ckan_at_pi], whose parts are decodings, Kan against every right
    side by NbeKanLineEl.v's [ckan_at_el]; the family's instance at a term
    is related at [TU j] up to [csb], by NbeKanInst.v's [csb_eval_inst]. At a
    decoding it is NbeKanElNe.v's [ckan_at_el_any] with the sides swapped,
    each code read, at its head, being a Π type ([teq_pi_chead]). Another
    head relates to no Π type ([ckan_at_pi_off_l]).

    Source: Written here, after NbeKanGlueAny.v's [ckan_at_glue_any]; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanGlueAny, CartesianUniverses.NbeKanPi,
    CartesianUniverses.NbeKanInst, CartesianUniverses.NbeKanSb,
    CartesianUniverses.NbeReach, CartesianUniverses.NbeKanGlueOn,
    CartesianUniverses.NbeKanElNe, CartesianUniverses.NbeKanLineEl,
    CartesianUniverses.NbeKanLeftSubst, CartesianUniverses.NbeCanon,
    CartesianUniverses.NbeElPrem, CartesianUniverses.NbeKanSelf,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeKanFill,
    CartesianUniverses.SyntaxLaws,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions Stages.
From Loquat.CartesianUniverses Require Export NbeKanGlueAny.
From Loquat.CartesianUniverses Require Import NbeKanPi NbeKanInst NbeKanSb NbeReach NbeKanGlueOn NbeKanElNe
  NbeKanLineEl NbeKanLeftSubst NbeCanon NbeElPrem NbeKanSelf NbeSubstWk NbeKanFill SyntaxLaws.
Import ListNotations.

(** * Two Π types *)

Section PiPi.

Variables (l j : nat) (u w : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho)
  (UA : forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c)
  (UW : forall E1 D1 x a, kreach rho rho delta E1 E1 D1 -> cper (TEl u) E1 (dscons x D1) a a ->
     exists c, cper (TU j) rho delta (ceval w (ccons a E1) (dscons x D1)) c).

Theorem ckan_at_pi_pi A1 B1 rho' : cereg rho' -> ckan_at l (TPi (TEl u) (TEl w)) (TPi A1 B1) rho rho' delta.
Proof.
  intros G'; apply (ckan_at_pi l); [exact G | exact G' | |];
    intros xi sigma z e e' He; destruct (cper_reg _ _ _ _ _ He) as (R & R');
    assert (GX : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G);
    assert (GX' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, G').
  - intros s x; cbn [ty_ren ty_dsubst].
    apply (ckan_at_el l j); [apply cereg_shift, cereg_ccons; assumption | apply cereg_shift, cereg_ccons; assumption |].
    intros s2 x2.
    destruct (UA _ _ x2 (kreach_shift _ _ _ s2 _ _ _ (kreach_shift _ _ _ s _ _ _ (kreach_ren1 rho rho delta xi sigma))))
      as (c & Hc).
    exists c; apply (cper_univ_move j rho delta).
    refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ (cereg_shift _ _ (cereg_shift _ _ (cereg_ccons _ _ R GX)))) _ Hc).
    apply csim_eval; intros m; exists S, (dup dshift).
    split; [apply tm_dsubst_ren | split; [intros [| n]; reflexivity | intros k; apply vsim_refl]].
  - intros u0 u0' Hu; cbn [ty_subst].
    assert (GE : cereg (ccons e (cenv_ren xi (cenv_shift sigma rho)))) by (apply cereg_ccons; assumption).
    apply (ckan_at_el l j); [exact GE | apply cereg_ccons; assumption |].
    intros s x.
    pose proof (Hu s x) as Hs; cbn zeta in Hs.
    pose proof (cereg_shift s _ GE) as GS.
    pose proof (cper_refl _ _ _ _ _ GS Hs) as Ha.
    apply (proj1 (cper_ty_ren _ _ _ _ _ _ GS)) in Ha.
    destruct (UW _ _ x _ (kreach_shift _ _ _ s _ _ _ (kreach_ren1 rho rho delta xi sigma)) Ha) as (c & Hc).
    exists c; apply (cper_univ_move j rho delta).
    exact (cper_l_sb _ _ _ _ _ _ G (creg_eval _ _ _ GS) (csb_eval_inst S u0 w _ _ GS) Hc).
Qed.

End PiPi.

(** * Another head *)

Lemma ckan_at_pi_off_l l A' A B rho rho' delta :
  match A' with
  | TPi _ _ | TEl _ => False
  | TGlue c _ _ _ => decide [] (csubst delta (call c)) = false
  | _ => True
  end ->
  ckan_at l (TPi A B) A' rho rho' delta.
Proof.
  intros HA0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  destruct (HA dshift (dvar 0)) as (R & D).
  destruct A'; try contradiction; try (rewrite decide_call_generic in HA0); inversion D; subst; congruence.
Qed.

(** * Reaching from the identity stage *)

(** A pair reached from the identity stage is reached from every stage,
    at that stage composed. *)
Lemma kreach_from_id E E' D' E1 E1' D1 : kreach E E' dvar E1 E1' D1 ->
  exists D2, kreach E E' D' E1 E1' D2 /\ seq D2 (dcomp D1 D').
Proof.
  intros K; induction K as [| xi sigma E1 E1' D1 _ (D2 & K2 & Q) | s E1 E1' D1 _ (D2 & K2 & Q)].
  - exists D'; split; [apply kreach_refl | exact (seq_sym _ _ (dcomp_id_l _))].
  - exists (dcomp sigma D2); split; [apply kreach_ren, K2 |].
    exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Q) (seq_sym _ _ (dcomp_assoc _ _ _))).
  - exists (dcomp s D2); split; [apply kreach_shift, K2 |].
    exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Q) (seq_sym _ _ (dcomp_assoc _ _ _))).
Qed.

Lemma seq_point_dup_comp x D1 D2 D : seq D2 (dcomp D1 D) -> seq (dcomp (dscons x D1) (dup D)) (dscons x D2).
Proof.
  intros Q [| n]; [reflexivity |]; unfold dcomp, dup; cbn.
  rewrite <- !dsubst_dcomp; exact (eq_sym (Q n)).
Qed.

(** * Against every right side *)

Section PiAny.

Variables (l j : nat) (u w : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (UA : forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c)
  (UW : forall E1 D1 x a, kreach rho rho delta E1 E1 D1 -> cper (TEl u) E1 (dscons x D1) a a ->
     exists c, cper (TU j) rho delta (ceval w (ccons a E1) (dscons x D1)) c).

(** A pair reached from a later stage of the line, at the identity stage,
    is reached from the line, at a stage equal to its own composed with
    the later stage. *)
Lemma reach_later sigma E1 D1 : kreach (cenv_shift sigma rho) (cenv_shift sigma rho) dvar E1 E1 D1 ->
  exists D2, kreach rho rho delta E1 E1 D2 /\ seq D2 (dcomp D1 (dcomp sigma delta)).
Proof.
  intros K; destruct (kreach_from_id _ _ (dcomp sigma delta) _ _ _ K) as (D2 & K2 & Q).
  exists D2; split; [exact (kreach_trans _ _ _ _ _ _ _ _ _ (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)) K2) | exact Q].
Qed.

Lemma ckan_at_pi_el_r c : ckan_at l (TPi (TEl u) (TEl w)) (TEl c) rho rho' delta.
Proof.
  apply (ckan_at_sym _ _ _ _ _ _ G' G), (ckan_at_el_any _ _ _ _ _ _ G' G).
  intros r r1 r2 r3 c1 c2 t t' b b' P sigma A1 d1 Hc.
  set (D := dcomp sigma delta) in *.
  pose proof (cereg_shift sigma _ G) as Gs.
  pose proof (cereg_shift sigma _ G') as Gs'.
  pose proof (cereg_shift dshift _ Gs') as Gg'.
  assert (GE : cereg (el_env c t b (cenv_shift sigma rho') D A1 d1)).
  { apply cereg_abs_env; [apply creg_eval, Gs' | apply creg_cvtube, creg_eval, Gg' |].
    apply cereg_code, creg_eval, Gg'. }
  destruct (ckan_prem_el_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hc) as (Hh & R & D2).
  destruct (teq_pi_chead _ _ _ _ _ _ _ _ _ _ Hh D2) as (A2 & B2 & ->).
  apply (ckan_at_sym _ _ _ _ _ _ Gs GE); cbn [ty_dsubst ty_abs].
  apply (ckan_at_pi_pi l j _ _ _ _ Gs); [| | exact GE].
  - intros E1 D1 x K; destruct (reach_later _ _ _ K) as (D3 & K3 & Q).
    destruct (UA _ _ x K3) as (c0 & H0); exists c0; apply (cper_univ_move j rho delta).
    destruct (kreach_reg _ _ _ _ _ _ Gs Gs K) as (G1 & _).
    refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ G1) (csim_dsubst_at _ _ _ _) _).
    refine (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ G1) _ H0).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_point_dup_comp _ _ _ _ Q))).
  - intros E1 D1 x a K Ha; destruct (reach_later _ _ _ K) as (D3 & K3 & Q).
    destruct (kreach_reg _ _ _ _ _ _ Gs Gs K) as (G1 & _).
    destruct (cper_reg _ _ _ _ _ Ha) as (Ra & _).
    assert (Ha3 : cper (TEl u) E1 (dscons x D3) a a).
    { exact (proj1 (cper_ty_dsubst_seq (TEl u) (dup D) _ _ _ _ _ G1 (seq_point_dup_comp _ _ _ _ Q)) Ha). }
    destruct (UW _ _ x _ K3 Ha3) as (c0 & H0); exists c0; apply (cper_univ_move j rho delta).
    pose proof (cereg_ccons _ _ Ra G1) as G2.
    refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ G2) (csim_dsubst_at _ _ _ _) _).
    refine (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ G2) _ H0).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_point_dup_comp _ _ _ _ Q))).
Qed.

Theorem ckan_at_pi_any A' : ckan_at l (TPi (TEl u) (TEl w)) A' rho rho' delta.
Proof.
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh;
    try (apply ckan_at_pi_off_l; exact I).
  - exact (ckan_at_pi_pi l j _ _ _ _ G UA UW _ _ _ G').
  - apply ckan_at_pi_off_l; exact (ty_head_line_off _ _ _ _ _ _ Eh).
  - apply ckan_at_pi_el_r.
Qed.

End PiAny.

(** * Examples *)

(** A Π type of decodings of [bool]'s code is Kan against [bool], to which
    it is not related. *)
Example ckan_at_pi_bool_off l u w rho rho' delta : ckan_at l (TPi (TEl u) (TEl w)) TBool rho rho' delta.
Proof. apply ckan_at_pi_off_l; exact I. Qed.
