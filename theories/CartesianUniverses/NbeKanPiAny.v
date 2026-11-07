(** The Kan predicate of C4's completeness model at a Π type, against every
    right side, given it at the domain and the family ([cpi_parts]) at the
    closure and at each instance at the identity stage ([ckan_at_pi_parts_any];
    C4's Norm, part (n4e8), docs/plans/c4-norm.md). The right side is Kan as its
    head along the line (NbeKanGlueOn.v's [ckan_at_head_r]). At a Π type it is
    [ckan_at_pi]. At a decoding it is NbeKanElNe.v's [ckan_at_el_any] with the
    sides swapped, each code read, at its head, being a Π type ([teq_pi_chead]).
    Another head relates to no Π type ([ckan_at_pi_off_l]). At parts that are
    decodings of codes related at [TU j] ([ckan_at_pi_any], part (n3d8h3c6a)),
    the parts are Kan against every right side by NbeKanLineEl.v's [ckan_at_el];
    the family's instance at a term is related at [TU j] up to [csb], by
    NbeKanInst.v's [csb_eval_inst].

    Source: Written here, after NbeKanGlueAny.v's [ckan_at_glue_any]; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeKanGlueAny.
From Loquat.CartesianUniverses Require Import NbeKanPi NbeKanInst NbeKanSb NbeKanElNe
  NbeKanLineEl NbeCanon NbeKanSelf SyntaxLaws
  NbeRegularRead.
Import ListNotations.

(** * Parts against every right side *)

(** What [ckan_at_pi] asks of a domain and a family, against every right
    side. *)
Definition cpi_parts (l : nat) (A B : ty) (rho : cenv) (delta : stage) : Prop :=
  (forall xi sigma z e, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma (dscons z delta)) e e ->
     forall s x A1 E1, cereg E1 ->
     ckan_at l (ty_dsubst (dup dshift) (ty_ren S A)) A1
       (cenv_shift s (ccons e (cenv_ren xi (cenv_shift sigma rho)))) E1
       (dscons x (dcomp s (dcomp sigma delta)))) /\
  (forall xi sigma z e, cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma (dscons z delta)) e e ->
     forall u,
     (forall s x,
        let E := cenv_shift s (ccons e (cenv_ren xi (cenv_shift sigma rho))) in
        let D := dscons x (dcomp s (dcomp sigma delta)) in
        cper (ty_ren S A) E D (ceval u E D) (ceval u E D)) ->
     forall B1 E1, cereg E1 ->
     ckan_at l (ty_subst (scons u (fun n => var (S n))) B) B1
       (ccons e (cenv_ren xi (cenv_shift sigma rho))) E1 (dcomp sigma delta)).

(** * Two Π types *)

Theorem ckan_at_pi_parts l A B A1 B1 rho rho' delta : cereg rho -> cereg rho' ->
  cpi_parts l A B rho delta -> ckan_at l (TPi A B) (TPi A1 B1) rho rho' delta.
Proof.
  intros G G' (KA & KB); apply (ckan_at_pi l); [exact G | exact G' | |];
    intros xi sigma z e e' He; destruct (cper_reg _ _ _ _ _ He) as (R & R');
    assert (GX : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G);
    assert (GX' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, G');
    pose proof (cper_refl _ _ _ _ _ GX He) as Hs.
  - intros s x; apply (KA xi sigma z e Hs); apply cereg_shift, cereg_ccons; assumption.
  - intros u0 u0' Hu; apply (KB xi sigma z e Hs); [| apply cereg_ccons; assumption].
    intros s x; exact (cper_refl _ _ _ _ _ (cereg_shift s _ (cereg_ccons _ _ R GX)) (Hu s x)).
Qed.

(** At parts that are decodings of codes related at [TU j]. *)
Lemma cpi_parts_el l j u w rho delta : cereg rho ->
  (forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c) ->
  (forall E1 D1 x a, kreach rho rho delta E1 E1 D1 -> cper (TEl u) E1 (dscons x D1) a a ->
     exists c, cper (TU j) rho delta (ceval w (ccons a E1) (dscons x D1)) c) ->
  cpi_parts l (TEl u) (TEl w) rho delta.
Proof.
  intros G UA UW; split; intros xi sigma z e He; destruct (cper_reg _ _ _ _ _ He) as (R & _);
    assert (GX : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  - intros s x A1 E1 GE; cbn [ty_ren ty_dsubst].
    apply (ckan_at_el l j); [apply cereg_shift, cereg_ccons; assumption | exact GE |].
    intros s2 x2.
    destruct (UA _ _ x2 (kreach_shift _ _ _ s2 _ _ _ (kreach_shift _ _ _ s _ _ _ (kreach_ren1 rho rho delta xi sigma))))
      as (c & Hc).
    exists c; apply (cper_univ_move j rho delta).
    refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ (cereg_shift _ _ (cereg_shift _ _ (cereg_ccons _ _ R GX)))) _ Hc).
    apply csim_eval; intros m; exists S, (dup dshift).
    split; [apply tm_dsubst_ren | split; [intros [| n]; reflexivity | intros k; apply vsim_refl]].
  - intros u0 Hu B1 E1 GE; cbn [ty_subst].
    assert (GC : cereg (ccons e (cenv_ren xi (cenv_shift sigma rho)))) by (apply cereg_ccons; assumption).
    apply (ckan_at_el l j); [exact GC | exact GE |].
    intros s x.
    pose proof (Hu s x) as Hs; cbn zeta in Hs.
    pose proof (cereg_shift s _ GC) as GS.
    pose proof (cper_refl _ _ _ _ _ GS Hs) as Ha.
    apply (proj1 (cper_ty_ren _ _ _ _ _ _ GS)) in Ha.
    destruct (UW _ _ x _ (kreach_shift _ _ _ s _ _ _ (kreach_ren1 rho rho delta xi sigma)) Ha) as (c & Hc).
    exists c; apply (cper_univ_move j rho delta).
    exact (cper_l_sb _ _ _ _ _ _ G (creg_eval _ _ _ GS) (csb_eval_inst S u0 w _ _ GS) Hc).
Qed.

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

(** A pair reached from a later stage of the line, at the identity stage,
    is reached from the line, at a stage equal to its own composed with
    the later stage. *)
Lemma reach_later rho delta sigma E1 D1 : kreach (cenv_shift sigma rho) (cenv_shift sigma rho) dvar E1 E1 D1 ->
  exists D2, kreach rho rho delta E1 E1 D2 /\ seq D2 (dcomp D1 (dcomp sigma delta)).
Proof.
  intros K; destruct (kreach_from_id _ _ (dcomp sigma delta) _ _ _ K) as (D2 & K2 & Q).
  exists D2; split; [exact (kreach_trans _ _ _ _ _ _ _ _ _ (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _)) K2) | exact Q].
Qed.

Section PiAny.

Variables (l : nat) (A B : ty) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (KP : cpi_parts l A B rho delta)
  (KI : forall sigma, cpi_parts l (ty_dsubst (dup (dcomp sigma delta)) A) (ty_dsubst (dup (dcomp sigma delta)) B)
     (cenv_shift sigma rho) dvar).

Lemma ckan_at_pi_el_r c : ckan_at l (TPi A B) (TEl c) rho rho' delta.
Proof.
  apply (ckan_at_sym _ _ _ _ _ _ G' G), (ckan_at_el_any _ _ _ _ _ _ G' G).
  intros r r1 r2 r3 c1 c2 t t' b b' P sigma A1 d1 Hc.
  pose proof (cereg_shift sigma _ G) as Gs.
  pose proof (cereg_shift sigma _ G') as Gs'.
  pose proof (cereg_shift dshift _ Gs') as Gg'.
  assert (GE : cereg (el_env c t b (cenv_shift sigma rho') (dcomp sigma delta) A1 d1)).
  { apply cereg_abs_env; [apply creg_eval, Gs' | apply creg_cvtube, creg_eval, Gg' |].
    apply cereg_code, creg_eval, Gg'. }
  destruct (ckan_prem_el_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hc) as (Hh & R & D2).
  destruct (teq_pi_chead _ _ _ _ _ _ _ _ _ _ Hh D2) as (A2 & B2 & ->).
  apply (ckan_at_sym _ _ _ _ _ _ Gs GE); cbn [ty_dsubst ty_abs].
  exact (ckan_at_pi_parts _ _ _ _ _ _ _ _ Gs GE (KI sigma)).
Qed.

Theorem ckan_at_pi_parts_any A' : ckan_at l (TPi A B) A' rho rho' delta.
Proof.
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh;
    try (apply ckan_at_pi_off_l; exact I).
  - exact (ckan_at_pi_parts _ _ _ _ _ _ _ _ G G' KP).
  - apply ckan_at_pi_off_l; exact (ty_head_line_off _ _ _ _ _ _ Eh).
  - apply ckan_at_pi_el_r.
Qed.

End PiAny.

(** At decodings of codes related at [TU j]: each instance's codes are read
    at a stage reached from the line. *)
Theorem ckan_at_pi_any l j u w rho rho' delta : cereg rho -> cereg rho' ->
  (forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c) ->
  (forall E1 D1 x a, kreach rho rho delta E1 E1 D1 -> cper (TEl u) E1 (dscons x D1) a a ->
     exists c, cper (TU j) rho delta (ceval w (ccons a E1) (dscons x D1)) c) ->
  forall A', ckan_at l (TPi (TEl u) (TEl w)) A' rho rho' delta.
Proof.
  intros G G' UA UW A'; apply ckan_at_pi_parts_any; [exact G | exact G' | exact (cpi_parts_el _ _ _ _ _ _ G UA UW) |].
  intros sigma; pose proof (cereg_shift sigma _ G) as Gs; cbn [ty_dsubst].
  apply (cpi_parts_el _ j _ _ _ _ Gs).
  - intros E1 D1 x K; destruct (reach_later rho delta _ _ _ K) as (D3 & K3 & Q).
    destruct (UA _ _ x K3) as (c0 & H0); exists c0; apply (cper_univ_move j rho delta).
    destruct (kreach_reg _ _ _ _ _ _ Gs Gs K) as (G1 & _).
    refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ G1) (csim_dsubst_at _ _ _ _) _).
    refine (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ G1) _ H0).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_point_dup_comp _ _ _ _ Q))).
  - intros E1 D1 x a K Ha; destruct (reach_later rho delta _ _ _ K) as (D3 & K3 & Q).
    destruct (kreach_reg _ _ _ _ _ _ Gs Gs K) as (G1 & _).
    destruct (cper_reg _ _ _ _ _ Ha) as (Ra & _).
    assert (Ha3 : cper (TEl u) E1 (dscons x D3) a a).
    { exact (proj1 (cper_ty_dsubst_seq (TEl u) (dup (dcomp sigma delta)) _ _ _ _ _ G1 (seq_point_dup_comp _ _ _ _ Q)) Ha). }
    destruct (UW _ _ x _ K3 Ha3) as (c0 & H0); exists c0; apply (cper_univ_move j rho delta).
    pose proof (cereg_ccons _ _ Ra G1) as G2.
    refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ G2) (csim_dsubst_at _ _ _ _) _).
    refine (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ G2) _ H0).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_point_dup_comp _ _ _ _ Q))).
Qed.

(** * Examples *)

(** A Π type of decodings of [bool]'s code is Kan against [bool], to which
    it is not related. *)
Example ckan_at_pi_bool_off l u w rho rho' delta : ckan_at l (TPi (TEl u) (TEl w)) TBool rho rho' delta.
Proof. apply ckan_at_pi_off_l; exact I. Qed.
