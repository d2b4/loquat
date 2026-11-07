(** The Kan predicate of C4's completeness model at a Σ type, against every
    right side, given it at the parts ([csigma_parts]) at the closure and at
    each instance at the identity stage ([ckan_at_sigma_parts_any]; C4's Norm,
    part (n4e8), docs/plans/c4-norm.md). The right side is Kan as its head along
    the line (NbeKanGlueOn.v's [ckan_at_head_r]). At a Σ type it is
    [ckan_at_sigma]. At a decoding it is NbeKanElNe.v's [ckan_at_el_any] with the
    sides swapped, each code read, at its head, being a Σ type
    ([teq_sigma_chead]). Another head relates to no Σ type
    ([ckan_at_sigma_off_l]). At parts that are decodings of codes related at
    [TU j] ([ckan_at_sigma_any], part (n3d8h3c6b)), the parts are Kan against
    every right side by NbeKanLineEl.v's [ckan_at_el]; the family's instance at a
    term is related at [TU j] up to [csb], by NbeKanInst.v's [csb_eval_inst].

    Source: Written here, after NbeKanPiAny.v's [ckan_at_pi_any]; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeKanPiAny.
From Loquat.CartesianUniverses Require Import NbeKanSigma NbeKanInst NbeKanSb NbeKanElNe
  NbeKanLineEl NbeCanon NbeKanSelf
  NbeRegularRead.
Import ListNotations.

(** * Parts against every right side *)

(** What [ckan_at_sigma] asks of a first part and a family, against every
    right side. *)
Definition csigma_parts (l : nat) (A B : ty) (rho : cenv) (delta : stage) : Prop :=
  (forall A1 E1, cereg E1 -> ckan_at l A A1 rho E1 delta) /\
  (forall sigma y A1 E1, cereg E1 ->
     ckan_at l (ty_dsubst (dup dshift) A) A1 (cenv_shift sigma rho) E1 (dscons y (dcomp sigma delta))) /\
  (forall u, (forall sigma x,
       cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
         (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))
         (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta)))) ->
     forall B1 E1, cereg E1 -> ckan_at l (ty_subst1 u B) B1 rho E1 delta).

(** * Two Σ types *)

Theorem ckan_at_sigma_parts l A B A1 B1 rho rho' delta : cereg rho -> cereg rho' ->
  csigma_parts l A B rho delta -> ckan_at l (TSigma A B) (TSigma A1 B1) rho rho' delta.
Proof.
  intros G G' (K1 & Kf & K2); apply (ckan_at_sigma l); [exact G | exact G' | exact (K1 _ _ G') | |].
  - intros sigma y; apply Kf, cereg_shift, G'.
  - intros u0 u0' Hu; apply (K2 u0); [| exact G'].
    intros s x; exact (cper_refl _ _ _ _ _ (cereg_shift s _ G) (Hu s x)).
Qed.

(** At parts that are decodings of codes related at [TU j]. *)
Lemma csigma_parts_el l j u w rho delta : cereg rho ->
  (forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c) ->
  (forall E1 D1 x a, kreach rho rho delta E1 E1 D1 -> cper (TEl u) E1 (dscons x D1) a a ->
     exists c, cper (TU j) rho delta (ceval w (ccons a E1) (dscons x D1)) c) ->
  csigma_parts l (TEl u) (TEl w) rho delta.
Proof.
  intros G UA UW; split; [| split].
  - intros A1 E1 GE; apply (ckan_at_el l j); [exact G | exact GE |]; intros sigma x.
    destruct (UA _ _ x (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _))) as (c & Hc).
    exists c; exact (cper_univ_move j _ _ _ _ _ _ Hc).
  - intros sigma y A1 E1 GE; cbn [ty_dsubst].
    apply (ckan_at_el l j); [apply cereg_shift, G | exact GE |]; intros s x.
    pose proof (cereg_shift s _ (cereg_shift sigma _ G)) as GS.
    destruct (UA _ _ x (kreach_shift _ _ _ s _ _ _ (kreach_shift _ _ _ sigma _ _ _ (kreach_refl _ _ _))))
      as (c & Hc).
    exists c; apply (cper_univ_move j rho delta).
    refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ GS) (csim_dsubst_at _ _ _ _) _).
    refine (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ GS) _ Hc).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ (seq_point_dup_comp _ _ _ _ (fun _ => eq_refl)))).
  - intros u0 Hu B1 E1 GE; cbn [ty_subst1 ty_subst].
    apply (ckan_at_el l j); [exact G | exact GE |]; intros s x.
    pose proof (cereg_shift s _ G) as GS.
    pose proof (cper_refl _ _ _ _ _ GS (Hu s x)) as Ha.
    destruct (UW _ _ x _ (kreach_shift _ _ _ s _ _ _ (kreach_refl _ _ _)) Ha) as (c & Hc).
    exists c; apply (cper_univ_move j rho delta).
    exact (cper_l_sb _ _ _ _ _ _ G (creg_eval _ _ _ GS) (csb_eval_inst (fun n => n) u0 w _ _ GS) Hc).
Qed.

(** * Another head *)

Lemma ckan_at_sigma_off_l l A' A B rho rho' delta :
  match A' with
  | TSigma _ _ | TEl _ => False
  | TGlue c _ _ _ => decide [] (csubst delta (call c)) = false
  | _ => True
  end ->
  ckan_at l (TSigma A B) A' rho rho' delta.
Proof.
  intros HA0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  destruct (HA dshift (dvar 0)) as (R & D).
  destruct A'; try contradiction; try (rewrite decide_call_generic in HA0); inversion D; subst; congruence.
Qed.

(** * Against every right side *)

Section SigmaAny.

Variables (l : nat) (A B : ty) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (KP : csigma_parts l A B rho delta)
  (KI : forall sigma, csigma_parts l (ty_dsubst (dup (dcomp sigma delta)) A) (ty_dsubst (dup (dcomp sigma delta)) B)
     (cenv_shift sigma rho) dvar).

Lemma ckan_at_sigma_el_r c : ckan_at l (TSigma A B) (TEl c) rho rho' delta.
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
  destruct (teq_sigma_chead _ _ _ _ _ _ _ _ _ _ Hh D2) as (A2 & B2 & ->).
  apply (ckan_at_sym _ _ _ _ _ _ Gs GE); cbn [ty_dsubst ty_abs].
  exact (ckan_at_sigma_parts _ _ _ _ _ _ _ _ Gs GE (KI sigma)).
Qed.

Theorem ckan_at_sigma_parts_any A' : ckan_at l (TSigma A B) A' rho rho' delta.
Proof.
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh;
    try (apply ckan_at_sigma_off_l; exact I).
  - exact (ckan_at_sigma_parts _ _ _ _ _ _ _ _ G G' KP).
  - apply ckan_at_sigma_off_l; exact (ty_head_line_off _ _ _ _ _ _ Eh).
  - apply ckan_at_sigma_el_r.
Qed.

End SigmaAny.

(** At decodings of codes related at [TU j]: each instance's codes are read
    at a stage reached from the line. *)
Theorem ckan_at_sigma_any l j u w rho rho' delta : cereg rho -> cereg rho' ->
  (forall E1 D1 x, kreach rho rho delta E1 E1 D1 ->
     exists c, cper (TU j) rho delta (ceval u E1 (dscons x D1)) c) ->
  (forall E1 D1 x a, kreach rho rho delta E1 E1 D1 -> cper (TEl u) E1 (dscons x D1) a a ->
     exists c, cper (TU j) rho delta (ceval w (ccons a E1) (dscons x D1)) c) ->
  forall A', ckan_at l (TSigma (TEl u) (TEl w)) A' rho rho' delta.
Proof.
  intros G G' UA UW A'; apply ckan_at_sigma_parts_any; [exact G | exact G' | exact (csigma_parts_el _ _ _ _ _ _ G UA UW) |].
  intros sigma; pose proof (cereg_shift sigma _ G) as Gs; cbn [ty_dsubst].
  apply (csigma_parts_el _ j _ _ _ _ Gs).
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

(** A Σ type of decodings of [bool]'s code is Kan against [bool], to which
    it is not related. *)
Example ckan_at_sigma_bool_off l u w rho rho' delta : ckan_at l (TSigma (TEl u) (TEl w)) TBool rho rho' delta.
Proof. apply ckan_at_sigma_off_l; exact I. Qed.
