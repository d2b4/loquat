(** The semantic rule of the lift of a code: a term glued at a universe has
    its lift glued at the universe above. Unlike a code former's, a lift's
    value may be neutral at an instance, so this does not go through
    [gsem_code]; its reading is the [nflift] of the term's (NbeSemClift.v,
    NfOfLift.v), its decoding is glued at the lift of the term's code, whose
    relation is the code's by [teq_lift], so that the glued types agree
    ([glu_agree]), and its neutrals are those of the term, lifted. Part
    (n4d8e) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here. C3 (CartesianCircle) has no universes, and
    C4-SNe (CartesianUniverses_SNe) no lifts.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingUniv,
    CartesianUniverses.GluingAgreeFamily, CartesianUniverses.GluingConv,
    CartesianUniverses.GluingLevels, CartesianUniverses.GluingTeq,
    CartesianUniverses.NbeLiftReadings, CartesianUniverses.NbePerLift,
    CartesianUniverses.NbePerLevels, CartesianUniverses.NbeDecode,
    CartesianUniverses.NbeGlueCodes,
    CartesianUniverses.NbeSemClift, CartesianUniverses.NbeUrbCodes,
    CartesianUniverses.NfOfLift, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianUniverses Require Export GluingUniv.
From Loquat.CartesianUniverses Require Import GluingAgreeFamily GluingConv GluingLevels GluingTeq
  NbeDecode NbeGlueCodes NbeLiftReadings NbePerLevels NbePerLift NbeSemClift NbeUrbCodes NfOfLift.
Import ListNotations.

(** A term's reading at a universe, lifted, is its lift's. *)
Lemma urb_clift_at l t rho delta x : cereg rho -> urb l (ceval t rho delta) x ->
  urb (S l) (ceval (clift t) rho delta) (nflift x).
Proof.
  intros G H.
  pose proof (creg_eval t _ delta G) as Rc; pose proof (creg_eval (clift t) _ delta G) as Rl.
  refine (urb_eq _ _ _ _ (creg_mono _ Rl) (comp_eq_trans _ _ _ (comp_eq_ren_id _) (comp_eq_shift_dvar _ Rl))
    (urb_clift l t rho delta (fun n => n) dvar x G _)).
  refine (urb_eq _ _ _ _ (cmono_ren _ _ (cmono_shift _ _ (creg_mono _ Rc))) _ H).
  exact (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_ren_id _) (comp_eq_shift_dvar _ Rc))).
Qed.

(** The decoding of a lift, at the lift of a code of the term: glued as the
    decoding of the term is, the two relations agreeing by [teq_lift]. *)
Lemma gcode_lift_el l k c cl A d A' d' Delta u :
  urel l (teq l) c c -> ccode c dvar A d -> cenv_cof (ccode_env cl dvar) (ccode_env c dvar) -> seq d' d ->
  A' = ty_lift A -> creg c -> creg cl -> ccode cl dvar A' d' ->
  l < k -> gels k l A (ccode_env c dvar) d Delta (TEl u) ->
  has_ty [] Delta u (TU l) ->
  gels (S (S l)) (S l) A' (ccode_env cl dvar) d' Delta (TEl (clift u)).
Proof.
  intros [(_ & _ & U) _] K Hcof Sd -> Rc Rl Kl Hk Hg Hu.
  destruct (proj1 (gels_lt _ _ Hk _ _ _ _ _) Hg) as (P0 & E0 & D0 & Hp0).
  apply gels_lt; [lia |].
  assert (Ge : cereg (ccode_env c dvar)) by exact (cereg_code _ _ Rc).
  assert (Ge' : cereg (ccode_env cl dvar)) by exact (cereg_code _ _ Rl).
  destruct (U (fun n => n) dvar) as [(e & He & _) | (A1 & d1 & A2 & d2 & R & K1 & K2 & D)].
  - destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Rc) He K).
  - destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ Rc) K K1) as (<- & S1).
    destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ Rc) K K2) as (<- & S2).
    apply teq_ren_id in D; [| exact Ge | exact Ge].
    pose proof (teq_lift _ _ _ _ _ _ _ _ D Ge Ge true false) as D1; cbn [liftb] in D1.
    pose proof (teq_cumu l (S l) _ _ _ _ _ _ _ (Nat.le_succ_diag_r l) D1) as D2.
    pose proof (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ D2 Ge Ge Ge' Ge
      (cenv_cof_sym _ _ Hcof) (seq_trans _ _ _ (seq_sym _ _ S1) (seq_sym _ _ Sd))
      (cenv_cof_refl _) (seq_sym _ _ S2)) as D3.
    destruct (glu_of_teq _ _ _ _ _ _ _ _ D3 Ge' Ge) as (P & E & DP).
    exists P, E; split; [exact DP |].
    pose proof (glu_cumu l (S l) _ _ _ _ _ (Nat.le_succ_diag_r l) D0) as D0'.
    pose proof (proj2 (proj1 (glu_agree _ _ _ _ _ _ _ _ _ _ _ _ D3 Ge' Ge DP D0') _ _) Hp0) as Hp.
    exact (proj1 (glu_conv (S l) (gels (S l)) (fun k _ => gels_conv (S l) k) _ _ _ _ _ DP Ge') _ _ _ Hp
      (TE_sym _ _ _ _ (TE_El_lift _ _ _ _ Hu))).
Qed.

(** * The rule *)

Theorem gsem_T_clift phi Gamma a l : has_ty phi Gamma a (TU l) -> gsem_tm phi Gamma a (TU l) ->
  gsem_tm phi Gamma (clift a) (TU (S l)).
Proof.
  intros Ha H; pose proof (T_clift _ _ _ _ Ha) as Hl.
  apply (gsem_tm_intro _ _ _ _ (S (S l))); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & HD & Gr & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Hl) as Ti; cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Ti.
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Ha) as Tu; cbn [ty_dsubst ty_subst] in Tu.
  eexists; eexists; split; [apply glu_univ; [lia | apply gty_same_refl | apply gtm_same_refl] |].
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst].
  pose proof (creg_eval a _ delta Gr) as Rc; pose proof (creg_eval (clift a) _ delta Gr) as Rl.
  destruct (H _ _ _ _ Hg) as (k & T & Gl).
  destruct (gl_univ _ _ _ _ _ _ _ _ Gr Rc Gl) as (Hj & _ & _ & Hk & Hn).
  pose proof (proj1 (cper_univ_iff _ _ _ _ _) (genv_tm_cper _ _ _ _ _ _ _ _ Ha Hg)) as Pa.
  split; [exact (conj Rl (conj Ti (tyof_U_self _ _ _ _ HD))) | split; [| split]].
  - intros m n E.
    destruct (gsem_univ_read _ _ _ _ _ _ _ _ Ha H Hg) as (x & Ux & Nx).
    rewrite (urb_read_eq _ _ _ _ _ _ _ (creg_mono _ Rl) E (urb_clift_at _ _ _ _ _ Gr Ux)).
    exact (nf_of_lift _ _ _ _ Nx).
  - intros A' d' K.
    destruct (ccode_lift_l _ _ _ Gr _ _ _ K) as (A & d & E & Ka & Sd).
    exact (gcode_lift_el l k _ _ A d A' d' _ _ Pa Ka (cenv_cof_lift _ _ _ Gr _) Sd E Rc Rl K Hj (Hk _ _ Ka) Tu).
  - intros e1 He1.
    destruct Pa as [(_ & _ & U) _].
    destruct (U (fun n => n) dvar) as [(e & He & _) | (A1 & d1 & _ & _ & _ & K1 & _)].
    + rewrite (ccne_unique _ _ _ _ (creg_mono _ Rl) He1 (ccne_lift _ _ _ Gr _ _ He)); cbn [unlift].
      exact (nt_conv _ _ _ _ (Hn _ He) (TE_sym _ _ _ _ (TE_El_lift _ _ _ _ Tu))).
    + destruct (ccne_lift_code _ _ _ Gr _ _ _ _ He1 K1).
Qed.

(** * Examples *)

(** The lift of the code of [bool] is glued at the universe above. *)
Example gsem_T_clift_cbool : gsem_tm [] [] (clift (cbool 0)) (TU 1).
Proof.
  apply (gsem_T_clift _ _ _ 0); [apply T_cbool, C_nil | apply gsem_T_cbool, C_nil].
Qed.
