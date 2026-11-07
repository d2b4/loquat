(** The Kan predicate of C4's gluing family (GluingKan.v's [gkan]) at [bool] ([gkan_bool]) and the
    circle ([gkan_s1]), where the instance's line need only equal the type: a line glued at one
    stage to [TBool] or [TS1] has a normal form there ([gty_one_tyof_bool], [gty_one_tyof_s1]),
    so it equals the type ([tyof_eq_bool], [tyof_eq_s1]), and the composition is glued by its
    rule at the type (GluingComBool.v's [gnf_com], GluingComBase.v's [gs1_com]). Part (n4e2) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtLine.v (CartesianCircle), whose
    [glued_com_at] has these cases at a line's size. Departure: a line's instance is glued to its
    closure, not read from its shape, so it equals the type up to [ty_eq] ([kan_ok_conv]).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKan.
From Loquat.CartesianUniverses Require Import NfOfUnique Presupposition.
Import ListNotations.

(** * [bool] *)

Lemma gty_one_tyof_bool l rho delta Gamma T : gty_one l TBool rho delta Gamma T -> tyof TBool rho delta Gamma T.
Proof. intros (P & E & D & Hp); exact (proj1 (proj1 (glu_bool_inv _ _ _ _ _ _ D) _ _) Hp). Qed.

Lemma gl_one_bool l rho delta Gamma T u c : gl_one l TBool rho delta Gamma T u c -> gnf Gamma TBool u c.
Proof. intros (P & E & D & He); exact (proj2 (proj1 (proj2 (glu_bool_inv _ _ _ _ _ _ D) _ _ _ _) He)). Qed.

Lemma tyof_eq_bool rho delta Gamma T : wf_ctx [] Gamma -> tyof TBool rho delta Gamma T -> ty_eq [] Gamma T TBool.
Proof.
  intros HD (N & ([| m] & Hm) & HN & _); cbn in Hm; try discriminate.
  injection Hm as <-; exact (nfty_of_unique _ _ _ _ HN (nt_bool _ HD)).
Qed.

Theorem gkan_bool l rho delta : cereg rho -> gkan l TBool rho delta.
Proof.
  intros G Delta A' r r' a t b T B H.
  destruct (gcom_line_closed l TBool _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ _ HW Hg => tyof_eq_bool _ _ _ _ HW (gty_one_tyof_bool _ _ _ _ _ Hg)) H) as (HD & Q & HK').
  destruct H as [HL HK Ht _ Hb _ _ _].
  pose proof (gty_one_tyof_bool _ _ _ _ _ (gty_one_end _ _ _ _ _ _ (dsubst delta r') G (HL dvar _))) as Ty.
  pose proof (creg_eval (com TBool r r' a T B) _ delta G) as Rc.
  eexists; eexists; split; [apply glu_bool; [apply gty_same_refl | apply gtm_same_refl] |].
  split; [exact (conj Rc (conj (has_ty_kan _ _ _ _ _ _ _ _ HK) Ty)) |].
  assert (Hb' : forall sigma, gnf (dctx sigma Delta) TBool (tm_dsubst sigma b) (comp_shift sigma (ceval B rho delta))).
  { intros sigma; exact (gl_one_bool _ _ _ _ _ _ _ (Hb sigma)). }
  pose proof (gnf_com Delta r r' a T B rho delta t b G HK' (fun sigma x Hs => gl_one_bool _ _ _ _ _ _ _ (Ht sigma x Hs)) Hb' dvar) as Gc.
  rewrite dctx_id, tm_dsubst_id in Gc.
  refine (gnf_tm_eq _ _ _ _ _ (gnf_ext _ _ _ _ _ (comp_eq_shift_dvar _ Rc) Gc) _).
  - exact (W_bool _ _ HD).
  - exact (kan_ok_com_eq _ _ _ _ _ _ _ _ HK' (TE_sym _ _ _ _ Q)).
Qed.

(** * The circle *)

Lemma gty_one_tyof_s1 l rho delta Gamma T : gty_one l TS1 rho delta Gamma T -> tyof TS1 rho delta Gamma T.
Proof. intros (P & E & D & Hp); exact (proj1 (proj1 (glu_s1_inv _ _ _ _ _ _ D) _ _) Hp). Qed.

Lemma gl_one_s1 l rho delta Gamma T u c : gl_one l TS1 rho delta Gamma T u c -> gs1 Gamma u c.
Proof. intros (P & E & D & He); exact (proj2 (proj1 (proj2 (glu_s1_inv _ _ _ _ _ _ D) _ _ _ _) He)). Qed.

Lemma tyof_eq_s1 rho delta Gamma T : wf_ctx [] Gamma -> tyof TS1 rho delta Gamma T -> ty_eq [] Gamma T TS1.
Proof.
  intros HD (N & ([| m] & Hm) & HN & _); cbn in Hm; try discriminate.
  injection Hm as <-; exact (nfty_of_unique _ _ _ _ HN (nt_s1 _ HD)).
Qed.

Theorem gkan_s1 l rho delta : cereg rho -> gkan l TS1 rho delta.
Proof.
  intros G Delta A' r r' a t b T B H.
  destruct (gcom_line_closed l TS1 _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ _ HW Hg => tyof_eq_s1 _ _ _ _ HW (gty_one_tyof_s1 _ _ _ _ _ Hg)) H) as (HD & Q & HK').
  destruct H as [HL HK Ht _ Hb _ _ _].
  pose proof (gty_one_tyof_s1 _ _ _ _ _ (gty_one_end _ _ _ _ _ _ (dsubst delta r') G (HL dvar _))) as Ty.
  pose proof (creg_eval (com TS1 r r' a T B) _ delta G) as Rc.
  eexists; eexists; split; [apply glu_s1; [apply gty_same_refl | apply gtm_same_refl] |].
  split; [exact (conj Rc (conj (has_ty_kan _ _ _ _ _ _ _ _ HK) Ty)) |].
  assert (Hb' : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (ceval B rho delta))).
  { intros sigma; exact (gl_one_s1 _ _ _ _ _ _ _ (Hb sigma)). }
  pose proof (gs1_com Delta r r' a T B rho delta t b G HK' (fun sigma x Hs => gl_one_s1 _ _ _ _ _ _ _ (Ht sigma x Hs)) Hb' dvar) as Gc.
  rewrite dctx_id, tm_dsubst_id in Gc.
  refine (gs1_tm_eq _ _ _ _ (gs1_ext _ _ _ Gc _ (comp_eq_shift_dvar _ Rc)) _).
  exact (kan_ok_com_eq _ _ _ _ _ _ _ _ HK' (TE_sym _ _ _ _ Q)).
Qed.

(** * Examples *)

(** Compositions at [bool] are related under an environment out of fuel. *)
Example gkan_bool_bot l : gkan l TBool (fun _ _ _ => RBot) dvar.
Proof.
  apply gkan_bool; intros k; split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
Qed.
