(** The Kan predicate of C4's completeness model at a Glue type off its
    cofibration at the line's generic point, whose [T] and [B] are
    decodings of codes related at [TU j], against every right side (C4's
    Norm, part (n3d8h2b4), docs/plans/c4-norm.md). The right side is Kan
    as its head along the line (NbeKanGlueOn.v's [ckan_at_head_r]). A
    Glue type off its cofibration is NbeKanGlueEl.v's
    [ckan_at_glue_el], and another type former relates to no such left
    side ([ckan_at_glue_off_l]). A decoding is NbeKanElNe.v's
    [ckan_at_el_any] with the sides swapped ([ckan_at_glue_el_r]), which
    asks the predicate at the abstraction of each code read, against the
    left side substituted by the stage: where the left side's
    cofibration holds there, the left side is Kan as its [T], a decoding
    of a code related at [TU j]; where it fails, the code read, at its
    head ([cheads]), is a Glue type off its cofibration
    (NbeCanon.v's [teq_glue_off_chead]), and [ckan_at_glue_el] applies
    again, with no induction on the right side's layers (the decision of
    2026-11-05 on the route of part (n3d8h2b)).

    Source: Written here, after NbeKanGlueOn.v's [ckan_at_glue_cases],
    whose excluded case of a decoding at the head it supplies at these
    Glue types; C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanGlueEl,
    CartesianUniverses.NbeKanGlueOn, CartesianUniverses.NbeKanElNe,
    CartesianUniverses.NbeCanon, CartesianUniverses.NbeGlueReadings,
    CartesianUniverses.NbeElPrem, CartesianUniverses.NbeKanSelf,
    CartesianUniverses.NbeKanLineEl, CartesianUniverses.NbeSemDsubst,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanGlueEl.
From Loquat.CartesianUniverses Require Import NbeKanGlueOn NbeKanElNe NbeKanLineEl NbeCanon NbeGlueReadings
  NbeElPrem NbeKanSelf NbeSemDsubst.
Import ListNotations.

(** A decoding that reads a code at the identity stage has every code
    at its head: only [teq_el_l] relates it. *)
Lemma teq_el_cheads l t rho delta Z rZ dZ R A1 d1 :
  teq l (TEl t) rho delta Z rZ dZ R -> ccode (ceval t rho delta) dvar A1 d1 -> cheads (ceval t rho delta).
Proof.
  intros D K; unfold teq in D; inversion D; subst;
    try match goal with Hl : lhead (TEl t) rho delta |- _ => destruct (Hl _ _ K) end; assumption.
Qed.

(** The premise of a line with a decoding on the left, read at a code
    that the decoding reads: the code is at its head, and equal to the
    right side at the line's generic point of the stage. *)
Lemma ckan_prem_el_read l c X rho rho' delta r r1 r' r1' a a' t t' b b' sigma A1 d1 : cereg rho -> cereg rho' ->
  ckan_prem l (TEl c) X rho' rho delta r r1 r' r1' a a' t t' b b' ->
  ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar A1 d1 ->
  chead A1 d1 /\ exists R, teq l X (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))
    A1 (ccode_env (ceval c (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar) d1 R.
Proof.
  intros G G' (_ & _ & _ & PL & _) Hc.
  pose proof (cereg_shift dshift _ (cereg_shift sigma _ G)) as Gg.
  pose proof (cereg_shift dshift _ (cereg_shift sigma _ G')) as Gg'.
  assert (Sg : seq (dscons (dvar 0) (dcomp (dcomp dshift sigma) delta)) (dup (dcomp sigma delta)))
    by (intros [| n]; [reflexivity | exact (dcomp_assoc dshift sigma delta n)]).
  destruct (cteq_eenv _ _ _ _ _ _ _ (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))
    (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))
    (cereg_shift _ _ G') (cereg_shift _ _ G) Gg' Gg
    (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G')) Sg
    (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) Sg (PL (dcomp dshift sigma) (dvar 0))) as (R & D0).
  split; [exact (teq_el_cheads _ _ _ _ _ _ _ _ _ _ D0 Hc _ _ _ Hc) |].
  pose proof (teq_el_inv _ _ _ _ _ _ _ _ _ _ Gg' D0 Hc) as D1.
  assert (Gk : cereg (ccode_env (ceval c (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar))
    by (apply cereg_code, creg_eval, Gg').
  exists R; exact (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D1 (cereg_mono _ Gk) (cereg_mono _ Gg))).
Qed.

Lemma seq_dup_id_comp d : seq (dcomp (dup dvar) d) d.
Proof. intros n; unfold dcomp; destruct (d n); try destruct n0; reflexivity. Qed.

Section GlueAny.

Variables (l j : nat) (a : cof) (u f w : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (UB : forall sigma x, exists c, cper (TU j) rho delta (ceval w (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) c)
  (UT : forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a) = true ->
     exists c, cper (TU j) rho delta (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) c)
  (Ea : decide [] (csubst (dup delta) a) = false).

(** * The left side substituted by a stage *)

Lemma seq_point_later s sigma x :
  seq (dcomp (dscons x (dcomp s dvar)) (dup (dcomp sigma delta))) (dscons x (dcomp (dcomp s sigma) delta)).
Proof.
  intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn.
  rewrite <- !dsubst_dcomp; reflexivity.
Qed.

(** A code related at [TU j] at a point of a later stage, substituted
    by the stage. *)
Lemma point_dsubst v sigma s x :
  (exists c, cper (TU j) rho delta (ceval v (cenv_shift (dcomp s sigma) rho) (dscons x (dcomp (dcomp s sigma) delta))) c) ->
  exists c, cper (TU j) (cenv_shift sigma rho) dvar
    (ceval (tm_dsubst (dup (dcomp sigma delta)) v) (cenv_shift s (cenv_shift sigma rho)) (dscons x (dcomp s dvar))) c.
Proof.
  intros (c & Hc); exists c; apply (cper_univ_move j rho delta).
  pose proof (cereg_shift s _ (cereg_shift sigma _ G)) as Gs.
  refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ Gs) (csim_dsubst_at _ _ _ _) _).
  refine (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ Gs) _ Hc).
  apply comp_eq_eval; [exact (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) | exact (seq_sym _ _ (seq_point_later s sigma x))].
Qed.

(** * Against a decoding *)

Lemma ckan_at_glue_el_r c : ckan_at l (TGlue a (TEl u) f (TEl w)) (TEl c) rho rho' delta.
Proof.
  apply (ckan_at_sym _ _ _ _ _ _ G' G), (ckan_at_el_any _ _ _ _ _ _ G' G).
  intros r r1 r2 r3 c1 c2 t t' b b' P sigma A1 d1 Hc.
  set (D := dcomp sigma delta) in *.
  pose proof (cereg_shift sigma _ G) as Gs.
  pose proof (cereg_shift sigma _ G') as Gs'.
  pose proof (cereg_shift dshift _ Gs) as Gg.
  pose proof (cereg_shift dshift _ Gs') as Gg'.
  assert (GE : cereg (el_env c t b (cenv_shift sigma rho') D A1 d1)).
  { apply cereg_abs_env; [apply creg_eval, Gs' | apply creg_cvtube, creg_eval, Gg' |].
    apply cereg_code, creg_eval, Gg'. }
  cbn [ty_dsubst].
  destruct (decide [] (csubst (dup D) a)) eqn:Hd.
  - assert (Call : decide [] (csubst D (call a)) = true).
    { rewrite decide_call_generic, (decide_seq a _ _ (seq_dup_dshift D)); exact Hd. }
    apply (ckan_at_glue_r _ _ _ _ _ _ _ _ _ GE Gs).
    { rewrite decide_call_generic, (decide_sim a (dup D) (dscons (dvar 0) (dcomp dshift dvar)) (dup D)); [exact Hd |].
      intros n; unfold dcomp; destruct (dup D n); try destruct n0; reflexivity. }
    apply (ckan_at_sym _ _ _ _ _ _ Gs GE).
    refine (ckan_el_at l j rho delta G u (fun D0 => decide [] (csubst D0 a) = true) (dup D) _ dvar _ _ UT Gs GE _).
    intros s x; exists (dcomp s sigma), x; split; [exact (ceenv_shift_comp _ _ _ G) |].
    split; [exact (seq_point_later s sigma x) |].
    rewrite (decide_seq a _ _ (dscons_seq x _ _ (dcomp_assoc s sigma delta))).
    exact (decide_call_at a D s x Call).
  - destruct (ckan_prem_el_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hc) as (Hh & R & D2).
    destruct (teq_glue_off_chead _ _ _ _ _ _ _ _ _ _ _ _ Hd Hh D2) as (a1 & T1 & f1 & B1 & -> & Ha1).
    apply (ckan_at_sym _ _ _ _ _ _ Gs GE).
    cbn [ty_dsubst ty_abs].
    apply (ckan_at_glue_el l j _ _ _ _ _ _ _ _ _ _ dvar Gs GE).
    + intros s x; apply point_dsubst, UB.
    + intros s x Hs; apply point_dsubst, UT.
      rewrite <- (decide_sim a (dup D) _ _ (seq_point_later s sigma x)); exact Hs.
    + rewrite (decide_sim a (dup D) _ (dup D) (seq_dup_id_comp _)); exact Hd.
    + rewrite (decide_sim a1 _ _ d1 (seq_dup_id_comp _)); exact Ha1.
Qed.

(** * Against every right side *)

Theorem ckan_at_glue_any A' : ckan_at l (TGlue a (TEl u) f (TEl w)) A' rho rho' delta.
Proof.
  assert (Ec : decide [] (csubst delta (call a)) = false)
    by (rewrite decide_call_generic, (decide_seq a _ _ (seq_dup_dshift delta)); exact Ea).
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh;
    try (apply ckan_at_glue_off_l; [exact Ec | exact I]).
  - apply (ckan_at_glue_el l j _ _ _ _ _ _ _ _ _ _ _ G G' UB UT Ea).
    pose proof (ty_head_line_off _ _ _ _ _ _ Eh) as Ec'.
    rewrite decide_call_generic, (decide_seq _ _ _ (seq_dup_dshift delta)) in Ec'; exact Ec'.
  - apply ckan_at_glue_el_r.
Qed.

End GlueAny.
