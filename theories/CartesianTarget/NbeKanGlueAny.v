(** The Kan predicate of C5's completeness model at a Glue type, against
    every right side, given it at the parts at the points reached
    ([cglue_parts]; [ckan_at_glue_parts_any]). Where the cofibration
    holds along the line, the type is Kan as its [T] (NbeKanGlueOn.v's
    [ckan_at_glue_on_l]). Elsewhere the right side is Kan as its head
    along the line (NbeKanGlueOn.v's [ckan_at_head_r]). A Glue type off
    its cofibration is NbeKanGlueParts.v's [ckan_at_glue_parts], and
    another type former relates to no such left side
    ([ckan_at_glue_off_l]). A decoding is NbeKanElNe.v's
    [ckan_at_el_any] with the sides swapped ([ckan_at_glue_parts_el_r]),
    which asks the predicate at the abstraction of each code read,
    against the left side substituted by the stage: where the left
    side's cofibration holds there, the left side is Kan as its [T];
    where it fails, the code read, at its head ([cheads]), is a Glue
    type off its cofibration (NbeCanon.v's [teq_glue_off_chead]), and
    [ckan_at_glue_parts] applies again, with no induction on the right
    side's layers (the decision of 2026-11-05 on the route of part
    (n3d8h2b)). At parts that are decodings of codes related at [TU j],
    [cglue_parts_el] gives the parts' predicates ([ckan_at_glue_any]). A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanGlueAny.v
    (CartesianUniverses), whose header gives the sources. Departure:
    C5's [csubst_conj_sim] (Similarity.v) where C4 has C1a's
    [decide_sim], and NbeShiftCodes.v's and NbeStageCases.v's decisions
    for C1a's.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanGlueParts.
From Loquat.CartesianTarget Require Import NbeKanElNe NbeKanLineEl NbeCanon NbeKanSelf NbeSemDsubst
  NbeRegularRead.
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

(** * The parts at a later stage *)

Lemma seq_point_dup_comp x D1 D2 D : seq D2 (dcomp D1 D) -> seq (dcomp (dscons x D1) (dup D)) (dscons x D2).
Proof.
  intros Q [| n]; [reflexivity |]; unfold dcomp, dup; cbn.
  rewrite <- !dsubst_dcomp; exact (eq_sym (Q n)).
Qed.

Lemma seq_point_later delta s sigma x :
  seq (dcomp (dscons x (dcomp s dvar)) (dup (dcomp sigma delta))) (dscons x (dcomp (dcomp s sigma) delta)).
Proof. apply seq_point_dup_comp; intros n; unfold dcomp; rewrite <- !dsubst_dcomp; reflexivity. Qed.

(** The predicate at the points reached moves to a later stage,
    substituted by the stage. *)
Lemma ckan_reach_later l (P P' : stage -> Prop) X rho delta sigma : cereg rho ->
  (forall s x, P' (dscons x (dcomp s dvar)) -> P (dscons x (dcomp (dcomp s sigma) delta))) ->
  ckan_reach l P X rho delta ->
  ckan_reach l P' (ty_dsubst (dup (dcomp sigma delta)) X) (cenv_shift sigma rho) dvar.
Proof.
  intros G HP K zeta E0 D0 A1 E1 GE0 GE1 H.
  rewrite (SyntaxLaws.ty_dsubst_comp X).
  apply K; [exact GE0 | exact GE1 |].
  intros s1 x; destruct (H s1 x) as (s & x0 & HE & HD & Hx).
  exists (dcomp s sigma), x0; split; [| split].
  - exact (ceenv_trans _ _ _ HE (ceenv_shift_comp _ _ _ G)).
  - refine (seq_trans _ _ _ (seq_sym _ _ (dcomp_assoc _ _ _)) _).
    exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ HD (seq_refl _)) (seq_point_later delta s sigma x0)).
  - exact (HP _ _ Hx).
Qed.

Lemma cglue_parts_later l a T B rho delta sigma : cereg rho ->
  cglue_parts l a T B rho delta ->
  cglue_parts l (csubst (dup (dcomp sigma delta)) a) (ty_dsubst (dup (dcomp sigma delta)) T)
    (ty_dsubst (dup (dcomp sigma delta)) B) (cenv_shift sigma rho) dvar.
Proof.
  intros G (KT & KB); split; [refine (ckan_reach_later _ _ _ _ _ _ _ G _ KT) | refine (ckan_reach_later _ _ _ _ _ _ _ G _ KB)].
  - intros s x Hx; rewrite <- (csubst_conj_sim _ _ (dup (dcomp sigma delta)) a (seq_point_later delta s sigma x)); exact Hx.
  - intros; exact I.
Qed.

(** * Against a decoding *)

Section GlueAny.

Variables (l : nat) (a : cof) (T : ty) (f : tm) (B : ty) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (KP : cglue_parts l a T B rho delta).

Lemma ckan_at_glue_parts_el_r c : ckan_at l (TGlue a T f B) (TEl c) rho rho' delta.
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
    { rewrite NbeStageCases.decide_call_generic, (decide_seq a _ _ (seq_dup_dshift D)); exact Hd. }
    apply (ckan_at_glue_r _ _ _ _ _ _ _ _ _ GE Gs).
    { rewrite NbeStageCases.decide_call_generic, (csubst_conj_sim (dscons (dvar 0) (dcomp dshift dvar)) (dup D) (dup D) a); [exact Hd |].
      intros n; unfold dcomp; destruct (dup D n); try destruct n0; reflexivity. }
    apply (ckan_at_sym _ _ _ _ _ _ Gs GE).
    apply (proj1 KP); [exact Gs | exact GE |].
    intros s x; exists (dcomp s sigma), x; split; [exact (ceenv_shift_comp _ _ _ G) |].
    split; [exact (seq_point_later delta s sigma x) |].
    rewrite (decide_seq a _ _ (dscons_seq x _ _ (dcomp_assoc s sigma delta))).
    exact (NbeStageCases.decide_call_at a D s x Call).
  - destruct (ckan_prem_el_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hc) as (Hh & R & D2).
    destruct (teq_glue_off_chead _ _ _ _ _ _ _ _ _ _ _ _ Hd Hh D2) as (a1 & T1 & f1 & B1 & -> & Ha1).
    apply (ckan_at_sym _ _ _ _ _ _ Gs GE).
    cbn [ty_dsubst ty_abs].
    destruct (cglue_parts_later _ _ _ _ _ _ sigma G KP) as (KT1 & KB1).
    apply (ckan_at_glue_parts l _ _ _ _ _ _ _ _ _ _ dvar Gs GE KT1 KB1).
    + rewrite <- Hd; f_equal; exact (csubst_conj_sim _ (dup D) (dup D) a (seq_dup_id_comp _)).
    + rewrite (csubst_conj_sim _ d1 _ a1 (seq_dup_id_comp _)); exact Ha1.
Qed.

(** * Against every right side *)

Theorem ckan_at_glue_parts_any A' : ckan_at l (TGlue a T f B) A' rho rho' delta.
Proof.
  destruct (decide [] (csubst delta (call a))) eqn:Ec.
  - apply (ckan_at_glue_on_l _ _ _ _ _ _ _ _ _ G G' Ec).
    rewrite <- (SyntaxLaws.ty_dsubst_id T).
    apply (proj1 KP); [exact G | exact G' |].
    intros sigma x; exists sigma, x; split; [apply ceenv_refl | split; [exact (dcomp_id_r _) | exact (NbeStageCases.decide_call_at _ _ _ _ Ec)]].
  - apply (ckan_at_head_r _ _ _ _ _ _ G G').
    destruct (ty_head_line A' delta) eqn:Eh;
      try (apply ckan_at_glue_off_l; [exact Ec | exact I]).
    + destruct KP as (KT & KB).
      apply (ckan_at_glue_parts l _ _ _ _ _ _ _ _ _ _ _ G G' KT KB).
      * rewrite NbeStageCases.decide_call_generic, (decide_seq _ _ _ (seq_dup_dshift delta)) in Ec; rewrite <- (decide_seq a _ _ (seq_dup_dshift delta)); exact Ec.
      * pose proof (ty_head_line_off _ _ _ _ _ _ Eh) as Ec'.
        rewrite NbeStageCases.decide_call_generic, (decide_seq _ _ _ (seq_dup_dshift delta)) in Ec'; exact Ec'.
    + apply ckan_at_glue_parts_el_r.
Qed.

End GlueAny.

(** * Parts that are decodings *)

Section GlueEl.

Variables (l j : nat) (a : cof) (u f w : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (UB : forall sigma x, exists c, cper (TU j) rho delta (ceval w (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) c)
  (UT : forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) a) = true ->
     exists c, cper (TU j) rho delta (ceval u (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) c).

(** The decoding of a term whose code is related at [TU j] at the
    points where [P] holds is Kan at the points reached where it holds. *)
Lemma ckan_reach_el v (P : stage -> Prop) :
  (forall sigma x, P (dscons x (dcomp sigma delta)) ->
     exists c, cper (TU j) rho delta (ceval v (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) c) ->
  ckan_reach l P (TEl v) rho delta.
Proof.
  intros HV zeta E0 D0 A1 E1 GE0 GE1 HPt; cbn [ty_dsubst].
  apply (ckan_at_el l j _ _ _ _ _ GE0 GE1).
  intros sigma x; destruct (HPt sigma x) as (sigma0 & x0 & HE & HD & HPx).
  destruct (HV sigma0 x0 HPx) as (c & Hc); exists c; apply (cper_univ_move j rho delta).
  refine (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ (cereg_shift _ _ GE0)) (csim_dsubst_at _ _ _ _) _).
  exact (cper_l_eq _ _ _ _ _ _ G (creg_eval _ _ _ (cereg_shift _ _ GE0))
           (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ HE) (seq_sym _ _ HD)) Hc).
Qed.

Lemma cglue_parts_el : cglue_parts l a (TEl u) (TEl w) rho delta.
Proof.
  split; apply ckan_reach_el; [exact UT | intros sigma x _; exact (UB sigma x)].
Qed.

Theorem ckan_at_glue_any A' : ckan_at l (TGlue a (TEl u) f (TEl w)) A' rho rho' delta.
Proof. exact (ckan_at_glue_parts_any _ _ _ _ _ _ _ _ G G' cglue_parts_el A'). Qed.

End GlueEl.
