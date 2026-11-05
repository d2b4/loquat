(** Compositions at two related decodings whose code lines read neutral
    codes in C4's completeness model (C4's Norm, part (n3d8g6d4a),
    docs/plans/c4-norm.md). Under the premises of the Kan predicate at
    [TEl c] against a right side [A'], the readbacks of the two bases,
    and of the two tubes on each face of the cofibration, agree
    ([crb_com_el_base_eq], [crb_com_el_tube_eq]), so that, off the
    cofibration and along a direction not trivial, the two compositions
    read the reflections of one neutral composition
    (NbeKanRightRead.v). Until part (n3d8h1c2b3) this file also read
    them where the right side is a decoding whose code line reads a
    neutral code with the same [unlift], which NbeKanRightStages.v's
    [rcof_com_el_ne_read] now gives for every right side.

    Source: Written here, after C4's NbeComElNe.v, whose
    [rcof_com_el_reflect] reads each composition; C3 has no universes.
    The readbacks agree by C4's [cper_crb] (NbeCperStat.v) and the
    faces by CartesianInterval's [faces_agree].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeComElNe, CartesianUniverses.NbeKanSelf,
    CartesianUniverses.NbeKanIcomPrem, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeElPrem,
    CartesianInterval.Decision, CartesianInterval.Faces,
    CartesianInterval.FacesCanon, CartesianInterval.InstanceLaws,
    CartesianInterval.StageCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia Bool.
From Loquat.CartesianInterval Require Import Decision Faces FacesCanon InstanceLaws StageCases.
From Loquat.CartesianUniverses Require Export NbeComElNe.
From Loquat.CartesianUniverses Require Import NbeKanSelf NbeKanIcomPrem NbeCperStat NbeKanFill
  NbeSubstWk NbeShiftLaws NbeSemDsubst NbeElPrem.
Import ListNotations.

(** * The readbacks of the two sides agree *)

Section Agree.

Variables (l : nat) (c : tm) (A' : ty) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta sigma : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b').

Let d := dcomp sigma delta.
Let E := cenv_shift dshift (cenv_shift sigma rho).
Let E' := cenv_shift dshift (cenv_shift sigma rho').

(** The bases read back alike, each at its own side. *)
Lemma crb_com_el_base_eq xb xb' :
  crb (TEl c) (cenv_shift sigma rho) (dscons (dsubst d r) d) (comp_shift sigma (ceval b rho delta)) xb ->
  crb A' (cenv_shift sigma rho') (dscons (dsubst d r) d) (comp_shift sigma (ceval b' rho' delta)) xb' ->
  xb = xb'.
Proof.
  intros Hb Hb'.
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  pose proof (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst d r)
    (cereg_shift _ _ G) (cereg_shift _ _ G') PS) as L.
  assert (H : cper (TEl c) (cenv_shift sigma rho) (dscons (dsubst d r) d)
    (comp_shift sigma (ceval b rho delta)) (comp_shift sigma (ceval b' rho' delta))).
  { apply (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
    apply (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G'))
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G'))).
    exact (proj1 (proj2 (proj2 (proj2 (proj2 PS))))). }
  destruct (cper_crb _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') L H) as (x & Hx & Hx').
  rewrite (crb_unique _ _ _ _ _ _ (fun k => proj1 (cereg_shift _ _ G k))
    (proj1 (creg_shift _ _ (creg_eval _ _ _ G))) Hb Hx).
  exact (crb_unique _ _ _ _ _ _ (fun k => proj1 (cereg_shift _ _ G' k))
    (proj1 (creg_shift _ _ (creg_eval _ _ _ G'))) Hx' Hb').
Qed.

(** The tubes read back alike on each face of the cofibration, read at
    the face's stage, each at its own side. *)
Lemma crb_com_el_tube_eq e0 x x' : In e0 (faces (csubst d a)) ->
  crb (TEl c) (cenv_shift (dup (face_mgu e0)) E) (dcomp (dup (face_mgu e0)) (dup d))
    (comp_shift (dup (face_mgu e0)) (ceval t E (dup d))) x ->
  crb A' (cenv_shift (dup (face_mgu e0)) E') (dcomp (dup (face_mgu e0)) (dup d))
    (comp_shift (dup (face_mgu e0)) (ceval t' E' (dup d))) x' ->
  x = x'.
Proof.
  intros He Hx Hx'; set (k := dup (face_mgu e0)) in *; set (fs := face_stage e0 sigma).
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  assert (GE' : cereg E') by (apply cereg_shift, cereg_shift, G').
  assert (Hs : seq (dcomp k (dcomp dshift sigma)) fs).
  { intros i; unfold k, fs, face_stage, dcomp; rewrite !dsubst_comp; reflexivity. }
  assert (He1 : forall R, cereg R ->
    ceenv (cenv_shift fs R) (cenv_shift k (cenv_shift dshift (cenv_shift sigma R)))).
  { intros R GR; apply ceenv_sym; refine (ceenv_trans _ _ _ (ceenv_shift k _ _ (ceenv_shift_comp _ _ _ GR)) _).
    refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ GR) _).
    exact (ceenv_shift_seq _ _ _ GR Hs). }
  assert (Hd : seq (dscons (dvar 0) (dcomp fs delta)) (dcomp k (dup d))).
  { intros [| i]; [reflexivity |]; unfold k, fs, face_stage, d, dcomp, dup; cbn [dscons].
    rewrite !dsubst_comp; reflexivity. }
  assert (Hc : forall u R, cereg R ->
    comp_eq (ctube u R delta fs (dvar 0))
      (comp_shift k (ceval u (cenv_shift dshift (cenv_shift sigma R)) (dup d)))).
  { intros u R GR; apply comp_eq_sym.
    refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ GR))) _).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (He1 R GR)) (seq_sym _ _ Hd)). }
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 P))))) fs (dvar 0)
    (face_stage_sat _ _ _ _ He)) as H.
  apply (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ GE) (He1 rho G) Hd
    (Hc t rho G) (Hc t' rho' G') (creg_shift _ _ (creg_eval _ _ _ GE))
    (creg_shift _ _ (creg_eval _ _ _ GE'))) in H.
  pose proof (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dvar 0) (cereg_shift _ _ G)
    (cereg_shift _ _ G') (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fs G G' P)) as L.
  apply (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (cereg_shift _ _ GE) (cereg_shift _ _ GE') (He1 rho G) Hd (He1 rho' G') Hd) in L.
  destruct (cper_crb _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) (cereg_shift _ _ GE') L H) as (y & Hy & Hy').
  rewrite (crb_unique _ _ _ _ _ _ (fun i => proj1 (cereg_shift _ _ GE i))
    (proj1 (creg_shift _ _ (creg_eval _ _ _ GE))) Hx Hy).
  exact (crb_unique _ _ _ _ _ _ (fun i => proj1 (cereg_shift _ _ GE' i))
    (proj1 (creg_shift _ _ (creg_eval _ _ _ GE'))) Hy' Hx').
Qed.

End Agree.
