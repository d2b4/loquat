(** Compositions at two related decodings whose code lines read neutral
    codes in C4's completeness model (C4's Norm, part (n3d8g6d4a),
    docs/plans/c4-norm.md). Under the premises of the Kan predicate at
    [TEl c] against a right side [A'], the readbacks of the two bases,
    and of the two tubes on each face of the cofibration, agree
    ([crb_com_el_base_eq], [crb_com_el_tube_eq]). Where the right side
    is a decoding [TEl c'] and, off the cofibration and along a
    direction not trivial, both code lines read neutral codes with the
    same [unlift], the two compositions therefore read, up to the fuel,
    the reflections of one neutral composition, each at its own decoding
    at the target ([rcof_com_el_ne_agree]).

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

(** * Two decodings at neutral codes *)

(** Off the cofibration and along a direction not trivial, where the
    code lines of two decodings related by the premises both read
    neutral codes with the same [unlift], the two compositions read, up
    to the fuel, the reflections of one neutral composition, each at
    its own decoding at the target; a composition, it is not read as a
    canonical form ([nterm]). *)
Theorem rcof_com_el_ne_agree l c c' r r1 r' r1' a a' t t' b b' rho rho' delta sigma e e' :
  cereg rho -> cereg rho' ->
  ckan_prem l (TEl c) (TEl c') rho rho' delta r r1 r' r1' a a' t t' b b' ->
  dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
  decide [] (csubst (dcomp sigma delta) a) = false ->
  ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
  ccne (ceval c' (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar e' ->
  unlift e = unlift e' ->
  exists N, nterm N /\
    rcof (fun m => ceval (com (TEl c) r r' a t b) rho delta m sigma)
      (fun m => reflect m (TEl c) (cat (cenv_shift sigma rho) m)
         (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta)) N) /\
    rcof (fun m => ceval (com (TEl c') r1 r1' a' t' b') rho' delta m sigma)
      (fun m => reflect m (TEl c') (cat (cenv_shift sigma rho') m)
         (dscons (dsubst (dcomp sigma delta) r') (dcomp sigma delta)) N).
Proof.
  intros G G' P Hr Ha He He' Hu.
  set (d := dcomp sigma delta) in *.
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as (Er & Er' & Ea & _).
  fold d in Er, Er', Ea.
  assert (Hr' : dim_eqb (dsubst d r1) (dsubst d r1') = false) by (rewrite <- Er, <- Er'; exact Hr).
  assert (Hdec : forall s, decide [] (csubst (dcomp s d) a) = decide [] (csubst (dcomp s d) a'))
    by (intros s; apply Bool.eq_true_iff_eq; rewrite !InstanceLaws.decide_csubst; apply Ea).
  assert (FF : faces (csubst d a) = faces (csubst d a')) by exact (faces_agree _ _ _ _ Hdec).
  assert (Ha' : decide [] (csubst d a') = false).
  { rewrite <- Ha; symmetry; apply Bool.eq_true_iff_eq.
    rewrite !InstanceLaws.decide_csubst, <- !(Semantics.sat_ext _ _ _ (dcomp_id_l d)); apply Ea. }
  destruct (rcof_com_el_reflect c r r' a t b rho delta sigma G l (TEl c') rho' r1 r1' a' t' b' G' P
    e Hr Ha He) as (xb & f & Ts & Hb & Hf & HT & HL).
  destruct (rcof_com_el_reflect c' r1 r1' a' t' b' rho' delta sigma G' l (TEl c) rho r r' a t b G
    (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) e' Hr' Ha' He')
    as (xb' & f' & Ts' & Hb' & Hf' & HT' & HR).
  fold d in Hb, Hf, HT, HL, Hb', Hf', HT', HR.
  rewrite <- Er in Hb'; rewrite <- FF in Hf', HT'; rewrite <- Er, <- Er', <- FF, <- Hu in HR.
  rewrite <- (crb_com_el_base_eq l c (TEl c') r r1 r' r1' a a' t t' b b' rho rho' delta sigma G G' P
    _ _ Hb Hb') in HR.
  rewrite (rsys_ext _ _ (fun e0 => Some (f e0))) in HT'.
  2:{ intros e0 He0; f_equal; symmetry.
      exact (crb_com_el_tube_eq l c (TEl c') r r1 r' r1' a a' t t' b b' rho rho' delta sigma G G' P
        e0 _ _ He0 (Hf e0 He0) (Hf' e0 He0)). }
  rewrite HT in HT'; injection HT' as <-.
  exists (com (TEl (unlift e)) (dsubst d r) (dsubst d r') (disj (faces (csubst d a))) Ts xb).
  split; [split; [intros [Hc | Hc]; discriminate | intros [Hc | (x & Hc)]; discriminate] |].
  split; [exact HL | exact HR].
Qed.
