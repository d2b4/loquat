(** Readbacks from the premises of the Kan predicate in C5's
    completeness model, at any type [X] against any right side [X']: a
    composition's base reads back at the source, and its tube at each
    consistent clause of its cofibration, read at the clause's stage
    ([crb_prem_base], [crb_prem_tube]); the two sides' bases, and their
    tubes there, read back alike ([crb_prem_base_eq],
    [crb_prem_tube_eq]); and the line reads back as one type on both
    sides ([crbty_prem_line]). A stuck composition at a decoding
    (NbeComElNe.v) or at a sum (NbeComSumNe.v) reads the neutral
    composition of these readbacks. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComElNe.v and
    NbeComElNeAgree.v, whose lemmas at a decoding these were, stated
    there at [TEl c] though their proofs read no decoding.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeKanSelf NbeKanIcomPrem NbeCperStat NbeStageCases.
Import ListNotations.

(** * Readbacks from relations *)

(** A computation related to another reads back at its own closure. *)
Lemma cper_crb_l A rho delta c c' : cereg rho -> cper A rho delta c c' -> exists x, crb A rho delta c x.
Proof.
  intros G (l & R & T & H).
  destruct (cper_crb l A rho delta A rho delta c c' G G (ex_intro _ R T) (ex_intro _ l (ex_intro _ R (Logic.conj T H))))
    as (x & H1 & _).
  exists x; exact H1.
Qed.

(** * Readbacks from the premises *)

Section Prem.

Variables (l : nat) (X X' : ty) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta sigma : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l X X' rho rho' delta r r1 r' r1' a a' t t' b b').

Let d := dcomp sigma delta.
Let E := cenv_shift dshift (cenv_shift sigma rho).
Let E' := cenv_shift dshift (cenv_shift sigma rho').

(** The premises give the base's readback at the source. *)
Lemma crb_prem_base : exists xb,
  crb X (cenv_shift sigma rho) (dscons (dsubst d r) d) (comp_shift sigma (ceval b rho delta)) xb.
Proof.
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  eapply (cper_crb_l _ _ _ _ _ (cereg_shift _ _ G)).
  apply (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
  exact (proj1 (proj2 (proj2 (proj2 (proj2 PS))))).
Qed.

(** The premises give the tube's readback on each face of the
    cofibration, read at the face's stage. *)
Lemma crb_prem_tube C : In C (stuck_clauses (csubst d a)) -> clause_ok C = true -> exists x,
  crb X (cenv_shift (face_mgu C) E) (dcomp (face_mgu C) (dup d))
    (comp_shift (face_mgu C) (ceval t E (dup d))) x.
Proof.
  intros He Ok; set (k := face_mgu C).
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  assert (Hs : seq (dcomp k (dcomp dshift sigma)) (face_stage C sigma)).
  { intros i; unfold k, face_stage, dcomp; rewrite !dsubst_comp; reflexivity. }
  assert (He' : ceenv (cenv_shift (face_stage C sigma) rho) (cenv_shift k E)).
  { apply ceenv_sym; refine (ceenv_trans _ _ _ (ceenv_shift k _ _ (ceenv_shift_comp _ _ _ G)) _).
    refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) _).
    exact (ceenv_shift_seq _ _ _ G Hs). }
  assert (Hd : seq (dscons (face_mgu C 0) (dcomp (face_stage C sigma) delta)) (dcomp k (dup d))).
  { intros [| i]; [reflexivity |]; unfold k, face_stage, d, dcomp, dup; cbn [dscons].
    rewrite !dsubst_comp; reflexivity. }
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 P))))) (face_stage C sigma) (face_mgu C 0)
    (face_stage_sat _ _ _ _ He Ok)) as H.
  assert (Hc : comp_eq (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) (comp_shift k (ceval t E (dup d)))).
  { apply comp_eq_sym; refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE) _).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ He') (seq_sym _ _ Hd)). }
  eapply (cper_crb_l _ _ _ _ _ (cereg_shift _ _ GE)).
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ GE) He' Hd Hc (comp_eq_refl _)
    (creg_shift _ _ (creg_eval _ _ _ GE)) _ H).
  unfold ctube; apply creg_eval, cereg_shift, G'.
Qed.

(** The bases read back alike, each at its own side. *)
Lemma crb_prem_base_eq xb xb' :
  crb X (cenv_shift sigma rho) (dscons (dsubst d r) d) (comp_shift sigma (ceval b rho delta)) xb ->
  crb X' (cenv_shift sigma rho') (dscons (dsubst d r) d) (comp_shift sigma (ceval b' rho' delta)) xb' ->
  xb = xb'.
Proof.
  intros Hb Hb'.
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  pose proof (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst d r)
    (cereg_shift _ _ G) (cereg_shift _ _ G') PS) as L.
  assert (H : cper X (cenv_shift sigma rho) (dscons (dsubst d r) d)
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
Lemma crb_prem_tube_eq C x x' : In C (stuck_clauses (csubst d a)) -> clause_ok C = true ->
  crb X (cenv_shift (face_mgu C) E) (dcomp (face_mgu C) (dup d))
    (comp_shift (face_mgu C) (ceval t E (dup d))) x ->
  crb X' (cenv_shift (face_mgu C) E') (dcomp (face_mgu C) (dup d))
    (comp_shift (face_mgu C) (ceval t' E' (dup d))) x' ->
  x = x'.
Proof.
  intros He Ok Hx Hx'; set (k := face_mgu C) in *; set (fs := face_stage C sigma).
  assert (GE : cereg E) by (apply cereg_shift, cereg_shift, G).
  assert (GE' : cereg E') by (apply cereg_shift, cereg_shift, G').
  assert (Hs : seq (dcomp k (dcomp dshift sigma)) fs).
  { intros i; unfold k, fs, face_stage, dcomp; rewrite !dsubst_comp; reflexivity. }
  assert (He1 : forall R, cereg R ->
    ceenv (cenv_shift fs R) (cenv_shift k (cenv_shift dshift (cenv_shift sigma R)))).
  { intros R GR; apply ceenv_sym; refine (ceenv_trans _ _ _ (ceenv_shift k _ _ (ceenv_shift_comp _ _ _ GR)) _).
    refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ GR) _).
    exact (ceenv_shift_seq _ _ _ GR Hs). }
  assert (Hd : seq (dscons (face_mgu C 0) (dcomp fs delta)) (dcomp k (dup d))).
  { intros [| i]; [reflexivity |]; unfold k, fs, face_stage, d, dcomp, dup; cbn [dscons].
    rewrite !dsubst_comp; reflexivity. }
  assert (Hc : forall u R, cereg R ->
    comp_eq (ctube u R delta fs (face_mgu C 0))
      (comp_shift k (ceval u (cenv_shift dshift (cenv_shift sigma R)) (dup d)))).
  { intros u R GR; apply comp_eq_sym.
    refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ GR))) _).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (He1 R GR)) (seq_sym _ _ Hd)). }
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 P))))) fs (face_mgu C 0)
    (face_stage_sat _ _ _ _ He Ok)) as H.
  apply (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ GE) (He1 rho G) Hd
    (Hc t rho G) (Hc t' rho' G') (creg_shift _ _ (creg_eval _ _ _ GE))
    (creg_shift _ _ (creg_eval _ _ _ GE'))) in H.
  pose proof (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (face_mgu C 0) (cereg_shift _ _ G)
    (cereg_shift _ _ G') (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fs G G' P)) as L.
  apply (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (cereg_shift _ _ GE) (cereg_shift _ _ GE') (He1 rho G) Hd (He1 rho' G') Hd) in L.
  destruct (cper_crb _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) (cereg_shift _ _ GE') L H) as (y & Hy & Hy').
  rewrite (crb_unique _ _ _ _ _ _ (fun i => proj1 (cereg_shift _ _ GE i))
    (proj1 (creg_shift _ _ (creg_eval _ _ _ GE))) Hx Hy).
  exact (crb_unique _ _ _ _ _ _ (fun i => proj1 (cereg_shift _ _ GE' i))
    (proj1 (creg_shift _ _ (creg_eval _ _ _ GE'))) Hy' Hx').
Qed.

(** The line reads back as one type on both sides, at the generic
    point of the stage's line. *)
Lemma crbty_prem_line : crbty_at X E (dup d) X' E' (dup d).
Proof.
  assert (H : forall R, cereg R ->
    ceenv (cenv_shift (dcomp dshift sigma) R) (cenv_shift dshift (cenv_shift sigma R)))
    by (intros R GR; apply ceenv_sym, ceenv_shift_comp, GR).
  assert (Hd : seq (dscons (dvar 0) (dcomp (dcomp dshift sigma) delta)) (dup d)).
  { intros [| i]; [reflexivity |]; unfold d, dup, dcomp; cbn [dscons].
    rewrite !dsubst_comp; reflexivity. }
  pose proof (proj1 (proj2 (proj2 (proj2 P))) (dcomp dshift sigma) (dvar 0)) as L.
  apply (cteq_crbty l); [apply cereg_shift, cereg_shift, G | apply cereg_shift, cereg_shift, G' |].
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (cereg_shift _ _ (cereg_shift _ _ G)) (cereg_shift _ _ (cereg_shift _ _ G')) (H rho G) Hd (H rho' G') Hd L).
Qed.

End Prem.
