(** The left side substituted by the stage reads back as the left side
    in C4's completeness model (C4's Norm, part (n3d8h1c2b2b1),
    docs/plans/c4-norm.md). The premises of the Kan predicate at the
    abstraction of a decoding, with the sides swapped
    (NbeKanRightLayers.v's [ckan_prem_el_abs_r]), have on the left the
    decoding [TEl c] substituted by the stage, at the identity stage.
    Its base, and its tube on each face of the cofibration, read back as
    the original's ([crb_subst_base], [crb_subst_tube]): the original's
    readback is that of its relation's class ([cper_crb]), which the
    substituted closure shares ([teq_dsubst_r]) and the substituted
    computation is in ([cper_r_sim]). So the neutral composition that
    the substituted left side reads where its code line reads a neutral
    code (NbeComElNe.v's [rcof_com_el_reflect]) is the original's, as
    the reading of the right side by induction on its layers asks
    (part (n3d8h1c2b2b2)).

    Source: Written here, after C4's NbeComElNeAgree.v, whose
    [crb_com_el_base_eq] and [crb_com_el_tube_eq] read the two sides'
    readbacks off the premises; C3 has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeComElNeAgree,
    CartesianUniverses.NbeElPrem, CartesianUniverses.NbeElAbs,
    CartesianUniverses.NbeSimClo, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeKanSelf,
    CartesianUniverses.NbeKanIcomPrem, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeKanBool, CartesianUniverses.ContextLaws,
    CartesianInterval.Faces, CartesianInterval.StageCases,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces StageCases Stages.
From Loquat.CartesianUniverses Require Export NbeComElNeAgree.
From Loquat.CartesianUniverses Require Import NbeElPrem NbeElAbs NbeSimClo NbeSubstWk NbeCperStat
  NbeKanSelf NbeKanIcomPrem NbeSemDsubst NbeShiftLaws NbeRegular NbeKanBool ContextLaws.
Import ListNotations.

(** * Readbacks at a substituted decoding *)

(** A term substituted by [ζ], at a stage [s], and the term at [s ∘ ζ]. *)
Lemma csim_dsubst_at zeta u rho s : csim (ceval (tm_dsubst zeta u) rho s) (ceval u rho (dcomp s zeta)).
Proof.
  apply csim_eval; intros m; exists (fun n => n), zeta; rewrite tm_ren_id.
  split; [reflexivity | split; [apply seq_refl | apply env_sim_refl]].
Qed.

(** A decoding at a stage [D0] is equal to the decoding substituted by
    [ζ] at a stage [D1] with [D1 ∘ ζ = D0]. *)
Lemma cteq_subst_l l c E0 D0 zeta E1 D1 : cereg E0 -> cereg E1 ->
  cteq l (TEl c) E0 D0 (TEl c) E0 D0 -> ceenv E1 E0 -> seq (dcomp D1 zeta) D0 ->
  cteq l (TEl c) E0 D0 (TEl (tm_dsubst zeta c)) E1 D1.
Proof.
  intros G0 G1 L E S.
  destruct (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 G0 G0 G1 (ceenv_refl _) (seq_refl _)
    (ceenv_sym _ _ E) (seq_sym _ _ S) L) as (R & D).
  exists R; exact (teq_dsubst_r _ _ _ _ _ _ _ _ _ G0 G1 D).
Qed.

(** A computation similar to one in the relation at a decoding, read
    at the decoding substituted by [ζ] at a stage [D1] with
    [D1 ∘ ζ = D0], reads back as that one. *)
Lemma crb_dsubst_l l c E0 D0 zeta E1 D1 x0 x0' x1 t : cereg E0 -> cereg E1 -> creg x0 -> creg x0' -> creg x1 ->
  cteq l (TEl c) E0 D0 (TEl c) E0 D0 -> ceenv E1 E0 -> seq (dcomp D1 zeta) D0 ->
  comp_eq x0 x0' -> csim x1 x0' -> cper (TEl c) E0 D0 x0 x0 -> crb (TEl c) E0 D0 x0 t ->
  crb (TEl (tm_dsubst zeta c)) E1 D1 x1 t.
Proof.
  intros G0 G1 R0 R0' R1 L E S Q C H Ht.
  pose proof (cteq_subst_l _ _ _ _ _ _ _ G0 G1 L E S) as L1.
  assert (H1 : cper (TEl c) E0 D0 x0 x1).
  { exact (cper_r_sim _ _ _ _ _ _ G0 R1 C (cper_r_eq _ _ _ _ _ _ G0 R0' Q H)). }
  destruct (cper_crb _ _ _ _ _ _ _ _ _ G0 G1 L1 H1) as (t' & Ht' & Ht1).
  rewrite (crb_unique _ _ _ _ _ _ (fun k => proj1 (G0 k)) (proj1 R0) Ht Ht'); exact Ht1.
Qed.

Section LeftSubst.

Variables (l : nat) (c : tm) (A' : ty) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta sigma : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b').

Let d := dcomp sigma delta.
Let E0 := cenv_shift sigma rho.
Let E := cenv_shift dshift E0.
Let Es := cenv_shift dshift (cenv_shift dvar E0).

Lemma ls_G0 : cereg E0.
Proof. apply cereg_shift, G. Qed.

Lemma seq_dup_dvar : seq (dup (dcomp dvar dvar)) dvar.
Proof. refine (seq_trans _ _ _ (dup_seq _ _ (dcomp_id_l _)) _); intros [| i]; reflexivity. Qed.

(** The faces of the substituted cofibration at the identity stage are
    the original's. *)
Lemma faces_subst : faces (csubst (dcomp dvar dvar) (csubst d a)) = faces (csubst d a).
Proof. rewrite (csubst_sim _ d d a); [reflexivity |]; exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (dcomp_id_l _) (seq_refl _)) (dcomp_id_l _)). Qed.

(** The base. *)
Lemma crb_subst_base xb :
  crb (TEl c) E0 (dscons (dsubst d r) d) (comp_shift sigma (ceval b rho delta)) xb ->
  crb (TEl (tm_dsubst (dup d) c)) (cenv_shift dvar E0)
    (dscons (dsubst (dcomp dvar dvar) (dsubst d r)) (dcomp dvar dvar))
    (comp_shift dvar (ceval (tm_dsubst d b) E0 dvar)) xb.
Proof.
  intros Hb; pose proof ls_G0 as G0.
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  pose proof (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst d r) G0 (cereg_shift _ _ G') PS) as L.
  assert (Rb : creg (comp_shift sigma (ceval b rho delta))) by exact (creg_shift _ _ (creg_eval _ _ _ G)).
  assert (H : cper (TEl c) E0 (dscons (dsubst d r) d)
    (comp_shift sigma (ceval b rho delta)) (comp_shift sigma (ceval b' rho' delta))).
  { apply (cper_l_eq _ _ _ _ _ _ G0 Rb (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
    apply (cper_r_eq _ _ _ _ _ _ G0 (creg_shift _ _ (creg_eval _ _ _ G'))
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G'))).
    exact (proj1 (proj2 (proj2 (proj2 (proj2 PS))))). }
  apply (crb_dsubst_l l c E0 (dscons (dsubst d r) d) (dup d) _ _ (comp_shift sigma (ceval b rho delta))
    (comp_shift dvar (ceval b E0 d))).
  - exact G0.
  - apply cereg_shift, G0.
  - exact Rb.
  - apply creg_shift, creg_eval, G0.
  - apply creg_shift, creg_eval, G0.
  - exact (cteq_refl _ _ _ _ _ _ _ G0 (cereg_shift _ _ G') L).
  - exact (ceenv_shift_dvar _ G0).
  - refine (seq_trans _ _ _ (seq_el d dvar _) _).
    rewrite (el_dim d dvar r), (dsubst_seq _ _ r (dcomp_id_l d)); apply dscons_seq, dcomp_id_l.
  - refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ G) _).
    refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ G0) _)).
    apply comp_eq_eval; [exact (ceenv_shift_dvar _ G0) | exact (seq_trans _ _ _ (dcomp_id_l _) (seq_refl _))].
  - apply csim_shift, csim_dsubst.
  - exact (cper_trans _ _ _ _ _ _ G0 H (cper_sym _ _ _ _ _ G0 H)).
  - exact Hb.
Qed.

(** The tube, on each face of the cofibration. *)
Lemma crb_subst_tube e0 x : In e0 (faces (csubst d a)) ->
  crb (TEl c) (cenv_shift (dup (face_mgu e0)) E) (dcomp (dup (face_mgu e0)) (dup d))
    (comp_shift (dup (face_mgu e0)) (ceval t E (dup d))) x ->
  crb (TEl (tm_dsubst (dup d) c)) (cenv_shift (dup (face_mgu e0)) Es)
    (dcomp (dup (face_mgu e0)) (dup (dcomp dvar dvar)))
    (comp_shift (dup (face_mgu e0)) (ceval (tm_dsubst (dup d) t) Es (dup (dcomp dvar dvar)))) x.
Proof.
  intros He Hx; pose proof ls_G0 as G0.
  set (k := dup (face_mgu e0)) in *; set (fs := face_stage e0 sigma).
  set (E' := cenv_shift dshift (cenv_shift sigma rho')).
  assert (GE : cereg E) by (apply cereg_shift, G0).
  assert (GE' : cereg E') by (apply cereg_shift, cereg_shift, G').
  assert (GEs : cereg Es) by (apply cereg_shift, cereg_shift, G0).
  (* the premise at the tube, read at the face, as in [crb_com_el_tube_eq] *)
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
  (* the substituted tube *)
  assert (EE : ceenv Es E) by exact (ceenv_shift _ _ _ (ceenv_shift_dvar _ G0)).
  assert (SS : seq (dcomp (dup (dcomp dvar dvar)) (dup d)) (dup d))
    by exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ seq_dup_dvar (seq_refl _)) (dcomp_id_l _)).
  apply (crb_dsubst_l l c (cenv_shift k E) (dcomp k (dup d)) (dup d) _ _ (comp_shift k (ceval t E (dup d)))
    (comp_shift k (ceval t Es (dcomp (dup (dcomp dvar dvar)) (dup d))))).
  - apply cereg_shift, GE.
  - apply cereg_shift, GEs.
  - apply creg_shift, creg_eval, GE.
  - apply creg_shift, creg_eval, GEs.
  - apply creg_shift, creg_eval, GEs.
  - exact (cteq_refl _ _ _ _ _ _ _ (cereg_shift _ _ GE) (cereg_shift _ _ GE') L).
  - exact (ceenv_shift _ _ _ EE).
  - exact (seq_trans _ _ _ (dcomp_assoc _ _ _) (dcomp_seq _ _ _ _ (seq_refl _) SS)).
  - refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE) _).
    refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GEs) _)).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_shift _ _ _ EE) (dcomp_seq _ _ _ _ (seq_refl _) SS)).
  - apply csim_shift, csim_dsubst_at.
  - exact (cper_trans _ _ _ _ _ _ (cereg_shift _ _ GE) H (cper_sym _ _ _ _ _ (cereg_shift _ _ GE) H)).
  - exact Hx.
Qed.

End LeftSubst.
