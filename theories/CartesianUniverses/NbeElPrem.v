(** The premises of composition at the abstraction of a code line's
    decoding in C4's completeness model (C4's Norm, part (n3d8g6c4c),
    docs/plans/c4-norm.md). Off its cofibration and along a direction
    not trivial at a stage [d], composition at [TEl c] reads the
    composition at the abstraction of the decoding of the code that
    the line reads at the identity stage, under [vcom_el]'s
    environment: the base, the tube as a path and the paths of the
    decoding's term parts (Evaluation.v's [vcom_el], NbeComEl.v's
    [rcof_com_el_code]). Where the premises of composition at [TEl c]
    against a right side [A'] hold at [d] (NbeKanIcomPrem.v's
    [ckan_prem]), those of the composition at the abstraction hold at
    the identity stage against [A'] substituted by [d]
    ([ckan_prem_el_abs]): the line by NbeElAbs.v's [teq_el_abs], the
    base and the tube by its [cper_el_abs] ([el_abs_cper_iff]), with
    the tube read off its path ([el_tube_cof]). The right side's
    composition, so substituted, is similar to the original
    ([csim_com_dsubst]).

    Source: Written here, for C4's composition at a decoding
    (NbeComEl.v); C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeElAbs, CartesianUniverses.NbeComEl,
    CartesianUniverses.NbeAbsSlots, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeKanIcomPrem, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeSemPath,
    CartesianUniverses.NbeSimClo, CartesianUniverses.NbeSlotCof,
    CartesianUniverses.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeElAbs.
From Loquat.CartesianUniverses Require Import NbeComEl NbeAbsSlots NbeSemDsubst
  NbeKanIcomPrem NbeShiftLaws NbeSubstWk NbeSemPath NbeSimClo NbeSlotCof ContextLaws.
Import ListNotations.

(** * Shifts along equal stages *)

(** An environment shifted along equal stages. *)
Lemma ceenv_shift_seq tau tau' rho : cereg rho -> seq tau tau' ->
  ceenv (cenv_shift tau rho) (cenv_shift tau' rho).
Proof. intros G H k; apply comp_eq_shift_seq; [apply G | exact H]. Qed.

(** The environment of [vcom_el]'s composition at a stage [d], where
    the code line reads the code [A1] at [delta1]. *)
Definition el_env (c t b : tm) (E0 : cenv) (d : stage) (A1 : ty) (delta1 : stage) : cenv :=
  abs_env (ceval b E0 d) (cvtube (ceval t (cenv_shift dshift E0) (dup d)))
    (ty_parts [] (ty_dsubst delta1 A1)) (ccode_env (ceval c (cenv_shift dshift E0) (dup d)) dvar).

(** * The premises at the abstraction *)

Section ElPrem.

Variables (l : nat) (c : tm) (A' : ty) (E0 E0' : cenv) (d : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm) (A1 : ty) (delta1 : stage).
Hypotheses (G : cereg E0) (G' : cereg E0')
  (P : ckan_prem l (TEl c) A' E0 E0' d r r1 r' r1' a a' t t' b b')
  (Hc : ccode (ceval c (cenv_shift dshift E0) (dup d)) dvar A1 delta1).

Let E := cenv_shift dshift E0.
Let X := ty_abs [] 2 (ty_dsubst delta1 A1).
Let Ecl := el_env c t b E0 d A1 delta1.

Lemma el_GE : cereg E.
Proof. apply cereg_shift, G. Qed.

(** The line at a point [x, σ], read off the composition's stage. *)
Lemma el_line sigma x : cteq l (TEl c) (cenv_shift (dscons x sigma) E)
  (dcomp (dscons x sigma) (dup d)) A' (cenv_shift sigma E0') (dscons x (dcomp sigma d)).
Proof.
  destruct P as (_ & _ & _ & PL & _).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
    (cereg_shift _ _ el_GE) (cereg_shift _ _ G')
    (ceenv_sym _ _ (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_shift_seq _ _ _ G (dshift_seq _ _))))
    (seq_sym _ _ (seq_sim_cons _ _ _ _ (seq_refl _))) (ceenv_refl _) (seq_refl _) (PL sigma x)).
Qed.

(** The line at the identity stage. *)
Lemma el_line0 : cteq l (TEl c) E (dup d) A' (cenv_shift dshift E0') (dscons (dvar 0) (dcomp dshift d)).
Proof. destruct P as (_ & _ & _ & PL & _); exact (PL dshift (dvar 0)). Qed.

Lemma el_Rb : creg (ceval b E0 d).
Proof. apply creg_eval, G. Qed.

Lemma el_RT : creg (cvtube (ceval t E (dup d))).
Proof. apply creg_cvtube, creg_eval, el_GE. Qed.

Lemma el_Gk : cereg (ccode_env (ceval c E (dup d)) dvar).
Proof. reg. Qed.

Lemma el_GEcl : cereg Ecl.
Proof. exact (cereg_abs_env _ _ _ _ el_Rb el_RT el_Gk). Qed.

Lemma seq_cons_id sigma x : seq (dscons x (dcomp sigma dvar)) (dscons x sigma).
Proof. intros [| i]; [reflexivity | exact (dcomp_id_r sigma i)]. Qed.

(** The line premise at the abstraction. *)
Lemma el_abs_line sigma x : cteq l X (cenv_shift sigma Ecl) (dscons x (dcomp sigma dvar))
  (ty_dsubst (dup d) A') (cenv_shift sigma E0') (dscons x (dcomp sigma dvar)).
Proof.
  destruct (el_line sigma x) as (R & Dt); destruct el_line0 as (R0 & D0).
  destruct (teq_el_abs c E (dup d) A1 delta1 (ceval b E0 d) (cvtube (ceval t E (dup d))) el_GE el_Rb el_RT Hc
              l _ _ _ _ sigma x _ _ _ _ (cereg_shift _ _ G') D0 Dt) as (R' & DX).
  assert (GS : cereg (cenv_shift sigma Ecl)) by (apply cereg_shift, el_GEcl).
  assert (GS' : cereg (cenv_shift sigma E0')) by (apply cereg_shift, G').
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GS GS' GS GS' (ceenv_refl _)
    (seq_sym _ _ (seq_cons_id sigma x)) (ceenv_refl _)
    (seq_sym _ _ (seq_sim_cons x _ _ d (seq_trans _ _ _ (dcomp_assoc _ _ _)
       (dcomp_seq _ _ _ _ (seq_refl _) (dcomp_id_l _)))))
    (ex_intro _ R' DX)) as (R2 & D2).
  exists R2; exact (teq_dsubst_r _ _ _ _ _ _ _ _ _ GS GS' D2).
Qed.

(** At a point of the line, the abstraction and the decoding relate the
    same values. *)
Lemma el_abs_cper_iff sigma x u v :
  cper X (cenv_shift sigma Ecl) (dscons x (dcomp sigma dvar)) u v <->
  cper (TEl c) (cenv_shift sigma E0) (dscons x (dcomp sigma d)) u v.
Proof.
  destruct (el_line sigma x) as (R & Dt); destruct el_line0 as (R0 & D0).
  assert (GS : cereg (cenv_shift sigma Ecl)) by (apply cereg_shift, el_GEcl).
  assert (GS0 : cereg (cenv_shift sigma E0)) by (apply cereg_shift, G).
  assert (GX : cereg (cenv_shift (dscons x sigma) E)) by (apply cereg_shift, el_GE).
  assert (EE : ceenv (cenv_shift sigma E0) (cenv_shift (dscons x sigma) E))
    by exact (ceenv_trans _ _ _ (ceenv_shift_seq _ _ _ G (seq_sym _ _ (dshift_seq x sigma)))
                (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G))).
  assert (ES : seq (dscons x (dcomp sigma d)) (dcomp (dscons x sigma) (dup d)))
    by exact (seq_sym _ _ (seq_sim_cons _ _ _ _ (seq_refl _))).
  pose proof (cper_el_abs c E (dup d) A1 delta1 (ceval b E0 d) (cvtube (ceval t E (dup d))) el_GE el_Rb el_RT
    Hc l _ _ _ _ sigma x _ _ _ _ u v (cereg_shift _ _ G') D0 Dt) as I.
  split; intros H.
  - apply (cper_eenv _ _ _ _ _ _ _ GX GS0 (ceenv_sym _ _ EE) (seq_sym _ _ ES)), I.
    exact (cper_eenv _ _ _ _ _ _ _ GS GS (ceenv_refl _) (seq_cons_id sigma x) H).
  - apply (cper_eenv _ _ _ _ _ _ _ GS GS (ceenv_refl _) (seq_sym _ _ (seq_cons_id sigma x))), I.
    exact (cper_eenv _ _ _ _ _ _ _ GS0 GX EE ES H).
Qed.

(** A term substituted by [d] at the identity stage, and the term at
    [d]. *)
Lemma csim_dsubst u rho : csim (ceval (tm_dsubst d u) rho dvar) (ceval u rho d).
Proof.
  apply csim_eval; intros m; exists (fun n => n), d; rewrite tm_ren_id.
  split; [reflexivity | split; [apply dcomp_id_l | apply env_sim_refl]].
Qed.

(** The base premise at the abstraction. *)
Lemma el_abs_base : cper X Ecl (dscons (dsubst dvar (dsubst d r)) dvar)
  (ceval (var 0) Ecl dvar) (ceval (tm_dsubst d b') E0' dvar).
Proof.
  destruct P as (_ & _ & _ & _ & PB & _).
  assert (G0 : cereg (cenv_shift dvar E0)) by (apply cereg_shift, G).
  pose proof (proj2 (el_abs_cper_iff dvar _ _ _) (cper_eenv _ _ _ _ _ _ _ G G0
    (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ (seq_dvar_cons _ d)) PB)) as H.
  rewrite dsubst_id.
  apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ el_GEcl) el_GEcl (ceenv_shift_dvar _ el_GEcl) (seq_dvar_cons _ _)) in H.
  apply (cper_r_sim _ _ _ _ _ _ el_GEcl (creg_eval _ _ _ G') (csim_dsubst _ _)).
  exact (cper_l_ccof _ _ _ _ _ _ el_GEcl (creg_eval _ _ _ el_GEcl) (ccof_sym _ _ (ccof_var 0 Ecl dvar el_GEcl)) H).
Qed.

(** The tube at the abstraction, the path of the tube along the line,
    reads at a point as the tube there. *)
Lemma el_tube_cof sigma x :
  ccof (ctube t E0 d sigma x) (ctube (papp (var 1) (dvar 0)) Ecl dvar sigma x).
Proof.
  assert (GS : cereg (cenv_shift sigma Ecl)) by (apply cereg_shift, el_GEcl).
  apply ccof_sym; unfold ctube.
  apply (ccof_trans _ _ _ (ccof_eval_papp _ _ _ _ GS)); cbn [dsubst dscons].
  apply (ccof_trans _ (cpapp (comp_shift sigma (cvtube (ceval t E (dup d)))) x)).
  { apply ccof_papp; [apply creg_eval, GS | apply creg_shift, el_RT | apply (ccof_var 1 _ _ GS)]. }
  apply (ccof_trans _ _ _ (ccof_papp_vtube _ _ _ (creg_eval _ _ _ el_GE))).
  apply ccof_comp_eq, (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ el_GE)), comp_eq_eval.
  - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_shift_seq _ _ _ G (dshift_seq x sigma))).
  - exact (seq_sim_cons _ _ _ _ (seq_refl _)).
Qed.

Lemma el_sat sigma e : Semantics.sat (dcomp sigma dvar) (csubst d e) <-> Semantics.sat (dcomp sigma d) e.
Proof.
  rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros n.
  unfold dcomp at 2; rewrite dsubst_dcomp, dsubst_id; reflexivity.
Qed.

Lemma el_dim sigma s : dsubst (dcomp sigma dvar) (dsubst d s) = dsubst (dcomp sigma d) s.
Proof. rewrite !dsubst_dcomp, dsubst_id; reflexivity. Qed.

Lemma seq_el sigma x : seq (dcomp (dscons x (dcomp sigma dvar)) (dup d)) (dscons x (dcomp sigma d)).
Proof.
  exact (seq_sim_cons x _ _ d (seq_trans _ _ _ (dcomp_assoc _ _ _)
    (dcomp_seq _ _ _ _ (seq_refl _) (dcomp_id_l _)))).
Qed.

(** The tube premises at the abstraction. *)
Lemma el_abs_tube sigma x : Semantics.sat (dcomp sigma dvar) (csubst d a) ->
  cper X (cenv_shift sigma Ecl) (dscons x (dcomp sigma dvar))
    (ctube (papp (var 1) (dvar 0)) Ecl dvar sigma x) (ctube (tm_dsubst (dup d) t') E0' dvar sigma x).
Proof.
  intros Hs; apply el_sat in Hs.
  destruct P as (_ & _ & _ & _ & _ & PT & _).
  assert (GS : cereg (cenv_shift sigma Ecl)) by (apply cereg_shift, el_GEcl).
  pose proof (proj2 (el_abs_cper_iff _ _ _ _) (PT sigma x Hs)) as H.
  apply (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (el_tube_cof sigma x)) in H.
  refine (cper_r_sim _ _ _ _ _ _ GS (creg_eval _ _ _ (cereg_shift _ _ G')) _ H).
  apply csim_eval; intros m; exists (fun n => n), (dup d); rewrite tm_ren_id.
  split; [reflexivity | split; [apply seq_el | apply env_sim_refl]].
Qed.

Lemma el_abs_tube_base sigma : Semantics.sat (dcomp sigma dvar) (csubst d a) ->
  cper X (cenv_shift sigma Ecl) (dscons (dsubst (dcomp sigma dvar) (dsubst d r)) (dcomp sigma dvar))
    (ctube (papp (var 1) (dvar 0)) Ecl dvar sigma (dsubst (dcomp sigma dvar) (dsubst d r)))
    (comp_shift sigma (ceval (var 0) Ecl dvar)).
Proof.
  intros Hs; apply el_sat in Hs; rewrite el_dim.
  destruct P as (_ & _ & _ & _ & _ & _ & PTB).
  assert (GS : cereg (cenv_shift sigma Ecl)) by (apply cereg_shift, el_GEcl).
  pose proof (proj2 (el_abs_cper_iff _ _ _ _) (PTB sigma Hs)) as H.
  apply (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (el_tube_cof _ _)) in H.
  refine (cper_r_ccof _ _ _ _ _ _ GS (creg_shift _ _ (creg_eval _ _ _ el_GEcl)) _ H).
  apply ccof_sym, (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_shift_eval _ _ _ _ el_GEcl))).
  exact (ccof_var 0 _ _ GS).
Qed.

(** * The premises at the abstraction *)

(** Where the code line reads a code at the identity stage, the
    premises of composition at [TEl c] against [A'] at [d] give those
    of composition at the abstraction under [vcom_el]'s environment, at
    the identity stage, against [A'] substituted by [d]. *)
Theorem ckan_prem_el_abs : ckan_prem l X (ty_dsubst (dup d) A') Ecl E0' dvar
  (dsubst d r) (dsubst d r1) (dsubst d r') (dsubst d r1') (csubst d a) (csubst d a')
  (papp (var 1) (dvar 0)) (tm_dsubst (dup d) t') (var 0) (tm_dsubst d b').
Proof.
  pose proof P as (P1 & P2 & P3 & _).
  split; [rewrite !dsubst_id; exact P1 |].
  split; [rewrite !dsubst_id; exact P2 |].
  split; [intros sigma; rewrite !el_sat; exact (P3 sigma) |].
  split; [exact el_abs_line |].
  split; [exact el_abs_base |].
  split; [exact el_abs_tube | exact el_abs_tube_base].
Qed.

End ElPrem.

(** The right side's composition, read at the identity stage. *)
Lemma csim_com_dsubst A' r1 r1' a' t' b' E0' d :
  csim (ceval (com (ty_dsubst (dup d) A') (dsubst d r1) (dsubst d r1') (csubst d a')
           (tm_dsubst (dup d) t') (tm_dsubst d b')) E0' dvar)
    (ceval (com A' r1 r1' a' t' b') E0' d).
Proof. exact (csim_dsubst d (com A' r1 r1' a' t' b') E0'). Qed.
