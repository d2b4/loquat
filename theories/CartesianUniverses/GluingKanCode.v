(** The Kan predicate of C4's gluing family (GluingKan.v) at a decoding whose
    code line reads a code: off the direction and the cofibration, the composition
    is related to the composition at the abstraction of the code's decoding, under
    [vcom_el]'s environment (Evaluation.v), which reads a tube as a path and a base
    as variables. So it holds given the predicate and the model's Kan predicate at
    the abstraction ([gkan_el_code]), for a code line natural in [unat]'s sense, which
    carries the line's relation to its closure to the abstraction ([el_rel]; the decision
    of 2026-11-06 on that relation). Part (n4e3b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeElPrem.v, whose [ckan_prem_el_abs] gives
    the premises at the abstraction in the completeness model, and NbeKanEl.v, whose
    [el_code_cper] relates the two compositions there; C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianUniverses Require Export GluingKanEl.
From Loquat.CartesianUniverses Require Import NbeKanEl NbeKanSelf NbeElAbsRen NbeComEl NbeSemComplete.
Import ListNotations.

(** * At the abstraction *)

Section ElCode.

Variables (l j : nat) (u : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm) (A1 : ty) (delta1 : stage).

Local Notation E0 := (cenv_shift dvar rho).
Local Notation d := (dcomp dvar delta).
Local Notation X := (ty_abs [] 2 (ty_dsubst delta1 A1)).
Local Notation Ecl := (el_env u T B E0 d A1 delta1).
Local Notation T' := (papp (var 1) (dvar 0)).
Local Notation B' := (var 0).

Hypotheses (G : cereg rho) (H : gcom_prem l (TEl u) rho delta Delta A' r r' a t b T B)
  (Hc : ccode (ceval u (cenv_shift dshift E0) (dup d)) dvar A1 delta1)
  (Hn : unat (teq j) (ceval u (cenv_shift dshift E0) (dup d))).

Lemma el_G0 : cereg E0.
Proof. apply cereg_shift, G. Qed.

Lemma el_PS : ckan_prem l (TEl u) (TEl u) E0 E0 d r r r' r' a a T T B B.
Proof. exact (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvar G G (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H)). Qed.

Lemma el_GX : cereg Ecl.
Proof. exact (el_GEcl u _ _ T B A1 delta1 el_G0). Qed.

(** The line at a point of the abstraction. *)
Lemma el_line_at sigma x :
  cteq l (TEl u) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    X (cenv_shift sigma Ecl) (dscons x (dcomp sigma dvar)).
Proof.
  pose proof (el_abs_line_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ el_G0 el_G0 el_PS Hc sigma x) as (R & D).
  assert (GS : cereg (cenv_shift sigma Ecl)) by (apply cereg_shift, el_GX).
  assert (GS0 : cereg (cenv_shift sigma E0)) by (apply cereg_shift, el_G0).
  assert (GS1 : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ GS) (cereg_mono _ GS0))) as D'.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GS0 GS GS1 GS _ _ (ceenv_refl _) (seq_refl _) (ex_intro _ R D')).
  - exact (ceenv_shift sigma _ _ (ceenv_shift_dvar _ G)).
  - intros [| i]; [reflexivity |].
    unfold dcomp, dup; cbn [dscons]; unfold dshift_dim; rewrite !dsubst_comp.
    apply dsubst_ext; intros j0; reflexivity.
Qed.

(** The line's relation to its closure, moved to the abstraction: at
    the renamed shifts of a natural code's decoding by
    [teq_el_abs_ren]. *)
Lemma el_rel : gty_rel (dshift_ctx Delta) A' X (cenv_shift dshift Ecl) (dup dvar).
Proof.
  intros tau z Theta Hz HT.
  destruct (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H tau z Theta Hz HT) as (k & R0 & D0).
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  assert (GE : cereg (cenv_shift dshift E0)) by (apply cereg_shift, el_G0).
  assert (Gr : cereg (cenv_ren z (cenv_shift tau (cenv_shift dshift rho)))).
  { apply cereg_ren, cereg_shift, cereg_shift, G. }
  assert (Gt : cereg (cenv_ren z (cenv_shift (dscons (tau 0) (dcomp tau dshift)) (cenv_shift dshift E0)))).
  { apply cereg_ren, cereg_shift, GE. }
  assert (GX' : cereg (cenv_ren z (cenv_shift (dcomp tau dshift) Ecl))).
  { apply cereg_ren, cereg_shift, el_GX. }
  assert (GX2 : cereg (cenv_ren z (cenv_shift tau (cenv_shift dshift Ecl)))).
  { apply cereg_ren, cereg_shift, cereg_shift, el_GX. }
  pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ (teq_cumu_max_l _ j _ _ _ _ _ _ _ D0) (cereg_mono _ GT) (cereg_mono _ Gr))) as D1.
  assert (C1 : cteq (max k j) (TEl u)
      (cenv_ren z (cenv_shift (dscons (tau 0) (dcomp tau dshift)) (cenv_shift dshift E0)))
      (dcomp (dscons (tau 0) (dcomp tau dshift)) (dup d))
      (ty_ren z (ty_dsubst tau A')) (cenv_id Theta) dvar).
  { refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gr GT Gt GT _ _ (ceenv_refl _) (seq_refl _) (ex_intro _ _ D1)).
    - apply ceenv_ren.
      refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_trans _ _ _ (ceenv_shift_seq _ _ _ G _)
        (ceenv_trans _ _ _ (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G))
           (ceenv_shift _ _ _ (ceenv_shift _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ G))))))).
      intros i; reflexivity.
    - intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons]; unfold dshift_dim.
      rewrite dsubst_id, !dsubst_comp; apply dsubst_ext; intros i0; reflexivity. }
  destruct C1 as (R1 & D2).
  destruct (teq_el_abs_ren _ j _ _ _ _ _ (ceval B E0 d) (cvtube (ceval T (cenv_shift dshift E0) (dup d)))
    (dcomp tau dshift) (tau 0) z _ _ _ _ (Nat.le_max_r _ _) GE (creg_eval _ _ _ el_G0)
    (creg_cvtube _ (creg_eval _ _ _ GE)) GT Hn Hc D2) as (R2 & D3).
  exists (max k j).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GT GX' GT GX2 (ceenv_refl _) (seq_refl _) _ _
    (cteq_sym _ _ _ _ _ _ _ GX' GT (ex_intro _ R2 D3))).
  - exact (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_shift_comp _ _ _ el_GX))).
  - intros [| i]; reflexivity.
Qed.

Lemma el_ccof_tube sigma x : ccof (ctube T rho delta sigma x) (ctube T' Ecl dvar sigma x).
Proof.
  refine (ccof_trans _ _ _ (ccof_comp_eq _ _ _) (el_tube_cof u E0 d T B A1 delta1 el_G0 sigma x)).
  unfold ctube; apply comp_eq_eval.
  - exact (ceenv_sym _ _ (ceenv_shift sigma _ _ (ceenv_shift_dvar _ G))).
  - intros [| i]; [reflexivity |]; unfold dcomp; cbn [dscons]; rewrite dsubst_id; reflexivity.
Qed.

Lemma el_ccof_base : ccof (ceval B rho delta) (ceval B' Ecl dvar).
Proof.
  refine (ccof_trans _ _ _ (ccof_comp_eq _ _ _) (ccof_sym _ _ (ccof_var 0 Ecl dvar el_GX))).
  exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ (dcomp_id_l delta))).
Qed.

Lemma el_dims s : dsubst dvar (dsubst d s) = dsubst delta s.
Proof. rewrite dsubst_id; apply dsubst_seq, dcomp_id_l. Qed.

Lemma el_cof : csubst dvar (csubst d a) = csubst delta a.
Proof.
  rewrite csubst_comp; apply csubst_ext; intros i; unfold dcomp; rewrite !dsubst_id; reflexivity.
Qed.

Lemma el_sat_at sigma : Semantics.sat (dcomp sigma dvar) (csubst d a) -> Semantics.sat (dcomp sigma delta) a.
Proof.
  intros Hs; apply Semantics.sat_csubst in Hs.
  refine (proj1 (Semantics.sat_ext _ _ _ _) Hs); intros i; unfold dcomp; rewrite dsubst_id.
  apply dsubst_ext; intros j0; reflexivity.
Qed.

(** The premises at the abstraction, off the direction and the cofibration, where
    the model's Kan predicate holds there. *)
Theorem el_prem :
  dsubst delta r <> dsubst delta r' -> ~ Semantics.sat delta a ->
  ckan_at l X (ty_dsubst (dup d) (TEl u)) Ecl E0 dvar ->
  gcom_prem l X Ecl dvar Delta A' (dsubst d r) (dsubst d r') (csubst d a) t b T' B'.
Proof.
  intros Er Sa K.
  pose proof el_G0 as G0; pose proof el_GX as GX.
  pose proof (ckan_prem_el_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G0 G0 el_PS Hc) as PA.
  assert (GD : forall sigma, cereg (cenv_shift sigma Ecl)) by (intros sigma; apply cereg_shift, GX).
  assert (G1 : forall sigma, cereg (cenv_shift sigma rho)) by (intros sigma; apply cereg_shift, G).
  assert (PT := gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  pose proof (ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G0 GX (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GX G0 PA)) as PM.
  constructor.
  - intros sigma x; exact (gty_one_model _ _ _ _ _ _ _ _ _ (G1 _) (GD _) (el_line_at sigma x) (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H sigma x)).
  - rewrite !el_dims, el_cof; exact (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  - intros sigma x Hs; pose proof (el_sat_at _ Hs) as Sb.
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 PT))))) sigma x Sb) as Pt.
    apply (cper_teq _ _ _ _ _ _ _ _ _ (G1 _) (GD _) (el_line_at sigma x)) in Pt.
    apply (cper_r_ccof _ _ _ _ _ _ (GD _) (creg_eval _ _ _ (GD _)) (el_ccof_tube sigma x)) in Pt.
    exact (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ (G1 _) (GD _) (el_line_at sigma x) Pt (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H sigma x Sb)).
  - intros sigma x Hs; pose proof (el_sat_at _ Hs) as Sb.
    exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ (GD _)) (el_ccof_tube sigma x) (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H sigma x Sb)).
  - rewrite el_dims; intros tau.
    pose proof (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H tau) as Gb.
    assert (Cl : cteq l (TEl u) (cenv_shift tau rho) (dcomp tau (dscons (dsubst delta r) delta))
                   X (cenv_shift tau Ecl) (dcomp tau (dscons (dsubst delta r) dvar))).
    { refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (G1 _) (GD _) (G1 _) (GD _) (ceenv_refl _) _ (ceenv_refl _) _ (el_line_at tau (dsubst tau (dsubst delta r))));
        intros [| i]; reflexivity. }
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 PT))))) as Pb.
    pose proof (cper_shift _ _ _ _ _ tau G Pb) as Pb1.
    apply (cper_teq _ _ _ _ _ _ _ _ _ (G1 _) (GD _) Cl) in Pb1.
    apply (cper_r_ccof _ _ _ _ _ _ (GD _) (creg_shift _ _ (creg_eval _ _ _ GX)) (ccof_shift tau _ _ el_ccof_base)) in Pb1.
    exact (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ (G1 _) (GD _) Cl Pb1 Gb).
  - rewrite el_dims; exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ GX) el_ccof_base (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  - exact PM.
  - pose proof PA as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
    destruct (K _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (C1 & _).
    exact (cper_trans _ _ _ _ _ _ GX C1 (cper_sym _ _ _ _ _ GX C1)).
  - intros Hs; exfalso; apply Sa; apply Semantics.sat_csubst in Hs.
    refine (proj1 (Semantics.sat_ext _ _ _ _) Hs); intros i; unfold dcomp; rewrite !dsubst_id; reflexivity.
  - rewrite !el_dims; intros E; contradiction.
  - exact el_rel.
Qed.

(** Off the direction and the cofibration, through the abstraction. *)
Theorem gcom_el_code :
  dsubst delta r <> dsubst delta r' -> ~ Semantics.sat delta a ->
  ckan_at l X (ty_dsubst (dup d) (TEl u)) Ecl E0 dvar -> gkan l X Ecl dvar ->
  gl_one l (TEl u) rho (dscons (dsubst delta r') delta) Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
    (ceval (com (TEl u) r r' a T B) rho delta).
Proof.
  intros Er Sa K IH.
  pose proof el_G0 as G0; pose proof el_GX as GX.
  pose proof (IH _ _ _ _ _ _ _ _ _ (el_prem Er Sa K)) as Ig.
  rewrite !el_dims, el_cof in Ig.
  pose proof (el_code_cper _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) dvar A1 delta1 Hc K) as C.
  pose proof (creg_eval (com (TEl u) r r' a T B) _ delta G) as Rc.
  assert (Cl : cteq l X Ecl (dscons (dsubst delta r') dvar) (TEl u) rho (dscons (dsubst delta r') delta)).
  { pose proof (el_line_at dvar (dsubst delta r')) as (R & D).
    pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ (cereg_shift _ _ G)) (cereg_mono _ (cereg_shift _ _ GX)))) as D'.
    refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GX) (cereg_shift _ _ G) GX G _ _ _ _ (ex_intro _ R D')).
    - exact (ceenv_shift_dvar _ GX).
    - intros [| i]; [reflexivity | exact (dcomp_id_l dvar i)].
    - exact (ceenv_shift_dvar _ G).
    - intros [| i]; [reflexivity | exact (dcomp_id_l delta i)]. }
  assert (Pc : cper (TEl u) rho (dscons (dsubst delta r') delta)
      (ceval (com X (dsubst d r) (dsubst d r') (csubst d a) T' B') Ecl dvar)
      (ceval (com (TEl u) r r' a T B) rho delta)).
  { refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) _ (comp_eq_refl _) (comp_eq_shift_dvar _ Rc)
      (creg_eval _ _ _ GX) Rc C).
    exact (dcomp_id_l _). }
  exact (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ GX G Cl Pc Ig).
Qed.

End ElCode.

(** A decoding whose code line reads a code is Kan, given the predicate and the
    model's Kan predicate at the abstraction of its decoding, under any base and tube. *)
Theorem gkan_el_code l j u rho delta A1 delta1 : cereg rho ->
  ccode (ceval u (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta))) dvar A1 delta1 ->
  unat (teq j) (ceval u (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta))) ->
  (forall T B, ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp dvar delta)) (TEl u))
       (el_env u T B (cenv_shift dvar rho) (dcomp dvar delta) A1 delta1) (cenv_shift dvar rho) dvar /\
     gkan l (ty_abs [] 2 (ty_dsubst delta1 A1))
       (el_env u T B (cenv_shift dvar rho) (dcomp dvar delta) A1 delta1) dvar) ->
  gkan l (TEl u) rho delta.
Proof.
  intros G Hc Hn IH; apply gkan_of_off; [exact G |]; intros Delta A' r r' a t b T B H Er Sa.
  destruct (IH T B) as (K & I).
  exact (gcom_el_code _ j _ _ _ _ _ _ _ _ _ _ _ _ _ _ G H Hc Hn Er Sa K I).
Qed.

(** * Examples *)

(** A term glued at a closure related to itself stays glued to a related computation. *)
Example gl_one_model_self l A rho delta Gamma T u c c' : cereg rho ->
  cteq l A rho delta A rho delta -> cper A rho delta c c' ->
  gl_one l A rho delta Gamma T u c -> gl_one l A rho delta Gamma T u c'.
Proof. intros Gr Ct Pc; exact (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr Ct Pc). Qed.
