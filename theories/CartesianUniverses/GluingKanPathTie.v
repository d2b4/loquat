(** Ties along the parts of [com_path]'s composition in C4's gluing family (Gluing.v): a
    tie moves along the evaluation of the path's tube applied ([gtie_papp_ins1]), of an
    endpoint ([gtie_ins1]) and of the base ([gtie_base]), and an endpoint's tie moves to
    the tube ([gtie_tube_end]), which reads the tube's value at each later stage. A term of
    a path type applied at an endpoint is the type's endpoint ([papp_tend]). Part of
    (n4e4e2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following NbeKanPathLaws.v's relations of the same evaluations
    ([cper_r_papp_ins1], [cper_r_base], [cper_tube_end]), for C3's GluingComAtPath.v
    (CartesianCircle). Departure: C3's relation has no tie.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanFill.
From Loquat.CartesianUniverses Require Import KanTyping NbeKanPathLaws NbePathEnds NbeSemComplete NbeSemPath NbeSimClo.
Import ListNotations.

(** * A tie along the parts of [com_path] *)

Lemma gtie_papp_ins1 Gamma Y v u rho2 z w s : cereg rho2 ->
  gtie Gamma Y v (cpapp (ceval u rho2 (dscons z s)) w) ->
  gtie Gamma Y v (ceval (papp (tm_dsubst dins1 u) (dvar 1)) rho2 (dscons z (dscons w s))).
Proof.
  intros G2 P; set (E := dscons z (dscons w s)).
  refine (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G2) (ccof_sym _ _ (ccof_eval_papp _ (dvar 1) _ E G2)) _).
  refine (gtie_csim _ _ _ _ _ (creg_papp _ _ (creg_eval _ _ _ G2)) _
    (gtie_ext _ _ _ _ (cpapp (ceval u rho2 (dcomp E dins1)) w) (creg_papp _ _ (creg_eval _ _ _ G2)) _ P)).
  - apply csim_papp; intros m; apply eval_dsubst_sim.
  - apply comp_eq_papp, comp_eq_eval; [apply ceenv_refl | intros [| n]; reflexivity].
Qed.

Lemma gtie_ins1 Gamma Y v u rho2 z w s : cereg rho2 ->
  gtie Gamma Y v (ceval u rho2 (dscons z s)) ->
  gtie Gamma Y v (ceval (tm_dsubst dins1 u) rho2 (dscons z (dscons w s))).
Proof.
  intros G2 P.
  refine (gtie_csim _ _ _ _ _ (creg_eval _ _ _ G2) _
    (gtie_ext _ _ _ _ (ceval u rho2 (dcomp (dscons z (dscons w s)) dins1)) (creg_eval _ _ _ G2) _ P)).
  - intros m; apply eval_dsubst_sim.
  - apply comp_eq_eval; [apply ceenv_refl | intros [| n]; reflexivity].
Qed.

Lemma gtie_base Gamma Y v u rho tau delta w : cereg rho ->
  gtie Gamma Y v (cpapp (comp_shift tau (ceval u rho delta)) w) ->
  gtie Gamma Y v (ceval (com_path_base u) (cenv_shift tau rho) (dscons w (dcomp tau delta))).
Proof.
  intros G P; unfold com_path_base.
  assert (G1 : cereg (cenv_shift tau rho)) by (apply cereg_shift, G).
  set (D := dscons w (dcomp tau delta)).
  refine (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_eval_papp _ (dvar 0) _ D G1)) _).
  refine (gtie_csim _ _ _ _ _ (creg_papp _ _ (creg_eval _ _ _ G1)) _
    (gtie_ext _ _ _ _ (cpapp (ceval u (cenv_shift tau rho) (dcomp D dshift)) w) (creg_papp _ _ (creg_eval _ _ _ G1)) _ P)).
  - apply csim_papp; intros m; apply eval_dsubst_sim.
  - apply comp_eq_papp; eapply comp_eq_trans; [apply comp_eq_shift_eval, G |].
    apply comp_eq_eval; [apply ceenv_refl | intros n; reflexivity].
Qed.

(** A term tied to an endpoint is tied to the tube, at a stage reading the line's
    dimension as that endpoint, given its tie to the path's tube applied at each later
    stage where the cofibration holds. *)
Lemma gtie_tube_end bb Y a0 a1 a T Ex Sx Gamma Tx e : cereg Ex -> Sx 1 = dend bb ->
  gty_rel Gamma Tx Y Ex Sx ->
  gtie Gamma Tx e (ceval (tm_dsubst dins1 (tend bb a0 a1)) Ex Sx) ->
  (forall tau, entails [] (csubst (dcomp tau Sx) (cshift (cshift a))) ->
     gtie (dctx tau Gamma) (ty_dsubst tau Tx) (tm_dsubst tau e)
       (comp_shift tau (ceval (papp (tm_dsubst dins1 T) (dvar 1)) Ex Sx))) ->
  gtie Gamma Tx e (ceval (com_path_tube a0 a1 a T) Ex Sx).
Proof.
  intros GE Hb Hr He Ha tau xi Theta Hxi HT.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GI.
  set (rho0 := cenv_ren xi (cenv_shift tau Ex)).
  assert (G0 : cereg rho0) by (apply cereg_ren, cereg_shift, GE).
  destruct (Hr tau xi Theta Hxi HT) as (k & C).
  pose proof (He tau xi Theta Hxi HT) as P.
  apply (cper_r_eq _ _ _ _ _ _ GI (creg_eval _ _ _ G0) (comp_eq_eval_kripke _ _ _ _ _ GE)) in P.
  refine (cper_r_eq _ _ _ _ _ _ GI (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ GE)))
    (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ GE)) _).
  refine (cper_trans _ _ _ _ _ _ GI P _).
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ GI G0 C)).
  apply (cper_sym _ _ _ _ _ G0).
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GI G0 C) (cper_refl _ _ _ _ _ GI (cper_sym _ _ _ _ _ GI P))) as D.
  apply (cper_tube_end bb); [exact G0 | exact G0 | | exact D | exact D |].
  { unfold dcomp; rewrite Hb; destruct bb; reflexivity. }
  intros sigma Hs.
  set (t2 := dcomp sigma tau).
  pose proof (ren_ok_dsubst sigma _ _ _ Hxi) as Hx2; rewrite dctx_comp in Hx2.
  pose proof (proj1 judg_dsubst _ _ HT sigma) as HT2.
  destruct (Hr t2 xi _ Hx2 HT2) as (k2 & C2).
  pose proof (cereg_cenv_ctx (dctx sigma Theta) (fun n => n)) as GI2.
  assert (Gt : cereg (cenv_ren xi (cenv_shift t2 Ex))) by (apply cereg_ren, cereg_shift, GE).
  assert (Q : seq (dcomp t2 Sx) (dcomp sigma (dcomp tau Sx))) by (apply dcomp_assoc).
  assert (Hs2 : entails [] (csubst (dcomp t2 Sx) (cshift (cshift a))))
    by (rewrite (csubst_ext _ _ _ Q); exact Hs).
  assert (Hx3 : ren_ok xi (dctx dvar (dctx t2 Gamma)) (dctx sigma Theta)) by (rewrite dctx_id; exact Hx2).
  pose proof (Ha t2 Hs2 dvar xi _ Hx3 HT2) as Pa.
  rewrite ty_dsubst_id, tm_dsubst_id in Pa.
  pose proof (He t2 xi _ Hx2 HT2) as Pd.
  assert (Rp : creg (comp_shift t2 (ceval (papp (tm_dsubst dins1 T) (dvar 1)) Ex Sx)))
    by (apply creg_shift, creg_eval, GE).
  apply (cper_r_eq _ _ _ _ _ _ GI2 (creg_ren _ _ Rp) (comp_eq_ren _ _ _ (comp_eq_shift_dvar _ Rp))) in Pa.
  pose proof (cper_trans _ _ _ _ _ _ GI2 (cper_sym _ _ _ _ _ GI2 Pa) Pd) as Pt.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GI2 Gt C2) Pt) as Pm.
  assert (Gs : cereg (cenv_shift sigma rho0)) by (apply cereg_shift, G0).
  assert (Kq : forall u, comp_eq (cren xi (comp_shift t2 (ceval u Ex Sx))) (comp_shift sigma (ceval u rho0 (dcomp tau Sx)))).
  { intros u; refine (comp_eq_trans _ _ _ (comp_eq_eval_kripke _ _ _ _ _ GE) (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ G0) _))).
    apply comp_eq_eval; [exact (ceenv_sym _ _ (ceenv_ren_shift _ _ _ _ GE)) | exact (seq_sym _ _ Q)]. }
  exact (cper_ext _ _ _ _ _ _ _ Gs (Kq _) (Kq _) (creg_shift _ _ (creg_eval _ _ _ G0)) (creg_shift _ _ (creg_eval _ _ _ G0))
    (cper_eenv _ _ _ _ _ _ _ Gt Gs (ceenv_ren_shift _ _ _ _ GE) Q Pm)).
Qed.

Lemma gt_cut z Gamma u Y : has_ty [z] Gamma u Y -> entails [] z -> has_ty [] Gamma u Y.
Proof. intros H0 Hz; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H0 [] (cof_le_cut _ _ Hz)). Qed.

(** A term of a path type, applied at an endpoint. *)
Lemma papp_tend Gamma W T1 t0 t1 w bb : has_ty [] Gamma w W -> ty_eq [] Gamma W (TPath T1 t0 t1) ->
  tm_eq [] Gamma (papp w (dend bb)) (tend bb t0 t1) (ty_dsubst1 (dend bb) T1).
Proof.
  intros Hw Q; pose proof (T_conv _ _ _ _ _ Hw Q) as H.
  destruct bb; [exact (E_papp1 _ _ _ _ _ _ H) | exact (E_papp0 _ _ _ _ _ _ H)].
Qed.
