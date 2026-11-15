(** Computations related at an identity type in C5's completeness
    model that read a pair: the path read off such a computation is
    related, at every later stage where the read cofibration holds, to
    the constant path at the type's left end ([cper_idpath_const]),
    what the guard of NbeSemGuard.v asks of the path that [vidJ]
    conses; and the computation is related to the pair of its read
    cofibration and its path ([cper_id_eta]), as [cper_sum_eta] at a
    sum, so the motive's instance at a scrutinee that reads a pair is
    the one at that pair. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemId.v ([csem_idpair]),
    whose clauses this reads off a related computation, and
    NbeSemSumrecBranch.v ([cper_sum_eta]). C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import NbeSemId NbePlam NbeIdJPair NbeIdPart EvalSimilar NbeShiftLaws
  NbeSemS1indNe NbeKanIdPair NbeIdGlue NbeKanSumInj NbeReflectSum.

(** * The path where the cofibration holds *)

Lemma cper_idpath_const A a0 a1 E D x cf : cereg E -> cper (TId A a0 a1) E D x x -> cidp x cf ->
  forall s, sat s cf ->
  cper (TPath (ty_dshift A) a0 a1) (cenv_shift s E) (dcomp s D) (cidpath (comp_shift s x))
    (ceval (plam (tm_dshift a0)) (cenv_shift s E) (dcomp s D)).
Proof.
  intros G P X s Hs.
  pose proof (cper_reg _ _ _ _ _ P) as (Rx & _).
  assert (Gs : cereg (cenv_shift s E)) by apply cereg_shift, G.
  pose proof (cper_shift _ _ _ _ _ s G P) as Ps.
  destruct (proj2 (proj2 (cper_id_cstab _ _ _ _ _ _ _ G P s)) cf X) as (cf' & Xs & Ecf).
  destruct (cper_id_path _ _ _ _ _ _ _ _ Gs Ps Xs) as (_ & Pp).
  destruct (cper_id_elim _ _ _ _ _ _ _ G P) as (_ & Kx & _).
  (* Pointwise: the path at [r] after [σ] is [a0], since [cf] holds there. *)
  apply (cper_path_of_line _ _ _ _ _ _ _ _ Gs Pp (creg_eval _ _ _ Gs)); intros sigma r.
  assert (Hs' : sat sigma cf') by (apply Ecf, sat_csubst, sat_mono, Hs).
  pose proof (Kx x (fun n => n) s cf' (or_introl eq_refl) Xs sigma r Hs') as K.
  set (Es := cenv_shift sigma (cenv_shift s E)); set (Ds := dcomp sigma (dcomp s D)).
  assert (GE : cereg Es) by apply cereg_shift, Gs.
  refine (cper_r_eq _ _ _ _ _ _ GE (creg_papp _ _ (creg_shift _ _ (creg_eval _ _ _ Gs)))
    (comp_eq_papp _ _ r (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ Gs))) _).
  refine (cper_r_ccof _ _ _ _ _ _ GE (creg_papp _ _ (creg_eval _ _ _ GE))
    (ccof_sym _ _ (ccof_papp_plam _ _ _ r GE)) _).
  refine (cper_r_sim _ _ _ _ (ceval a0 Es (dcomp (dscons r Ds) dshift)) _ GE (creg_eval _ _ _ GE)
    (fun m => eval_dsubst_sim m a0 dshift _ _) _).
  apply (proj2 (cper_dshift _ _ _ r _ _ GE)).
  refine (cper_r_eq _ _ _ _ (ceval a0 Es Ds) _ GE (creg_eval _ _ _ GE)
    (comp_eq_eval a0 _ _ _ _ (ceenv_refl _) (seq_sym _ _ (Stages.dshift_seq r Ds))) _).
  assert (G2 : cereg (cenv_shift (dcomp sigma s) E)) by apply cereg_shift, G.
  assert (G2' : cereg (cenv_ren (fun n => n) (cenv_shift (dcomp sigma s) E))) by apply cereg_ren, G2.
  apply (cper_eenv _ _ _ _ _ _ _ G2' G2 (ceenv_ren_id _) (seq_refl _)) in K.
  apply (cper_eenv _ _ _ _ _ _ _ G2 GE (ceenv_sym _ _ (ceenv_shift_comp sigma s E G)) (dcomp_assoc _ _ _)) in K.
  refine (cper_ext _ _ _ _ _ _ _ GE
    (comp_eq_trans _ _ _ (comp_eq_papp _ _ r (comp_eq_idpath _ _ (fun m0 s0 => rd_ren_id _)))
       (comp_eq_papp _ _ r (comp_eq_idpath _ _ (comp_eq_sym _ _ (comp_eq_shift_comp sigma s x Rx)))))
    (comp_eq_eval _ _ _ _ _ (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_sym _ _ (ceenv_shift_comp sigma s E G)))
       (dcomp_assoc _ _ _))
    (creg_papp _ _ (creg_shift _ _ (creg_idpath _ (creg_shift _ _ Rx)))) (creg_eval _ _ _ GE) K).
Qed.

(** * η *)

Lemma cper_id_eta A a0 a1 E D x cf : cereg E -> cper (TId A a0 a1) E D x x -> cidp x cf ->
  cper (TId A a0 a1) E D (ceval (idpair cf (var 0)) (ccons (cidpath x) E) dvar) x.
Proof.
  intros G P X.
  pose proof (cper_reg _ _ _ _ _ P) as (Rx & _).
  assert (G1 : cereg (ccons (cidpath x) E)) by (apply cereg_ccons; [apply creg_idpath, Rx | exact G]).
  set (y := ceval (idpair cf (var 0)) (ccons (cidpath x) E) dvar).
  assert (Ry : creg y) by apply creg_eval, G1.
  (* The pair's path is [x]'s, at every renaming and stage. *)
  assert (CS : forall xi S, ccof (cidpath (cren xi (comp_shift S y))) (cidpath (cren xi (comp_shift S x)))).
  { intros xi S.
    assert (C0 : ccof (cidpath y) (cidpath x))
      by exact (ccof_trans _ _ _ (ccof_cidpath_idpair cf (var 0) _ dvar G1) (ccof_var 0 _ dvar G1)).
    exact (ccof_trans _ _ _ (ccof_comp_eq _ _ (cidpath_ren xi _))
      (ccof_trans _ _ _ (ccof_ren xi _ _ (ccof_shift S _ _ C0))
         (ccof_comp_eq _ _ (comp_eq_sym _ _ (cidpath_ren xi _))))). }
  pose proof P as (l & R & DT & _).
  destruct (cper_id_elim _ _ _ _ _ _ _ G P) as (Sx & Kx & Nx).
  pose proof (cper_id_cstab _ _ _ _ _ _ _ G P) as Tx.
  apply (proj2 (cper_id_iff l _ _ _ _ _ _ y x G DT)).
  split; [exact Ry | split; [exact Rx | split; [| split]]].
  - (* At each renaming and stage, both read pairs, the cofibrations
       those [cstab] relates. *)
    intros xi sigma.
    destruct (proj2 (proj2 (Tx sigma)) cf X) as (cf' & Xs & Ecf).
    pose proof (Sx xi sigma) as Sxs.
    assert (Mx : cmono (cren xi (comp_shift sigma x))) by apply creg_ren, creg_shift, Rx.
    destruct (id_at_path _ _ _ _ Sxs Mx Mx (cidp_ren _ _ _ Xs)) as (_ & Hp).
    assert (GE : cereg (cenv_ren xi (cenv_shift sigma E))) by apply cereg_ren, cereg_shift, G.
    split; [exact (cstab_ren _ _ (idpair_cstab _ _ _ _ sigma G1)) | split; [exact (proj1 Sxs) |]].
    left; exists (csubst (dcomp (dcomp dvar sigma) dvar) cf), cf'.
    split; [apply cidp_ren, idpair_cidp |]; split; [exact (cidp_ren _ _ _ Xs) |]; split.
    + intros s0; rewrite idpair_sat_iff, (Ecf s0), sat_csubst; apply sat_ext; intros n; reflexivity.
    + exact (cper_l_ccof _ _ _ _ _ _ GE (creg_idpath _ (creg_ren _ _ (creg_shift _ _ Ry)))
        (ccof_sym _ _ (CS xi sigma)) Hp).
  - (* Where the pair's cofibration holds, [x]'s does. *)
    intros d xi sigma cf0 [-> | ->] Hc s r Hs; [| exact (Kx x xi sigma cf0 (or_introl eq_refl) Hc s r Hs)].
    rewrite (idpair_cf _ _ _ _ _ _ G1 Hc), idpair_sat_iff in Hs.
    destruct (proj2 (proj2 (Tx sigma)) cf X) as (cf' & Xs & Ecf).
    assert (Hs' : sat s cf') by (apply Ecf, sat_csubst; revert Hs; apply sat_ext; intros n; reflexivity).
    pose proof (Kx x xi sigma cf' (or_introl eq_refl) Xs s r Hs') as K.
    assert (GE : cereg (cenv_ren xi (cenv_shift (dcomp s sigma) E))) by apply cereg_ren, cereg_shift, G.
    refine (cper_l_ccof _ _ _ _ _ _ GE (creg_papp _ _ (creg_idpath _ (creg_ren _ _ (creg_shift _ _ Ry))))
      (ccof_papp _ _ r (creg_idpath _ (creg_ren _ _ (creg_shift _ _ Rx)))
         (creg_idpath _ (creg_ren _ _ (creg_shift _ _ Ry))) (ccof_sym _ _ (CS xi (dcomp s sigma)))) K).
  - (* The pair reads no neutral. *)
    intros d xi sigma tau m A2 a02 a12 rho2 delta2 e [-> | ->] He.
    + exfalso; exact (cidp_cneut _ (proj1 (creg_shift sigma _ Ry)) _ e (idpair_cidp _ _ _ _ _)
        (cneut_shift_at _ _ _ _ _ _ _ Ry He)).
    + exact (Nx x xi sigma tau m A2 a02 a12 rho2 delta2 e (or_introl eq_refl) He).
Qed.
