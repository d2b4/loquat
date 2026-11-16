(** The cases at Σ and path lines of the Kan predicate's induction over
    valid lines (GluingKanMotiveValid.v): GluingKanSigma.v's
    [gsig_parts_kan] and GluingKanPath.v's [gpath_parts_kan] from the
    motive over valid lines at the closure's parts
    ([gkan_motv_sigma_parts], [gkan_motv_path_parts]), each part's line
    valid. Unlike a Π line's parts (GluingKanMotiveValidPi.v), these sit
    at the line's own environment, at a later stage or under a dimension
    substitution, so their validity is read from the line's: validity
    holds at a later stage ([kvalid_shift]) and passes through a
    dimension substitution ([kvalid_ty_dsubst]); a valid Σ line has a
    valid domain and a valid family at each term related along its
    domain ([kvalid_sigma_dom], [kvalid_sigma_fam]), the term related at
    every renaming by NbeSubst.v's [cper_kripke] ([cper_sigma_arg]); and
    a valid path line has a valid line at every dimension
    ([kvalid_path_line]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingKanMotiveValidSigma.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export GluingKanMotiveValidPi.
From Loquat.CartesianTarget Require Import NbeKanInst NbeSemPath NbeRenLaws.

(** * Validity at a later stage and under a dimension substitution *)

Lemma kvalid_shift l A rho delta s : cereg rho -> kvalid l A rho delta ->
  kvalid l A (cenv_shift s rho) (dcomp s delta).
Proof.
  intros G W xi sigma.
  assert (G1 : cereg (cenv_ren xi (cenv_shift (dcomp sigma s) rho))) by reg.
  assert (G2 : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift s rho)))) by reg.
  assert (Q : ceenv (cenv_ren xi (cenv_shift (dcomp sigma s) rho)) (cenv_ren xi (cenv_shift sigma (cenv_shift s rho)))).
  { intros k; apply comp_eq_ren, comp_eq_sym, (ceenv_shift_comp _ _ _ G). }
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G2 G2 Q (dcomp_assoc _ _ _) Q (dcomp_assoc _ _ _) (W xi (dcomp sigma s))).
Qed.

Lemma kvalid_ty_dsubst l A zeta rho delta : cereg rho -> kvalid l A rho (dcomp delta zeta) ->
  kvalid l (ty_dsubst zeta A) rho delta.
Proof.
  intros G W xi sigma.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by reg.
  apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G1 G1)).
  pose proof (seq_sym _ _ (dcomp_assoc sigma delta zeta)) as S.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G1 G1 (ceenv_refl _) S (ceenv_refl _) S (W xi sigma)).
Qed.

(** The motive over valid lines at equal environments and stages. *)
Lemma gkan_motv_eenv l X E D E' D' : cereg E -> cereg E' -> ceenv E E' -> seq D D' ->
  gkan_motv l X E D -> gkan_motv l X E' D'.
Proof.
  intros GE GE' QE QD M A rho delta G W C.
  apply M; [exact G | exact W |].
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 GE' G1 GE (ceenv_refl _) (seq_refl _) (ceenv_sym _ _ QE) (seq_sym _ _ QD) C).
Qed.

(** * At a Σ line *)

Lemma kvalid_sigma_dom l A1 B1 E D : cereg E -> kvalid l (TSigma A1 B1) E D -> kvalid l A1 E D.
Proof.
  intros G W xi sigma.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma E))) by reg.
  exact (proj1 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G1 G1 (W xi sigma))).
Qed.

(** A term related along a line's domain at every stage is related at every renaming and stage
    of the line's environment, by [cper_kripke] at the derivation the line's validity gives. *)
Lemma cper_sigma_arg l A1 B1 u rho delta : cereg rho -> kvalid l (TSigma A1 B1) (cenv_shift dshift rho) (dup delta) ->
  (forall s x, let E := cenv_shift s rho in let D := dscons x (dcomp s delta) in
      cper A1 E D (ceval u E D) (ceval u E D)) ->
  forall xi sigma, let E' := cenv_ren xi (cenv_shift sigma (cenv_shift dshift rho)) in
    cper A1 E' (dcomp sigma (dup delta)) (ceval u E' (dcomp sigma (dup delta))) (ceval u E' (dcomp sigma (dup delta))).
Proof.
  intros G W Hu xi sigma E'.
  set (s := dcomp sigma dshift).
  set (E0 := cenv_shift sigma (cenv_shift dshift rho)).
  assert (G0 : cereg E0) by (unfold E0; reg).
  assert (Gs : cereg (cenv_shift s rho)) by reg.
  assert (Q : ceenv (cenv_shift s rho) E0) by exact (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)).
  assert (S1 : seq (dscons (sigma 0) (dcomp s delta)) (dcomp sigma (dup delta))).
  { intros [| n]; unfold s, dcomp, dup, dshift; cbn; rewrite ?dsubst_comp; reflexivity. }
  pose proof (Hu s (sigma 0)) as H; cbv zeta in H.
  apply (cper_eenv _ _ _ _ _ _ _ Gs G0 Q S1) in H.
  set (c := ceval u E0 (dcomp sigma (dup delta))).
  assert (Rc : creg c) by (apply creg_eval, G0).
  pose proof (comp_eq_eval u _ _ _ _ Q S1) as Qc.
  apply (cper_ext _ _ _ _ _ _ _ G0 Qc Qc Rc Rc) in H.
  assert (G1 : cereg E') by (unfold E'; reg).
  destruct (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G1 G1 (W xi sigma)) as (TA & _).
  pose proof (cper_ren_at _ _ _ _ xi _ _ _ _ _ G0 G1 Rc Rc TA H) as H1.
  assert (Rc' : creg (ceval u E' (dcomp sigma (dup delta)))) by (apply creg_eval, G1).
  exact (cper_ext _ _ _ _ _ _ _ G1 (comp_eq_ren_eval _ _ _ _) (comp_eq_ren_eval _ _ _ _) Rc' Rc' H1).
Qed.

Lemma kvalid_sigma_fam l A1 B1 u E D : cereg E -> kvalid l (TSigma A1 B1) E D ->
  (forall xi sigma, let E' := cenv_ren xi (cenv_shift sigma E) in
     cper A1 E' (dcomp sigma D) (ceval u E' (dcomp sigma D)) (ceval u E' (dcomp sigma D))) ->
  kvalid l (ty_subst1 u B1) E D.
Proof.
  intros G W Hu xi sigma.
  set (E' := cenv_ren xi (cenv_shift sigma E)).
  assert (G1 : cereg E') by (unfold E'; reg).
  set (c := ceval u E' (dcomp sigma D)).
  assert (Rc : creg c) by (apply creg_eval, G1).
  assert (GcE : cereg (ccons c E')) by (apply cereg_ccons; [exact Rc | exact G1]).
  destruct (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G1 G1 (W xi sigma)) as (_ & TB).
  pose proof (cteq_subst1_inst l u B1 E' (dcomp sigma D) G1 (TB c c (Hu xi sigma))) as K.
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ G1 GcE G1 K (cteq_sym _ _ _ _ _ _ _ G1 GcE K)).
Qed.

(** The motive over valid lines at a Σ closure's domain and family gives what the case at Σ
    reads of a valid line equal to it. *)
Theorem gkan_motv_sigma_parts l A1 B1 X1 Y1 rho delta E D : cereg rho -> cereg E ->
  (forall xi sigma, gkan_motv l X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)) ->
  (forall xi sigma c, cper X1 (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) c c ->
     gkan_motv l Y1 (ccons c (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)) ->
  kvalid l (TSigma A1 B1) (cenv_shift dshift rho) (dup delta) ->
  cteq l (TSigma A1 B1) (cenv_shift dshift rho) (dup delta) (TSigma X1 Y1) E D ->
  gsig_parts_kan l A1 B1 rho delta.
Proof.
  intros G GE IA IB W C.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  destruct (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G1 GE C) as (TA & TB).
  pose proof (kvalid_sigma_dom _ _ _ _ _ G1 W) as WA.
  assert (IA0 : gkan_motv l X1 E D).
  { refine (gkan_motv_eenv _ _ _ _ _ _ _ GE (ceenv_ren_id_shift _ GE) _ (IA (fun n => n) dvar)); [reg | apply dcomp_id_l]. }
  cbv zeta; split; [exact (IA0 A1 rho delta G WA TA) | split].
  - (* The filler's line. *)
    intros s.
    set (sg := dup (dcomp s dshift)).
    assert (GsE : cereg (cenv_shift sg E)) by reg.
    assert (M : gkan_motv l X1 (cenv_shift sg E) (dcomp sg D)).
    { refine (gkan_motv_eenv _ _ _ _ _ _ _ GsE (ceenv_ren_id _) (seq_refl _) (IA (fun n => n) sg)); reg. }
    assert (Gx : cereg (cenv_shift dshift (cenv_shift s (cenv_shift dshift rho)))) by reg.
    assert (Gs1 : cereg (cenv_shift sg (cenv_shift dshift rho))) by reg.
    assert (S1 : seq (dcomp sg (dup delta)) (dcomp (dup (dcomp s (dup delta))) (dup dshift))).
    { intros [| n]; unfold sg, dcomp, dup, dshift; cbn; rewrite ?dsubst_comp; reflexivity. }
    apply M; [reg | |].
    + apply kvalid_ty_dsubst; [exact Gx |].
      exact (kvalid_eenv _ _ _ _ _ _ Gs1 Gx (ceenv_fill_shift _ _ G) S1 (kvalid_shift _ _ _ _ sg G1 WA)).
    + rewrite <- (ty_dsubst_id X1).
      apply (proj2 (cteq_ty_dsubst l A1 X1 (dup dshift) dvar _ _ _ _ Gx GsE)).
      exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs1 GsE Gx GsE (ceenv_fill_shift _ _ G) S1 (ceenv_refl _)
        (seq_sym _ _ (dcomp_id_r _)) (cteq_shift _ _ _ _ _ _ _ sg G1 GE TA)).
  - (* The second components' line, over a term related along the line. *)
    intros u Hu.
    set (Eg := cenv_shift dshift rho) in *.
    set (c := ceval u Eg (dup delta)).
    assert (Hc : cper A1 Eg (dup delta) c c) by exact (Hu dshift (dvar 0)).
    assert (Rc : creg c) by (apply creg_eval, G1).
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ c c G1 GE TA) Hc) as HX.
    assert (GE1 : cereg (cenv_ren (fun n => n) (cenv_shift dvar E))) by reg.
    assert (GcE : cereg (ccons c E)) by (apply cereg_ccons; [exact Rc | exact GE]).
    assert (GcE1 : cereg (ccons c (cenv_ren (fun n => n) (cenv_shift dvar E)))) by (apply cereg_ccons; [exact Rc | exact GE1]).
    pose proof (cper_eenv _ _ _ _ _ _ _ GE GE1 (ceenv_sym _ _ (ceenv_ren_id_shift _ GE)) (seq_sym _ _ (dcomp_id_l _)) HX) as HX'.
    pose proof (kvalid_sigma_fam _ _ _ u _ _ G1 W (cper_sigma_arg _ _ _ _ _ _ G W Hu)) as Wu.
    refine (gkan_motv_eenv _ _ _ _ _ _ GcE1 GcE _ (dcomp_id_l _) (IB (fun n => n) dvar c HX') _ _ _ G Wu _).
    { apply ceenv_ccons; [apply comp_eq_refl | exact (ceenv_ren_id_shift _ GE)]. }
    assert (GcEg : cereg (ccons c Eg)) by (apply cereg_ccons; [exact Rc | exact G1]).
    pose proof (TB c c Hc) as K.
    exact (cteq_trans _ _ _ _ _ _ _ _ _ _ G1 GcEg GcE
      (cteq_subst1_inst l u B1 Eg (dup delta) G1 (cteq_refl _ _ _ _ _ _ _ GcEg GcE K)) K).
Qed.

(** * At a path line *)

Lemma kvalid_path_line l A a0 a1 rho delta : cereg rho -> kvalid l (TPath A a0 a1) rho delta ->
  forall r, kvalid l A rho (dscons r delta).
Proof.
  intros G W r xi sigma.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by reg.
  pose proof (cteq_path_line _ _ _ _ _ _ _ _ _ _ _ (dsubst sigma r) G1 G1 (W xi sigma)) as T.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G1 G1 (ceenv_refl _) _ (ceenv_refl _) _ T);
    intros [| n]; reflexivity.
Qed.

(** The motive over valid lines at a path closure's line, at every stage and dimension, gives
    what the case at path types reads of a valid line equal to it. *)
Theorem gkan_motv_path_parts l A1 a0 a1 X1 b0 b1 rho delta E D : cereg rho -> cereg E ->
  (forall sigma r, gkan_motv l X1 (cenv_shift sigma E) (dscons r (dcomp sigma D))) ->
  kvalid l (TPath A1 a0 a1) (cenv_shift dshift rho) (dup delta) ->
  cteq l (TPath A1 a0 a1) (cenv_shift dshift rho) (dup delta) (TPath X1 b0 b1) E D ->
  gpath_parts_kan l A1 rho delta.
Proof.
  intros G GE IA W C s.
  assert (G1 : cereg (cenv_shift dshift rho)) by reg.
  set (sg := dup (dcomp s dshift)).
  assert (GsE : cereg (cenv_shift sg E)) by reg.
  assert (Gx : cereg (cenv_shift dshift (cenv_shift s (cenv_shift dshift rho)))) by reg.
  assert (Gs1 : cereg (cenv_shift sg (cenv_shift dshift rho))) by reg.
  assert (S1 : seq (dscons (dsubst dshift (s 0)) (dcomp sg (dup delta))) (dcomp (dup (dcomp s (dup delta))) dswap)).
  { intros [| [| n]]; unfold sg, dcomp, dup, dshift, dswap; cbn; rewrite ?dsubst_comp; reflexivity. }
  apply (IA sg (dsubst dshift (s 0))); [reg | |].
  - apply kvalid_ty_dsubst; [exact Gx |].
    pose proof (kvalid_path_line _ _ _ _ _ _ Gs1 (kvalid_shift _ _ _ _ sg G1 W) (dsubst dshift (s 0))) as WL.
    exact (kvalid_eenv _ _ _ _ _ _ Gs1 Gx (ceenv_fill_shift _ _ G) S1 WL).
  - rewrite <- (ty_dsubst_id X1).
    apply (proj2 (cteq_ty_dsubst l A1 X1 dswap dvar _ _ _ _ Gx GsE)).
    pose proof (cteq_path_line _ _ _ _ _ _ _ _ _ _ _ (dsubst dshift (s 0)) Gs1 GsE
      (cteq_shift _ _ _ _ _ _ _ sg G1 GE C)) as T.
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs1 GsE Gx GsE (ceenv_fill_shift _ _ G) S1 (ceenv_refl _)
      (seq_sym _ _ (dcomp_id_r _)) T).
Qed.
