(** Two contractible types as equal closures in C4's completeness model
    (C4's Norm, part (n3d8g7a2), docs/plans/c4-norm.md):
    [Contractible(X)] and [Contractible(X')] are equal where [X] and
    [X'] are equal at every environment reached from the closures' by
    renamings and later stages. The clauses of Σ, Π and path types
    reach such environments two deep, so the hypothesis is stated over
    the environments reached (NbeReach.v's [kreach]). The contraction
    of an equivalence is read at the contractible closure of its fiber.

    Source: Written here, following C3's NbeContrEq.v
    (CartesianCircle), with a level on [cteq] and C4's relations: the
    closures are built from [teq_sigma], [teq_pi] and [teq_path]
    (NbePer.v) at the relations [cper] at the left closures
    (NbePerLeft.v's [cteq_cper]), as NbeFiberEq.v builds fibers, with
    reflection by [creflect_rel_lvl]; the renamed types are read by
    [cteq_ty_ren_l] and [cteq_ty_ren_r] and the renamed centre moved by
    [cper_kripke], where C3 reads them by similar closures and moves it
    by [cper_ren]. C3's file follows C2's NbeContrEq.v (CartesianGlue),
    written for the definition of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 ([Contractible], p. 442).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReach,
    CartesianUniverses.NbeFiberEq, CartesianUniverses.NbePerLeft,
    CartesianUniverses.NbeSemS1indNe, CartesianUniverses.NbeSubst,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.Equivalences.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeReach NbeFiberEq.
From Loquat.CartesianUniverses Require Import NbePerLeft NbeSemS1indNe NbeSubst NbeSubstWk
  Equivalences.

(** * The family of two contractible types *)

(** At related centres, the families of two contractible types are
    equal: Π types over the types renamed, into path types from the
    centre to the argument. *)
Lemma cteq_contr_fam l X X' E E' D a a' : cereg E -> cereg E' ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq l X E1 D1 X' E1' D1) ->
  cper X E D a a' ->
  cteq l (TPi (ty_ren S X) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0))) (ccons a E) D
    (TPi (ty_ren S X') (TPath (ty_dshift (ty_ren S (ty_ren S X'))) (var 1) (var 0))) (ccons a' E') D.
Proof.
  intros G G' HX Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (GA : cereg (ccons a E)) by (apply cereg_ccons; [exact Ra | exact G]).
  assert (GA' : cereg (ccons a' E')) by (apply cereg_ccons; [exact Ra' | exact G']).
  assert (GK : forall xi sigma E0, cereg E0 -> cereg (cenv_ren xi (cenv_shift sigma E0)))
    by (intros; apply cereg_ren, cereg_shift; assumption).
  set (P := TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0)).
  assert (HD : forall xi sigma, cteq l (ty_ren S X) (cenv_ren xi (cenv_shift sigma (ccons a E)))
    (dcomp sigma D) (ty_ren S X') (cenv_ren xi (cenv_shift sigma (ccons a' E'))) (dcomp sigma D)).
  { intros xi sigma.
    apply (cteq_ty_ren_l _ _ _ _ _ _ _ _ (GK _ _ _ GA) (GK _ _ _ GA')).
    apply (cteq_ty_ren_r _ _ _ _ _ _ _ _ (GK _ _ _ G) (GK _ _ _ GA')).
    exact (HX _ _ _ (kreach_ren1 _ _ _ _ _)). }
  assert (HC : forall xi sigma b b',
    cper (ty_ren S X) (cenv_ren xi (cenv_shift sigma (ccons a E))) (dcomp sigma D) b b' ->
    cteq l P (ccons b (cenv_ren xi (cenv_shift sigma (ccons a E)))) (dcomp sigma D)
      (TPath (ty_dshift (ty_ren S (ty_ren S X'))) (var 1) (var 0))
      (ccons b' (cenv_ren xi (cenv_shift sigma (ccons a' E')))) (dcomp sigma D)).
  { intros xi sigma b b' Hb.
    set (E2 := cenv_ren xi (cenv_shift sigma (ccons a E))).
    set (E2' := cenv_ren xi (cenv_shift sigma (ccons a' E'))).
    assert (K3 : kreach E E' D (cenv_ren xi (cenv_shift sigma E)) (cenv_ren xi (cenv_shift sigma E'))
      (dcomp sigma D)) by apply kreach_ren1.
    destruct (cper_reg _ _ _ _ _ Hb) as (Rb & Rb').
    assert (GB : cereg (ccons b E2)) by (apply cereg_ccons; [exact Rb | exact (GK _ _ _ GA)]).
    assert (GB' : cereg (ccons b' E2')) by (apply cereg_ccons; [exact Rb' | exact (GK _ _ _ GA')]).
    assert (Hb3 : cper X (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) b b')
      by exact (proj1 (cper_ty_ren X S _ _ _ _ (GK _ _ _ GA)) Hb).
    assert (Ha3 : cper X (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D)
      (cren xi (comp_shift sigma a)) (cren xi (comp_shift sigma a')))
      by exact (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G (GK _ _ _ G') (HX _ _ _ K3) Ha).
    (* the lines, at the closures' environments and their later stages *)
    assert (HL : forall s, cteq l (ty_ren S X) (cenv_shift s E2) (dcomp s (dcomp sigma D))
      (ty_ren S X') (cenv_shift s E2') (dcomp s (dcomp sigma D))).
    { intros s.
      apply (cteq_ty_ren_l _ _ _ _ _ _ _ _ (cereg_shift _ _ (GK _ _ _ GA))
        (cereg_shift _ _ (GK _ _ _ GA'))).
      apply (cteq_ty_ren_r _ _ _ _ _ _ _ _ (cereg_shift _ _ (GK _ _ _ G))
        (cereg_shift _ _ (GK _ _ _ GA'))).
      exact (HX _ _ _ (kreach_shift _ _ _ s _ _ _ K3)). }
    eexists; eapply teq_path with
      (RA := fun s r => cper (ty_dshift (ty_ren S (ty_ren S X))) (cenv_shift s (ccons b E2))
        (dscons r (dcomp s (dcomp sigma D))))
      (RA0 := cper (ty_dshift (ty_ren S (ty_ren S X))) (ccons b E2) (dscons d0 (dcomp sigma D)))
      (RA1 := cper (ty_dshift (ty_ren S (ty_ren S X))) (ccons b E2) (dscons d1 (dcomp sigma D))).
    - intros s r; apply cteq_cper; [apply cereg_shift, GB | apply cereg_shift, GB' |].
      apply cteq_dshift_ren2; [apply cereg_shift, GB | apply cereg_shift, GB' | exact (HL s)].
    - apply cteq_cper; [exact GB | exact GB' |].
      apply cteq_dshift_ren2; [exact GB | exact GB' | exact (HD xi sigma)].
    - apply cteq_cper; [exact GB | exact GB' |].
      apply cteq_dshift_ren2; [exact GB | exact GB' | exact (HD xi sigma)].
    - (* the centre *)
      apply (cper_dshift _ _ _ _ _ _ GB), (proj2 (cper_ty_ren _ S _ _ _ _ GB)).
      refine (cper_l_ccof _ _ _ (ccons b E2 1) _ _ (GK _ _ _ GA) (creg_eval _ _ _ GB)
        (ccof_sym _ _ (ccof_var 1 _ _ GB)) _).
      refine (cper_r_ccof _ _ _ _ (ccons b' E2' 1) _ (GK _ _ _ GA) (creg_eval _ _ _ GB')
        (ccof_sym _ _ (ccof_var 1 _ _ GB')) _).
      exact (proj2 (cper_ty_ren X S _ _ _ _ (GK _ _ _ GA)) Ha3).
    - (* the argument *)
      apply (cper_dshift _ _ _ _ _ _ GB), (proj2 (cper_ty_ren _ S _ _ _ _ GB)).
      refine (cper_l_ccof _ _ _ (ccons b E2 0) _ _ (GK _ _ _ GA) (creg_eval _ _ _ GB)
        (ccof_sym _ _ (ccof_var 0 _ _ GB)) _).
      refine (cper_r_ccof _ _ _ _ (ccons b' E2' 0) _ (GK _ _ _ GA) (creg_eval _ _ _ GB')
        (ccof_sym _ _ (ccof_var 0 _ _ GB')) _).
      exact Hb.
    - apply releq_refl. }
  eexists; eapply teq_pi with
    (RA := fun xi sigma => cper (ty_ren S X) (cenv_ren xi (cenv_shift sigma (ccons a E))) (dcomp sigma D))
    (RB := fun xi sigma b b' =>
      cper P (ccons b (cenv_ren xi (cenv_shift sigma (ccons a E)))) (dcomp sigma D)).
  - intros xi sigma; exact (cteq_cper _ _ _ _ _ _ _ (GK _ _ _ GA) (GK _ _ _ GA') (HD xi sigma)).
  - intros xi sigma b b' Hb; destruct (cper_reg _ _ _ _ _ Hb) as (Rb & Rb').
    apply cteq_cper; [apply cereg_ccons; [exact Rb | exact (GK _ _ _ GA)] |
      apply cereg_ccons; [exact Rb' | exact (GK _ _ _ GA')] | exact (HC _ _ _ _ Hb)].
  - apply releq_refl.
Qed.

(** * Two contractible types *)

(** Two types equal at every environment reached from the closures'
    give equal contractible types. *)
Theorem cteq_contractible l X X' E E' D : cereg E -> cereg E' ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq l X E1 D1 X' E1' D1) ->
  cteq l (contractible X) E D (contractible X') E' D.
Proof.
  intros G G' HX; unfold contractible.
  assert (GK : forall xi sigma E0, cereg E0 -> cereg (cenv_ren xi (cenv_shift sigma E0)))
    by (intros; apply cereg_ren, cereg_shift; assumption).
  set (Q := TPi (ty_ren S X) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0))).
  assert (HQ : forall xi sigma a a', cper X (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) a a' ->
    teq l Q (ccons a (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)
      (TPi (ty_ren S X') (TPath (ty_dshift (ty_ren S (ty_ren S X'))) (var 1) (var 0)))
      (ccons a' (cenv_ren xi (cenv_shift sigma E'))) (dcomp sigma D)
      (cper Q (ccons a (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D))).
  { intros xi sigma a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    apply cteq_cper; [apply cereg_ccons; [exact Ra | apply GK, G] |
      apply cereg_ccons; [exact Ra' | apply GK, G'] |].
    apply (cteq_contr_fam _ _ _ _ _ _ _ _ (GK _ _ _ G) (GK _ _ _ G')); [| exact Ha].
    intros E1 E1' D1 K; exact (HX _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ (kreach_ren1 _ _ _ _ _) K)). }
  eexists; eapply teq_sigma with
    (RA0 := cper X E D) (RB0 := fun a a' => cper Q (ccons a E) D)
    (RA := fun xi sigma => cper X (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D))
    (RB := fun xi sigma a a' => cper Q (ccons a (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)).
  - exact (cteq_cper _ _ _ _ _ _ _ G G' (HX _ _ _ (kreach_refl _ _ _))).
  - intros a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    apply cteq_cper; [apply cereg_ccons; [exact Ra | exact G] | apply cereg_ccons; [exact Ra' | exact G'] |].
    exact (cteq_contr_fam _ _ _ _ _ _ _ _ G G' HX Ha).
  - intros xi sigma; exact (cteq_cper _ _ _ _ _ _ _ (GK _ _ _ G) (GK _ _ _ G')
      (HX _ _ _ (kreach_ren1 _ _ _ _ _))).
  - exact HQ.
  - intros xi sigma a a' Ha e' He; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (GK _ _ _ G))
      (cereg_ccons _ _ Ra' (GK _ _ _ G')) He (HQ _ _ _ _ Ha)).
  - apply releq_refl.
Qed.
