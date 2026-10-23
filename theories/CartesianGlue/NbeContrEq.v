(** Two contractible types as equal closures in C2's completeness
    model: [Contractible(X)] and [Contractible(X')] are equal where [X]
    and [X'] are equal at every environment reached from the closures'
    by renamings and later stages. The clauses of Σ, Π and path types
    reach such environments two deep, so the hypothesis is stated over
    the environments reached ([kreach]). The contraction of an
    equivalence is read at the contractible closure of its fiber
    (NbeKanAlign.v's [ic_kan]).

    Source: Written here, for the definition of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([Contractible], p. 442),
    read in the completeness model of NbePer.v, as NbeFiberEq.v reads
    [HFiber].

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeKanContr, CartesianGlue.NbeFiberEq,
    CartesianGlue.Equivalences, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export NbeKanContr NbeFiberEq.
From Loquat.CartesianGlue Require Import Equivalences.

(** * Environments reached by renamings and later stages *)

(** [kreach E E' D E1 E1' D1]: the pair of environments [E1], [E1'] at
    [D1] is reached from [E], [E'] at [D] by renamings after later
    stages, and by later stages. *)
Inductive kreach (E E' : cenv) (D : stage) : cenv -> cenv -> stage -> Prop :=
  | kreach_refl : kreach E E' D E E' D
  | kreach_ren xi sigma E1 E1' D1 : kreach E E' D E1 E1' D1 ->
      kreach E E' D (cenv_ren xi (cenv_shift sigma E1)) (cenv_ren xi (cenv_shift sigma E1'))
        (dcomp sigma D1)
  | kreach_shift s E1 E1' D1 : kreach E E' D E1 E1' D1 ->
      kreach E E' D (cenv_shift s E1) (cenv_shift s E1') (dcomp s D1).

Lemma kreach_trans E E' D E1 E1' D1 E2 E2' D2 :
  kreach E E' D E1 E1' D1 -> kreach E1 E1' D1 E2 E2' D2 -> kreach E E' D E2 E2' D2.
Proof.
  intros K1 K2; induction K2; [exact K1 | apply kreach_ren; assumption | apply kreach_shift; assumption].
Qed.

Lemma kreach_ren1 E E' D xi sigma :
  kreach E E' D (cenv_ren xi (cenv_shift sigma E)) (cenv_ren xi (cenv_shift sigma E')) (dcomp sigma D).
Proof. apply kreach_ren, kreach_refl. Qed.

(** * The family of two contractible types *)

(** At related centres, the families of two contractible types are
    equal: Π types over the types renamed, into path types from the
    centre to the argument. *)
Lemma cteq_contr_fam X X' E E' D a a' : cereg E -> cereg E' ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq X E1 D1 X' E1' D1) ->
  cper X E D a a' ->
  cteq (TPi (ty_ren S X) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0))) (ccons a E) D
    (TPi (ty_ren S X') (TPath (ty_dshift (ty_ren S (ty_ren S X'))) (var 1) (var 0))) (ccons a' E') D.
Proof.
  intros G G' HX Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (GA : cereg (ccons a E)) by (apply cereg_ccons; [exact Ra | exact G]).
  assert (GA' : cereg (ccons a' E')) by (apply cereg_ccons; [exact Ra' | exact G']).
  assert (GK : forall xi sigma E0, cereg E0 -> cereg (cenv_ren xi (cenv_shift sigma E0)))
    by (intros; apply cereg_ren, cereg_shift; assumption).
  cbn [cteq ty_head]; split.
  - intros xi sigma.
    apply (proj2 (proj2 (cper_cteq_sim X) _ _ _ _ _ _ _ _ _ _ _ (GK xi sigma _ GA) (GK xi sigma _ G)
      (GK xi sigma _ GA') (GK xi sigma _ G') (cclo_sim_ty_ren X _ _ _ (fun m k => vsim_refl _))
      (cclo_sim_ty_ren X' _ _ _ (fun m k => vsim_refl _)))).
    exact (HX _ _ _ (kreach_ren1 _ _ _ _ _)).
  - intros xi sigma b b' Hb.
    set (E2 := cenv_ren xi (cenv_shift sigma (ccons a E))).
    set (E2' := cenv_ren xi (cenv_shift sigma (ccons a' E'))).
    set (E3 := cenv_ren xi (cenv_shift sigma E)).
    set (E3' := cenv_ren xi (cenv_shift sigma E')).
    assert (K3 : kreach E E' D E3 E3' (dcomp sigma D)) by apply kreach_ren1.
    destruct (cper_reg _ _ _ _ _ Hb) as (Rb & Rb').
    assert (GB : cereg (ccons b E2)) by (apply cereg_ccons; [exact Rb | exact (GK _ _ _ GA)]).
    assert (GB' : cereg (ccons b' E2')) by (apply cereg_ccons; [exact Rb' | exact (GK _ _ _ GA')]).
    assert (Hb3 : cper X E3 (dcomp sigma D) b b').
    { exact (proj1 (proj1 (cper_cteq_sim X) _ _ _ _ _ _ _ _ _ (GK _ _ _ GA) (GK _ _ _ G)
        (cclo_sim_ty_ren X _ _ _ (fun m k => vsim_refl _)) Rb Rb' Rb Rb' (csim_refl _) (csim_refl _)) Hb). }
    pose proof (cper_ren X _ _ _ _ xi (cereg_shift _ _ G) (cper_shift X _ _ _ _ sigma G Ha)) as Ha3.
    assert (HL : forall s r, cteq (ty_dshift (ty_ren S (ty_ren S X))) (cenv_shift s (ccons b E2))
       (dscons r (dcomp s (dcomp sigma D))) (ty_dshift (ty_ren S (ty_ren S X')))
       (cenv_shift s (ccons b' E2')) (dscons r (dcomp s (dcomp sigma D)))).
    { intros s r.
      apply (proj2 (proj2 (cper_cteq_sim X) _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GB)
        (cereg_shift _ _ (GK _ _ _ G)) (cereg_shift _ _ GB') (cereg_shift _ _ (GK _ _ _ G'))
        (cclo_sim_dshift_ren2 X _ _ _ r (fun m k => vsim_refl _))
        (cclo_sim_dshift_ren2 X' _ _ _ r (fun m k => vsim_refl _)))).
      exact (HX _ _ _ (kreach_shift _ _ _ _ _ _ _ K3)). }
    assert (HL0 : forall r, cteq (ty_dshift (ty_ren S (ty_ren S X))) (ccons b E2)
       (dscons r (dcomp sigma D)) (ty_dshift (ty_ren S (ty_ren S X'))) (ccons b' E2')
       (dscons r (dcomp sigma D))).
    { intros r.
      apply (proj2 (proj2 (cper_cteq_sim X) _ _ _ _ _ _ _ _ _ _ _ GB (GK _ _ _ G) GB' (GK _ _ _ G')
        (cclo_sim_dshift_ren2 X _ _ _ r (fun m k => vsim_refl _))
        (cclo_sim_dshift_ren2 X' _ _ _ r (fun m k => vsim_refl _)))).
      exact (HX _ _ _ K3). }
    cbn [cteq ty_head]; split; [exact HL | split; [exact (HL0 d0) | split; [exact (HL0 d1) | split]]].
    + (* the centre *)
      refine (cper_l_ccof _ _ _ (ccons b E2 1) _ _ GB (creg_eval _ _ _ GB)
        (ccof_sym _ _ (ccof_var 1 _ _ GB)) _).
      refine (cper_r_ccof _ _ _ _ (ccons b' E2' 1) _ GB (creg_eval _ _ _ GB')
        (ccof_sym _ _ (ccof_var 1 _ _ GB')) _).
      apply (proj2 (cper_dshift_ren2 X _ _ _ _ _ _ GB (GK _ _ _ G) (fun m k => vsim_refl _)
        (GB 1) (GB' 1))).
      exact Ha3.
    + (* the argument *)
      refine (cper_l_ccof _ _ _ (ccons b E2 0) _ _ GB (creg_eval _ _ _ GB)
        (ccof_sym _ _ (ccof_var 0 _ _ GB)) _).
      refine (cper_r_ccof _ _ _ _ (ccons b' E2' 0) _ GB (creg_eval _ _ _ GB')
        (ccof_sym _ _ (ccof_var 0 _ _ GB')) _).
      apply (proj2 (cper_dshift_ren2 X _ _ _ _ _ _ GB (GK _ _ _ G) (fun m k => vsim_refl _)
        (GB 0) (GB' 0))).
      exact Hb3.
Qed.

(** * Two contractible types *)

(** Two types equal at every environment reached from the closures'
    give equal contractible types. *)
Theorem cteq_contractible X X' E E' D : cereg E -> cereg E' ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq X E1 D1 X' E1' D1) ->
  cteq (contractible X) E D (contractible X') E' D.
Proof.
  intros G G' HX; unfold contractible; cbn [cteq ty_head].
  split; [exact (HX _ _ _ (kreach_refl _ _ _)) | split; [| split]].
  - intros a a' Ha; exact (cteq_contr_fam _ _ _ _ _ _ _ G G' HX Ha).
  - intros xi sigma; exact (HX _ _ _ (kreach_ren1 _ _ _ _ _)).
  - intros xi sigma a a' Ha.
    apply (cteq_contr_fam _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G))
      (cereg_ren _ _ (cereg_shift _ _ G'))); [| exact Ha].
    intros E1 E1' D1 K; exact (HX _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ (kreach_ren1 _ _ _ _ _) K)).
Qed.
