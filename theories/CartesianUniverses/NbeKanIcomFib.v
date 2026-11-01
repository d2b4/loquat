(** The fiber of an element of a Glue type in C4's completeness model
    (C4's Norm, part (n3d8g5e1), docs/plans/c4-norm.md): a pair of a
    first component and the path abstraction of a computation from the
    function at it to [v] is related at the fiber, and so is the
    paper's [glue_to_fiber(g)] where the cofibration holds. The
    incoherent composition reads its premises of weak glue from these
    in NbeKanIcomW.v.

    Source: Written here, following C3's NbeKanIcomFib.v
    (CartesianCircle), with C4's relation at Σ, read from a derivation
    of the fiber type ([cper_sigma_intro], NbeKanSigmaLaws.v), which
    asks also each side's second projection at a first projection
    related to its own, under every renaming and stage. A pair's is its
    path, related at the family's instance at its first component and,
    by [cper_kripke], under the renaming and stage; the fiber type
    equal to itself is asked where C3 asks [B]. C3's file follows C2's
    NbeKanIcomFib.v (CartesianGlue) and C2's OpenWeakGlue.v
    ([ocomp_icom_glue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([icom], p. 449).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanIcomTube,
    CartesianUniverses.NbePlam, CartesianUniverses.NbeSemSigma,
    CartesianUniverses.NbeSemSigmaRel, CartesianUniverses.NbeKanSigmaLaws,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeKanFiber,
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeBeta,
    CartesianUniverses.NbeNeUnglue, CartesianUniverses.NbeGlueEval,
    CartesianUniverses.NbeSubst, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeCofReadings,
    CartesianUniverses.NbeSimClo, CartesianUniverses.ComGlue,
    CartesianUniverses.NbeSemS1indNe, CartesianUniverses.SyntaxLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeKanIcomTube.
From Loquat.CartesianUniverses Require Import NbePlam NbeSemSigma NbeSemSigmaRel NbeKanSigmaLaws
  NbeKanFill NbeKanFiber NbeSemPath NbeBeta NbeNeUnglue NbeGlueEval NbeSubst NbeSubstWk NbeSemDsubst
  NbeCofReadings NbeSimClo NbeSemS1indNe ComGlue SyntaxLaws.
Import ListNotations.

(** The family of the fiber of [F] over [v]. *)
Local Notation fpath B F v :=
  (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)).

(** * The path of a fiber from its parts *)

(** A shifted path abstraction at a dimension is its body. *)
Lemma cper_l_dplam Y E0 D0 d u E D r : cereg E0 -> cereg E -> creg d ->
  cper Y E0 D0 (ceval u E D) d ->
  cper Y E0 D0 (cpapp (ceval (plam (tm_dshift u)) E D) r) d.
Proof.
  intros G0 G Rd P.
  refine (cper_l_ccof _ _ _ _ _ _ G0 (creg_papp _ _ (creg_eval _ _ _ G))
    (ccof_sym _ _ (ccof_papp_plam _ _ _ _ G)) _).
  exact (proj2 (cper_l_dsubst _ _ _ _ u dshift E (dscons r D) D G0 G Rd (fun n => eq_refl)) P).
Qed.

(** The path abstractions of computations related at every later
    stage, from [F] at [Y] to [v], are related at the family of the
    fiber at [Y]. *)
Lemma cper_fiber_path l B F v u u' Y E E' D : cereg E -> cereg E' -> creg Y ->
  cteq l (fpath B F v) (ccons Y E) D (fpath B F v) (ccons Y E) D ->
  (forall sigma, cper B (cenv_shift sigma E) (dcomp sigma D)
     (ceval u (cenv_shift sigma E) (dcomp sigma D)) (ceval u' (cenv_shift sigma E') (dcomp sigma D))) ->
  cper B E D (ceval u E D) (capp (ceval F E D) Y) ->
  cper B E D (ceval u' E' D) (capp (ceval F E D) Y) ->
  cper B E D (ceval u E D) (ceval v E D) -> cper B E D (ceval u' E' D) (ceval v E D) ->
  cper (fpath B F v) (ccons Y E) D (ceval (plam (tm_dshift u)) E D) (ceval (plam (tm_dshift u')) E' D).
Proof.
  intros G G' RY (R & DR) Hu H0 H0' H1 H1'.
  assert (GY : cereg (ccons Y E)) by (apply cereg_ccons; [exact RY | exact G]).
  apply (proj2 (cper_path_iff _ _ _ _ _ _ _ _ _ GY DR)).
  assert (Rv : forall t, creg (ceval t (ccons Y E) D)) by (intros t; apply creg_eval, GY).
  assert (Sren : forall w, csim (ceval (tm_ren S w) (ccons Y E) D) (ceval w E D)).
  { intros w; apply csim_eval; intros m; exists S, dvar; rewrite tm_dsubst_id.
    split; [reflexivity | split; [intros i; reflexivity | intros k; apply vsim_refl]]. }
  assert (RF : creg (ceval F E D)) by (apply creg_eval, G).
  (* [F] applied to [Y] is [F] renamed applied to the variable *)
  assert (EF : forall c, creg c -> cper B E D c (capp (ceval F E D) Y) ->
                 cper B E D c (ceval (app (tm_ren S F) (var 0)) (ccons Y E) D)).
  { intros c Rc P.
    refine (cper_r_ccof _ _ _ _ _ _ G (Rv _) (ccof_sym _ _ (ccof_eval_app _ _ _ _ GY)) _).
    refine (cper_r_ccof _ _ _ _ (capp (ceval (tm_ren S F) (ccons Y E) D) Y) _ G
      (creg_app _ _ (Rv _) (Rv _)) _ _).
    - apply ccof_app; [apply Rv | apply Rv | exact RY | apply Rv | apply ccof_refl |
        apply ccof_sym, (ccof_var 0 _ _ GY)].
    - exact (proj2 (cper_csim_iff B E D c (capp (ceval (tm_ren S F) (ccons Y E) D) Y) c _ G Rc
        (creg_app _ _ (Rv _) RY) Rc (creg_app _ _ RF RY) (csim_refl c)
        (csim_capp _ _ _ _ (Sren F) (csim_refl _))) P). }
  assert (Sp : forall c c' r, cper B E D c c' -> cper (ty_dshift (ty_ren S B)) (ccons Y E) (dscons r D) c c')
    by (intros c c' r P; apply (proj2 (cper_dshift _ _ D r c c' GY)), (proj2 (cper_ty_ren B S _ _ _ _ GY)), P).
  assert (Sv : forall c, creg c -> cper B E D c (ceval v E D) ->
                 cper B E D c (ceval (tm_ren S v) (ccons Y E) D))
    by (intros c Rc; exact (proj2 (cper_csim_iff _ _ _ _ _ _ _ G Rc (Rv _) Rc
          (creg_eval _ _ _ G) (csim_refl _) (Sren v)))).
  assert (Ru : creg (ceval u E D)) by (apply creg_eval, G).
  assert (Ru' : creg (ceval u' E' D)) by (apply creg_eval, G').
  split; [apply creg_eval, G | split; [apply creg_eval, G' | split; [| split; [| split; [| split]]]]].
  - intros sigma r.
    assert (GS : cereg (cenv_shift sigma (ccons Y E))) by (apply cereg_shift, GY).
    apply cper_plam_line; [exact GS | exact G | exact G' |].
    apply (proj2 (cper_l_dsubst _ _ _ _ u dshift _ _ (dcomp sigma D) GS (cereg_shift _ _ G)
      (creg_eval _ _ _ (cereg_shift _ _ G')) (fun n => eq_refl))).
    apply (proj2 (cper_r_dsubst _ _ _ _ u' dshift _ _ (dcomp sigma D) GS (cereg_shift _ _ G')
      (creg_eval _ _ _ (cereg_shift _ _ G)) (fun n => eq_refl))).
    apply (proj2 (cper_dshift _ _ _ r _ _ GS)), (proj2 (cper_ty_ren B S _ _ _ _ GS)).
    exact (Hu sigma).
  - apply cper_l_dplam; [exact GY | exact G | apply Rv |]; exact (Sp _ _ _ (EF _ Ru H0)).
  - apply cper_l_dplam; [exact GY | exact G' | apply Rv |]; exact (Sp _ _ _ (EF _ Ru' H0')).
  - apply cper_l_dplam; [exact GY | exact G | apply Rv |]; exact (Sp _ _ _ (Sv _ Ru H1)).
  - apply cper_l_dplam; [exact GY | exact G' | apply Rv |]; exact (Sp _ _ _ (Sv _ Ru' H1')).
Qed.

(** * A pair with a path abstraction *)

(** A pair of related first components [g] and the path abstractions
    of computations [u] related at every later stage, from [F] at [g]
    to [v], is related at the fiber of [F] over [v]. *)
Lemma cper_fiber_pair l T B F v g g' u u' E E' D : cereg E -> cereg E' ->
  cteq l (hfiber T B F v) E D (hfiber T B F v) E D ->
  cper T E D (ceval g E D) (ceval g' E' D) ->
  (forall sigma, cper B (cenv_shift sigma E) (dcomp sigma D)
     (ceval u (cenv_shift sigma E) (dcomp sigma D)) (ceval u' (cenv_shift sigma E') (dcomp sigma D))) ->
  cper B E D (ceval u E D) (capp (ceval F E D) (ceval g E D)) ->
  cper B E D (ceval u' E' D) (capp (ceval F E D) (ceval g E D)) ->
  cper B E D (ceval u E D) (ceval v E D) -> cper B E D (ceval u' E' D) (ceval v E D) ->
  cper (hfiber T B F v) E D (ceval (pair g (plam (tm_dshift u))) E D)
    (ceval (pair g' (plam (tm_dshift u'))) E' D).
Proof.
  intros G G' HS Hg Hu H0 H0' H1 H1'.
  set (w := plam (tm_dshift u)) in *; set (w' := plam (tm_dshift u')) in *.
  set (gE := ceval g E D).
  assert (Rg : creg gE) by (apply creg_eval, G).
  assert (GgE : cereg (ccons gE E)) by (apply cereg_ccons; [exact Rg | exact G]).
  (* the paths related at the family at [g] *)
  assert (SN : cper (fpath B F v) (ccons gE E) D (ceval w E D) (ceval w' E' D)).
  { refine (cper_fiber_path l _ _ _ _ _ _ _ _ _ G G' Rg _ Hu H0 H0' H1 H1').
    exact (proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G G HS) _ _ (cper_refl _ _ _ _ _ G Hg)). }
  (* a path related to itself there is, renamed and shifted, related to
     itself at the family at any computation related to [g] *)
  assert (SK : forall X, cper (fpath B F v) (ccons gE E) D X X -> forall xi sigma a0,
             let E1 := cenv_ren xi (cenv_shift sigma E) in
             cper T E1 (dcomp sigma D) a0 (ceval g E1 (dcomp sigma D)) ->
             cper (fpath B F v) (ccons a0 E1) (dcomp sigma D)
               (cren xi (comp_shift sigma X)) (cren xi (comp_shift sigma X))).
  { intros X PX xi sigma a0 E1 Ha0.
    set (g1 := ceval g E1 (dcomp sigma D)).
    assert (G1 : cereg E1) by (apply cereg_ren, cereg_shift, G).
    destruct (cper_reg _ _ _ _ _ Ha0) as (Ra0 & Rg1).
    assert (Ga0 : cereg (ccons a0 E1)) by (apply cereg_ccons; assumption).
    assert (Gg1 : cereg (ccons g1 E1)) by (apply cereg_ccons; assumption).
    assert (GK : cereg (cenv_ren xi (cenv_shift sigma (ccons gE E)))) by (apply cereg_ren, cereg_shift, GgE).
    assert (EE : ceenv (cenv_ren xi (cenv_shift sigma (ccons gE E))) (ccons g1 E1))
      by (intros [| k]; [apply comp_eq_eval_kripke, G | apply comp_eq_refl]).
    pose proof (proj2 (cteq_sigma_fam _ _ _ _ _ xi sigma a0 g1 G HS) Ha0) as T0.
    pose proof (proj2 (cteq_sigma_fam _ _ _ _ _ xi sigma g1 g1 G HS) (cper_refl_r _ _ _ _ _ G1 Ha0)) as T1.
    apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Ga0 Gg1 T0)).
    apply (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gg1 Gg1 GK Gg1 (ceenv_sym _ _ EE) (seq_refl _)
      (ceenv_refl _) (seq_refl _)) in T1.
    pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ GgE Gg1 T1 PX) as K.
    exact (cper_eenv _ _ _ _ _ _ _ GK Gg1 EE (seq_refl _) K). }
  unfold hfiber; apply (cper_sigma_intro l); [exact G | exact HS | apply creg_eval, G | apply creg_eval, G'
    | | | | | |].
  - intros xi sigma m A1 B1 rho1 delta1 e Hd; exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd).
  - intros xi sigma m A1 B1 rho1 delta1 e Hd; exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd).
  - intros xi sigma a0 Ha0.
    assert (G1 : cereg (cenv_ren xi (cenv_shift sigma E))) by (apply cereg_ren, cereg_shift, G).
    destruct (cper_reg _ _ _ _ _ Ha0) as (Ra0 & _).
    apply (cper_snd_at_pair _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra0 G1) G Ra0).
    apply (cper_fst_pair _ _ _ _ _ _ _ _ _ _ G1 G) in Ha0.
    pose proof (SK _ (cper_refl _ _ _ _ _ GgE SN) xi sigma a0 Ha0) as K.
    exact (cper_ext _ _ _ _ _ _ _ (cereg_ccons _ _ Ra0 G1) (comp_eq_eval_kripke _ _ _ _ _ G)
      (comp_eq_eval_kripke _ _ _ _ _ G) (creg_eval _ _ _ G1) (creg_eval _ _ _ G1) K).
  - intros xi sigma a0 Ha0.
    assert (G1 : cereg (cenv_ren xi (cenv_shift sigma E))) by (apply cereg_ren, cereg_shift, G).
    assert (G1' : cereg (cenv_ren xi (cenv_shift sigma E'))) by (apply cereg_ren, cereg_shift, G').
    destruct (cper_reg _ _ _ _ _ Ha0) as (Ra0 & _).
    apply (cper_snd_at_pair _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra0 G1) G' Ra0).
    apply (cper_fst_pair _ _ _ _ _ _ _ _ _ _ G1 G') in Ha0.
    (* the first components, renamed and shifted, are related *)
    pose proof (proj1 (cteq_sigma_fam _ _ _ _ _ xi sigma gE gE G HS)) as SA.
    pose proof (cper_kripke _ _ _ _ xi sigma _ _ _ _ _ G G1 SA Hg) as Kg.
    apply (cper_ext _ _ _ _ _ _ _ G1 (comp_eq_eval_kripke _ _ _ _ _ G) (comp_eq_eval_kripke _ _ _ _ _ G')
      (creg_eval _ _ _ G1) (creg_eval _ _ _ G1')) in Kg.
    pose proof (cper_trans _ _ _ _ _ _ G1 Ha0 (cper_sym _ _ _ _ _ G1 Kg)) as Ha1.
    pose proof (SK _ (cper_refl_r _ _ _ _ _ GgE SN) xi sigma a0 Ha1) as K.
    exact (cper_ext _ _ _ _ _ _ _ (cereg_ccons _ _ Ra0 G1) (comp_eq_eval_kripke _ _ _ _ _ G')
      (comp_eq_eval_kripke _ _ _ _ _ G') (creg_eval _ _ _ G1') (creg_eval _ _ _ G1') K).
  - refine (cper_ccof _ _ _ _ _ _ _ G (creg_fst _ (creg_eval _ _ _ G)) (creg_fst _ (creg_eval _ _ _ G'))
      (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G')) Hg).
  - pose proof (creg_fst _ (creg_eval (pair g w) _ D G)) as Rf.
    refine (cper_cenv_cof _ _ _ _ _ _ GgE (cereg_ccons _ _ Rf G)
      (cenv_cof_ccons _ _ _ _ Rg Rf G G (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) (cenv_cof_refl _)) _).
    exact (cper_ccof _ _ _ _ _ _ _ GgE (creg_snd _ (creg_eval _ _ _ G)) (creg_snd _ (creg_eval _ _ _ G'))
      (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G)) (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G')) SN).
Qed.

(** * The fiber of an element of a Glue type *)

(** Where the cofibration holds, an [unglue] is the function at its
    argument. *)
Lemma ccof_unglue_fun a f g E D : cereg E -> decide [] (csubst D a) = true ->
  ccof (capp (ceval (equiv_fun f) E D) (ceval g E D)) (ceval (unglue a f g) E D).
Proof.
  intros G Ha.
  eapply ccof_trans; [| apply ccof_sym, ccof_eval_unglue, G].
  eapply ccof_trans; [| apply ccof_sym, ccof_unglue_on; [exact Ha | apply creg_eval, G | apply creg_eval, G]].
  apply ccof_app; [apply creg_eval, G | apply creg_fst, creg_eval, G | apply creg_eval, G |
    apply creg_eval, G | apply ccof_eval_fst, G | apply ccof_refl].
Qed.

(** Where the cofibration holds, the paper's [glue_to_fiber(g)] of two
    related elements is related at the fiber of the function over [v],
    given the fiber type equal to itself, the functions related and the
    [unglue]s related at every later stage and to [v]. *)
Theorem cper_glue_to_fiber l a T f B v a' f' g g' E E' D : cereg E -> cereg E' ->
  decide [] (csubst D a) = true -> decide [] (csubst D a') = true ->
  cteq l (hfiber T B (equiv_fun f) v) E D (hfiber T B (equiv_fun f) v) E D ->
  cper (TPi T (ty_ren S B)) E D (ceval (equiv_fun f) E D) (ceval (equiv_fun f') E' D) ->
  cper T E D (ceval g E D) (ceval g' E' D) ->
  (forall sigma, cper B (cenv_shift sigma E) (dcomp sigma D)
     (ceval (unglue a f g) (cenv_shift sigma E) (dcomp sigma D))
     (ceval (unglue a' f' g') (cenv_shift sigma E') (dcomp sigma D))) ->
  cper B E D (ceval (unglue a f g) E D) (ceval v E D) ->
  cper B E D (ceval (unglue a' f' g') E' D) (ceval v E D) ->
  cper (hfiber T B (equiv_fun f) v) E D (ceval (glue_to_fiber a f g) E D)
    (ceval (glue_to_fiber a' f' g') E' D).
Proof.
  intros G G' Ha Ha' HS HF Hg Hu H1 H1'.
  pose proof (cper_fun_app _ _ _ _ _ _ _ _ G HF Hg) as FG.
  unfold glue_to_fiber.
  apply (cper_fiber_pair l); [exact G | exact G' | exact HS | exact Hg | exact Hu | | | exact H1 | exact H1'].
  - refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_unglue_fun _ _ _ _ _ G Ha) _).
    exact (cper_refl _ _ _ _ _ G FG).
  - refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_unglue_fun _ _ _ _ _ G' Ha') _).
    exact (cper_sym _ _ _ _ _ G FG).
Qed.
