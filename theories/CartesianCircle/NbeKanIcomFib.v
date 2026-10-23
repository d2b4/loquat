(** The fiber of the incoherent composition's tube in C2's completeness
    model: a computation that reads no neutral, with a first component
    related at [T] and a path related at every later stage and
    dimension, from [F] at the first component to [v], is related at
    the fiber of [F] over [v], the converse of NbeKanWglue.v's
    [cper_hfiber_parts]; so a pair of an element and the path
    abstraction of a computation related to [F] at it and to [v] is,
    and where its cofibration holds, so is the paper's
    [glue_to_fiber(g)].

    Source: Written here, following C2's NbeKanIcomFib.v (CartesianGlue),
    unchanged; C2's file follows C2's OpenFiber.v
    ([ocomp_glue_to_fiber]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([glue_to_fiber],
    p. 448).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanIcomTube, CartesianCircle.NbeKanWglue,
    CartesianCircle.NbePlam, CartesianCircle.NbeSemSigma,
    CartesianCircle.NbeKanSigmaLaws, CartesianCircle.NbeKanFill,
    CartesianCircle.NbeBeta, CartesianCircle.NbeSemUnglue,
    CartesianCircle.NbeNeUnglue, CartesianCircle.NbeGlueEval,
    CartesianCircle.NbeSubst, CartesianCircle.ComGlue, CartesianCircle.SyntaxLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export NbeKanIcomTube.
From Loquat.CartesianCircle Require Import NbeKanWglue NbePlam NbeSemSigma NbeKanSigmaLaws NbeKanFill
  NbeBeta NbeSemUnglue NbeNeUnglue NbeGlueEval NbeSubst ComGlue SyntaxLaws.
Import ListNotations.

(** * An element of a fiber from its parts *)

Lemma cper_hfiber_intro T B F v E D H H' : cereg E -> creg H -> creg H' ->
  csig_ne T (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)) E D H ->
  csig_ne T (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)) E D H' ->
  cper T E D (cfst H) (cfst H') ->
  (forall sigma r, cper B (cenv_shift sigma E) (dcomp sigma D)
     (cpapp (comp_shift sigma (csnd H)) r) (cpapp (comp_shift sigma (csnd H')) r)) ->
  cper B E D (cpapp (csnd H) d0) (capp (ceval F E D) (cfst H)) ->
  cper B E D (cpapp (csnd H') d0) (capp (ceval F E D) (cfst H)) ->
  cper B E D (cpapp (csnd H) d1) (ceval v E D) ->
  cper B E D (cpapp (csnd H') d1) (ceval v E D) ->
  cper (hfiber T B F v) E D H H'.
Proof.
  intros G RH RH' N N' H1 L L0 L0' L1 L1'; set (Y := cfst H) in *.
  assert (RY : creg Y) by (apply creg_fst, RH).
  assert (GY : cereg (ccons Y E)) by (apply cereg_ccons; [exact RY | exact G]).
  assert (Hs : forall m, env_sim S (cat (ccons Y E) m) (cat E m)) by (intros m k; apply vsim_refl).
  assert (Rv : forall t, creg (ceval t (ccons Y E) D)) by (intros t; apply creg_eval, GY).
  assert (Sren : forall w, csim (ceval (tm_ren S w) (ccons Y E) D) (ceval w E D)).
  { intros w; apply csim_eval; intros m; exists S, dvar; rewrite tm_dsubst_id.
    split; [reflexivity | split; [intros i; reflexivity | intros k; apply vsim_refl]]. }
  assert (RF : creg (ceval F E D)) by (apply creg_eval, G).
  assert (RP : creg (csnd H)) by (apply creg_snd, RH).
  assert (RP' : creg (csnd H')) by (apply creg_snd, RH').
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
  assert (Sp : forall c c' r, creg c -> creg c' -> cper B E D c c' ->
                 cper (ty_dshift (ty_ren S B)) (ccons Y E) (dscons r D) c c')
    by (intros c c' r Rc Rc' P; exact (proj2 (cper_dshift_ren1 _ _ _ _ _ _ _ GY G Hs Rc Rc') P)).
  assert (Sv : forall c, creg c -> cper B E D c (ceval v E D) ->
                 cper B E D c (ceval (tm_ren S v) (ccons Y E) D))
    by (intros c Rc; exact (proj2 (cper_csim_iff _ _ _ _ _ _ _ G Rc (Rv _) Rc
          (creg_eval _ _ _ G) (csim_refl _) (Sren v)))).
  unfold hfiber; apply cper_sigma_intro; [exact RH | exact RH' | exact N | exact N' | exact H1 |].
  split; [exact RP | split; [exact RP' | split; [| split; [| split; [| split]]]]].
  - intros sigma r.
    assert (GS : cereg (cenv_shift sigma (ccons Y E))) by (apply cereg_shift, GY).
    exact (proj2 (cper_dshift_ren1 _ _ _ _ _ _ _ GS (cereg_shift _ _ G)
      (fun m k => vsim_refl _) (creg_papp _ _ (creg_shift _ _ RP)) (creg_papp _ _ (creg_shift _ _ RP')))
      (L sigma r)).
  - exact (Sp _ _ _ (creg_papp _ _ RP) (Rv _) (EF _ (creg_papp _ _ RP) L0)).
  - exact (Sp _ _ _ (creg_papp _ _ RP') (Rv _) (EF _ (creg_papp _ _ RP') L0')).
  - exact (Sp _ _ _ (creg_papp _ _ RP) (Rv _) (Sv _ (creg_papp _ _ RP) L1)).
  - exact (Sp _ _ _ (creg_papp _ _ RP') (Rv _) (Sv _ (creg_papp _ _ RP') L1')).
Qed.

(** * A pair with a path abstraction *)

(** The path of a pair whose second component is the path abstraction
    of a computation constant along the line, at each later stage and
    dimension, is that computation there. *)
Lemma cper_l_fpath Y E0 D0 d g u E D sigma r : cereg E0 -> cereg E -> creg d ->
  cper Y E0 D0 (ceval u (cenv_shift sigma E) (dcomp sigma D)) d ->
  cper Y E0 D0 (cpapp (comp_shift sigma (csnd (ceval (pair g (plam (tm_dshift u))) E D))) r) d.
Proof.
  intros G0 G Rd P.
  refine (cper_l_ccof _ _ _ _ _ _ G0 (creg_papp _ _ (creg_shift _ _ (creg_snd _ (creg_eval _ _ _ G))))
    (ccof_papp _ _ _ (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_snd _ (creg_eval _ _ _ G)))
      (ccof_shift _ _ _ (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G)))) _).
  apply (cper_l_plam _ _ _ _ _ _ _ _ _ G0 G).
  exact (proj2 (cper_l_dsubst _ _ _ _ u dshift (cenv_shift sigma E) (dscons r (dcomp sigma D))
    (dcomp sigma D) G0 (cereg_shift _ _ G) Rd (fun n => eq_refl)) P).
Qed.

Lemma cper_r_fpath Y E0 D0 c g u E D sigma r : cereg E0 -> cereg E -> creg c ->
  cper Y E0 D0 c (ceval u (cenv_shift sigma E) (dcomp sigma D)) ->
  cper Y E0 D0 c (cpapp (comp_shift sigma (csnd (ceval (pair g (plam (tm_dshift u))) E D))) r).
Proof.
  intros G0 G Rc P.
  refine (cper_r_ccof _ _ _ _ _ _ G0 (creg_papp _ _ (creg_shift _ _ (creg_snd _ (creg_eval _ _ _ G))))
    (ccof_papp _ _ _ (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_snd _ (creg_eval _ _ _ G)))
      (ccof_shift _ _ _ (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G)))) _).
  apply (cper_r_plam _ _ _ _ _ _ _ _ _ G0 G).
  exact (proj2 (cper_r_dsubst _ _ _ _ u dshift (cenv_shift sigma E) (dscons r (dcomp sigma D))
    (dcomp sigma D) G0 (cereg_shift _ _ G) Rc (fun n => eq_refl)) P).
Qed.

(** The same at the stage itself. *)
Lemma cper_l_fpath0 Y E0 D0 d g u E D r : cereg E0 -> cereg E -> creg d ->
  cper Y E0 D0 (ceval u E D) d ->
  cper Y E0 D0 (cpapp (csnd (ceval (pair g (plam (tm_dshift u))) E D)) r) d.
Proof.
  intros G0 G Rd P.
  refine (cper_l_ccof _ _ _ _ _ _ G0 (creg_papp _ _ (creg_snd _ (creg_eval _ _ _ G)))
    (ccof_papp _ _ _ (creg_eval _ _ _ G) (creg_snd _ (creg_eval _ _ _ G))
      (ccof_sym _ _ (ccof_snd_pair _ _ _ _ G))) _).
  refine (cper_l_ccof _ _ _ _ _ _ G0 (creg_papp _ _ (creg_eval _ _ _ G))
    (ccof_sym _ _ (ccof_papp_plam _ _ _ _ G)) _).
  exact (proj2 (cper_l_dsubst _ _ _ _ u dshift E (dscons r D) D G0 G Rd (fun n => eq_refl)) P).
Qed.

(** A pair of related first components [g] and the path abstractions
    of computations [u] related at every later stage, from [F] at [g]
    to [v], is related at the fiber of [F] over [v]. *)
Lemma cper_fiber_pair T B F v g g' u u' E E' D : cereg E -> cereg E' ->
  cper T E D (ceval g E D) (ceval g' E' D) ->
  (forall sigma, cper B (cenv_shift sigma E) (dcomp sigma D)
     (ceval u (cenv_shift sigma E) (dcomp sigma D)) (ceval u' (cenv_shift sigma E') (dcomp sigma D))) ->
  cper B E D (ceval u E D) (capp (ceval F E D) (ceval g E D)) ->
  cper B E D (ceval u' E' D) (capp (ceval F E D) (ceval g E D)) ->
  cper B E D (ceval u E D) (ceval v E D) -> cper B E D (ceval u' E' D) (ceval v E D) ->
  cper (hfiber T B F v) E D (ceval (pair g (plam (tm_dshift u))) E D)
    (ceval (pair g' (plam (tm_dshift u'))) E' D).
Proof.
  intros G G' Hg Hu H0 H0' H1 H1'.
  assert (RF : creg (ceval F E D)) by (apply creg_eval, G).
  assert (Rg : creg (ceval g E D)) by (apply creg_eval, G).
  assert (RP : creg (ceval (pair g (plam (tm_dshift u))) E D)) by (apply creg_eval, G).
  assert (RFg : creg (capp (ceval F E D) (cfst (ceval (pair g (plam (tm_dshift u))) E D))))
    by (apply creg_app; [exact RF | apply creg_fst, RP]).
  (* [F] at the first component is [F] at [g] *)
  assert (EF : forall c, cper B E D c (capp (ceval F E D) (ceval g E D)) ->
                 cper B E D c (capp (ceval F E D) (cfst (ceval (pair g (plam (tm_dshift u))) E D)))).
  { intros c P; refine (cper_r_ccof _ _ _ _ _ _ G RFg _ P).
    apply ccof_app; [exact RF | exact RF | exact Rg | apply creg_fst, RP | apply ccof_refl |
      apply ccof_sym, ccof_fst_pair, G]. }
  apply cper_hfiber_intro; [exact G | exact RP | apply creg_eval, G' | | | | | | | |].
  - intros xi sigma m A1 B1 rho1 delta1 e Hd; exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd).
  - intros xi sigma m A1 B1 rho1 delta1 e Hd; exfalso; exact (ceval_pair_ne _ _ _ _ _ _ _ _ _ _ Hd).
  - refine (cper_l_ccof _ _ _ _ _ _ G (creg_fst _ RP) (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G)) _).
    exact (cper_r_ccof _ _ _ _ _ _ G (creg_fst _ (creg_eval _ _ _ G'))
      (ccof_sym _ _ (ccof_fst_pair _ _ _ _ G')) Hg).
  - intros sigma r; apply cper_l_fpath; [apply cereg_shift, G | exact G |
      apply creg_papp, creg_shift, creg_snd, creg_eval, G' |].
    apply cper_r_fpath; [apply cereg_shift, G | exact G' | apply creg_eval, cereg_shift, G |].
    exact (Hu sigma).
  - apply cper_l_fpath0; [exact G | exact G | exact RFg | exact (EF _ H0)].
  - apply cper_l_fpath0; [exact G | exact G' | exact RFg | exact (EF _ H0')].
  - apply cper_l_fpath0; [exact G | exact G | apply creg_eval, G | exact H1].
  - apply cper_l_fpath0; [exact G | exact G' | apply creg_eval, G | exact H1'].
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
    given the functions related and the [unglue]s related at every
    later stage and to [v]. *)
Theorem cper_glue_to_fiber a T f B v a' f' g g' E E' D : cereg E -> cereg E' ->
  decide [] (csubst D a) = true -> decide [] (csubst D a') = true -> cteq B E D B E D ->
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
  intros G G' Ha Ha' HB HF Hg Hu H1 H1'.
  pose proof (cper_fun_app _ _ _ _ _ _ _ _ G HF Hg) as FG.
  apply cper_fiber_pair; [exact G | exact G' | exact Hg | exact Hu | | | exact H1 | exact H1'].
  - refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_unglue_fun _ _ _ _ _ G Ha) _).
    exact (cper_refl _ _ _ _ _ _ _ _ HB FG).
  - refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (ccof_unglue_fun _ _ _ _ _ G' Ha') _).
    exact (cper_sym _ _ _ _ _ _ _ _ HB FG).
Qed.
