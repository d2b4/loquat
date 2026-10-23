(** Two fibers as equal closures in C3's completeness model: the fiber
    of [F] over [v] and the fiber of [F'] over [v'] are equal where
    their bases and their types [B] are equal and the functions and
    the points are related, at the environment and at its renamings
    and later stages, which the clauses of Σ types ask. The family of
    a fiber at related arguments is then a pair of equal path types,
    whose lines are [B]'s and whose endpoints are the functions'
    values and the points. The premises of the incoherent composition
    ask this of the fibers over its compositions in [B]
    (NbeKanAlign.v's [ic_kan]).

    Source: Written here, following C2's NbeFiberEq.v (CartesianGlue),
    unchanged; C2's file follows C2's OpenFiber.v ([ocompty_hfiber]), for
    the definitions of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.7 ([HFiber], p. 443), read in the completeness model of
    NbePer.v, two-sided where NbeKanFiber.v's [hfiber_fam] relates a
    fiber's family to itself.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanFiber, CartesianCircle.SyntaxLaws,
    CartesianCircle.NbeBeta, CartesianCircle.Equivalences, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export NbeKanFiber.
From Loquat.CartesianCircle Require Import SyntaxLaws NbeBeta Equivalences.

(** * Renaming past a consed environment *)

Lemma csim_ren_cons w U E D : csim (ceval (tm_ren S w) (ccons U E) D) (ceval w E D).
Proof.
  apply csim_eval; intros m; exists S, dvar; rewrite tm_dsubst_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k; apply vsim_refl]].
Qed.

Lemma cclo_sim_ty_ren xi B E2 E D : (forall m, env_sim xi (cat E2 m) (cat E m)) ->
  cclo_sim (ty_ren xi B) E2 D B E D.
Proof.
  intros H m; exists xi, dvar; rewrite ty_dsubst_id.
  split; [reflexivity | split; [intros i; reflexivity | apply H]].
Qed.

Lemma cclo_sim_ren_cons B U E D : cclo_sim (ty_ren S B) (ccons U E) D B E D.
Proof. exact (cclo_sim_ty_ren S B _ _ D (fun m k => vsim_refl _)). Qed.

(** * The family of two fibers *)

(** At related arguments, the families of two fibers are equal path
    types: their lines are the two [B]s, and their endpoints the two
    functions at the arguments and the two points. *)
Lemma cteq_fiber_fam T B F v B' F' v' E E' D a a' : cereg E -> cereg E' ->
  cteq B E D B' E' D ->
  (forall s, cteq B (cenv_shift s E) (dcomp s D) B' (cenv_shift s E') (dcomp s D)) ->
  cper (TPi T (ty_ren S B)) E D (ceval F E D) (ceval F' E' D) ->
  cper B E D (ceval v E D) (ceval v' E' D) ->
  cper T E D a a' ->
  cteq (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)) (ccons a E) D
    (TPath (ty_dshift (ty_ren S B')) (app (tm_ren S F') (var 0)) (tm_ren S v')) (ccons a' E') D.
Proof.
  intros G G' HB HBs HF Hv Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (GA : cereg (ccons a E)) by (apply cereg_ccons; [exact Ra | exact G]).
  assert (GA' : cereg (ccons a' E')) by (apply cereg_ccons; [exact Ra' | exact G']).
  assert (HL : forall s r, cteq (ty_dshift (ty_ren S B)) (cenv_shift s (ccons a E)) (dscons r (dcomp s D))
     (ty_dshift (ty_ren S B')) (cenv_shift s (ccons a' E')) (dscons r (dcomp s D))).
  { intros s r.
    apply (proj2 (proj2 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GA)
      (cereg_shift _ _ G) (cereg_shift _ _ GA') (cereg_shift _ _ G')
      (cclo_sim_dshift_ren B _ _ _ r (fun m k => vsim_refl _))
      (cclo_sim_dshift_ren B' _ _ _ r (fun m k => vsim_refl _)))).
    exact (HBs s). }
  assert (HL0 : forall r, cteq (ty_dshift (ty_ren S B)) (ccons a E) (dscons r D)
     (ty_dshift (ty_ren S B')) (ccons a' E') (dscons r D)).
  { intros r.
    apply (proj2 (proj2 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ _ _ GA G GA' G'
      (cclo_sim_dshift_ren B _ _ _ r (fun m k => vsim_refl _))
      (cclo_sim_dshift_ren B' _ _ _ r (fun m k => vsim_refl _)))).
    exact HB. }
  cbn [cteq ty_head]; split; [exact HL | split; [exact (HL0 d0) | split; [exact (HL0 d1) | split]]].
  - (* the two functions at the arguments *)
    apply (cper_dshift _ _ _ _ _ _ GA).
    assert (RF : creg (ceval (tm_ren S F) (ccons a E) D)) by (apply creg_eval, GA).
    assert (RF' : creg (ceval (tm_ren S F') (ccons a' E') D)) by (apply creg_eval, GA').
    refine (cper_l_ccof _ _ _ _ _ _ GA (creg_eval _ _ _ GA) (ccof_sym _ _ (ccof_eval_app _ _ _ _ GA)) _).
    refine (cper_r_ccof _ _ _ _ _ _ GA (creg_eval _ _ _ GA') (ccof_sym _ _ (ccof_eval_app _ _ _ _ GA')) _).
    refine (cper_l_ccof _ _ _ (capp (ceval (tm_ren S F) (ccons a E) D) a) _ _ GA
      (creg_app _ _ RF (creg_eval _ _ _ GA)) _ _).
    { apply ccof_app; [exact RF | exact RF | exact Ra | apply creg_eval, GA | apply ccof_refl |
        apply ccof_sym, (ccof_var 0 _ _ GA)]. }
    refine (cper_r_ccof _ _ _ _ (capp (ceval (tm_ren S F') (ccons a' E') D) a') _ GA
      (creg_app _ _ RF' (creg_eval _ _ _ GA')) _ _).
    { apply ccof_app; [exact RF' | exact RF' | exact Ra' | apply creg_eval, GA' | apply ccof_refl |
        apply ccof_sym, (ccof_var 0 _ _ GA')]. }
    apply (proj2 (proj1 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ GA G (cclo_sim_ren_cons B a E D)
      (creg_app _ _ RF Ra) (creg_app _ _ RF' Ra') (creg_app _ _ (creg_eval _ _ _ G) Ra)
      (creg_app _ _ (creg_eval _ _ _ G') Ra')
      (csim_capp _ _ _ _ (csim_ren_cons F a E D) (csim_refl _))
      (csim_capp _ _ _ _ (csim_ren_cons F' a' E' D) (csim_refl _)))).
    exact (cper_fun_app _ _ _ _ _ _ _ _ G HF Ha).
  - (* the two points *)
    apply (cper_dshift _ _ _ _ _ _ GA).
    apply (proj2 (proj1 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ GA G (cclo_sim_ren_cons B a E D)
      (creg_eval _ _ _ GA) (creg_eval _ _ _ GA') (creg_eval _ _ _ G) (creg_eval _ _ _ G')
      (csim_ren_cons v a E D) (csim_ren_cons v' a' E' D))).
    exact Hv.
Qed.

(** * Two fibers *)

(** The parts of two fibers related at one environment: equal bases and
    types [B], [B] also at every later stage, and related functions and
    points. *)
Definition fiber_rel (T B : ty) (F v : tm) (T' B' : ty) (F' v' : tm) (E E' : cenv) (D : stage)
  : Prop :=
  cteq T E D T' E' D /\ cteq B E D B' E' D /\
  (forall s, cteq B (cenv_shift s E) (dcomp s D) B' (cenv_shift s E') (dcomp s D)) /\
  cper (TPi T (ty_ren S B)) E D (ceval F E D) (ceval F' E' D) /\
  cper B E D (ceval v E D) (ceval v' E' D).

(** Two fibers whose parts are related at the environment and at its
    renamings and later stages are equal closures. *)
Theorem cteq_hfiber T B F v T' B' F' v' E E' D : cereg E -> cereg E' ->
  fiber_rel T B F v T' B' F' v' E E' D ->
  (forall xi sigma, fiber_rel T B F v T' B' F' v' (cenv_ren xi (cenv_shift sigma E))
     (cenv_ren xi (cenv_shift sigma E')) (dcomp sigma D)) ->
  cteq (hfiber T B F v) E D (hfiber T' B' F' v') E' D.
Proof.
  intros G G' H0 HK; unfold hfiber; cbn [cteq ty_head].
  split; [exact (proj1 H0) | split; [| split]].
  - intros a a' Ha; destruct H0 as (_ & HB & HBs & HF & Hv).
    exact (cteq_fiber_fam _ _ _ _ _ _ _ _ _ _ _ _ G G' HB HBs HF Hv Ha).
  - intros xi sigma; exact (proj1 (HK xi sigma)).
  - intros xi sigma a a' Ha; destruct (HK xi sigma) as (_ & HB & HBs & HF & Hv).
    exact (cteq_fiber_fam _ _ _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G))
      (cereg_ren _ _ (cereg_shift _ _ G')) HB HBs HF Hv Ha).
Qed.
