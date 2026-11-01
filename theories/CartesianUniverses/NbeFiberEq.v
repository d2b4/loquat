(** Two fibers as equal closures in C4's completeness model (C4's Norm,
    part (n3d8g7a1), docs/plans/c4-norm.md): the fiber of [F] over [v]
    and the fiber of [F'] over [v'] are equal where their bases and
    their types [B] are equal and the functions and the points are
    related, at the environment and at its renamings and later stages,
    which [teq_sigma] asks. The family of a fiber at related arguments
    is then a pair of equal path types, whose lines are [B]'s and whose
    endpoints are the functions' values and the points. The premises of
    the incoherent composition ask this of the fibers over its
    compositions in [B].

    Source: Written here, following C3's NbeFiberEq.v
    (CartesianCircle), with a level on [cteq] and C4's relations: the
    two closures are built from [teq_sigma] and [teq_path] (NbePer.v)
    at the relations [cper] at the left closures (NbePerLeft.v's
    [cteq_cper]), as NbeSemForm.v builds Σ types, and with reflection
    by [creflect_rel_lvl]; the renamings of [B] on either side are
    read by NbeSimLevels.v's [teq_sim_lvl] ([cteq_ty_ren_l], new, with
    NbeKanFiber.v's [cteq_ty_ren_r]), where C3 reads both by
    [cper_cteq_sim]. C3's file follows C2's NbeFiberEq.v (CartesianGlue)
    and C2's OpenFiber.v ([ocompty_hfiber]), for the definitions of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.7
    ([HFiber], p. 443), two-sided where NbeKanFiber.v's [hfiber_fam]
    relates a fiber's family to itself.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanFiber,
    CartesianUniverses.FiberTyping, CartesianUniverses.NbeSemPi,
    CartesianUniverses.NbePerLeft, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSimLevels, CartesianUniverses.NbeSemS1indNe,
    CartesianUniverses.NbeBeta, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanFiber.
From Loquat.CartesianUniverses Require Import FiberTyping NbeSemPi NbePerLeft NbeSemDsubst
  NbeSimLevels NbeSemS1indNe NbeBeta.
Import ListNotations.

(** * Renaming the left closure *)

(** A left closure renamed by [ξ] is the closure under its environment
    read through [ξ]. *)
Lemma cteq_ty_ren_l l A xi rho delta B rho' delta' : cereg rho -> cereg rho' ->
  cteq l (ty_ren xi A) rho delta B rho' delta' <-> cteq l A (fun k => rho (xi k)) delta B rho' delta'.
Proof.
  intros G G'; assert (Gx : cereg (fun k => rho (xi k))) by (intros k; apply G).
  pose proof (cclo_sim_ren_r A xi rho delta) as K.
  pose proof (cclo_sim_refl B rho' delta') as K0.
  split; intros (R & D); exists R.
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G') false _ _ _ _ _ _ Gx G' K K0).
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D Gx G') true _ _ _ _ _ _ G G' K K0).
Qed.

(** The lines of two fibers' paths, [B] and [B'] renamed past the first
    variables of their environments, with a dimension consed. *)
Lemma cteq_dshift_ren2 l B B' X X' D r : cereg X -> cereg X' ->
  cteq l B (fun k => X (S k)) D B' (fun k => X' (S k)) D ->
  cteq l (ty_dshift (ty_ren S B)) X (dscons r D) (ty_dshift (ty_ren S B')) X' (dscons r D).
Proof.
  intros G G' HB; unfold ty_dshift; apply (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G').
  assert (GS : cereg (fun k => X (S k))) by (intros k; apply G).
  apply (cteq_ty_ren_l _ _ _ _ _ _ _ _ G G'), (cteq_ty_ren_r _ _ _ _ _ _ _ _ GS G').
  exact HB.
Qed.

(** * Renaming past a consed environment *)

Lemma csim_ren_cons w U E D : csim (ceval (tm_ren S w) (ccons U E) D) (ceval w E D).
Proof.
  apply csim_eval; intros m; exists S, dvar; rewrite tm_dsubst_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k; apply vsim_refl]].
Qed.

(** Two functions applied to the first variables of consed
    environments are related where the functions applied to the consed
    values are. *)
Lemma cper_app_cons X E0 D0 F a E D F' a' E' : cereg E0 -> cereg E -> cereg E' -> creg a -> creg a' ->
  cper X E0 D0 (capp (ceval F E D) a) (capp (ceval F' E' D) a') ->
  cper X E0 D0 (ceval (app (tm_ren S F) (var 0)) (ccons a E) D) (ceval (app (tm_ren S F') (var 0)) (ccons a' E') D).
Proof.
  intros G0 G G' Ra Ra' H.
  assert (GA : cereg (ccons a E)) by (apply cereg_ccons; [exact Ra | exact G]).
  assert (GA' : cereg (ccons a' E')) by (apply cereg_ccons; [exact Ra' | exact G']).
  assert (RF : creg (ceval (tm_ren S F) (ccons a E) D)) by (apply creg_eval, GA).
  assert (RF' : creg (ceval (tm_ren S F') (ccons a' E') D)) by (apply creg_eval, GA').
  refine (cper_l_ccof _ _ _ _ _ _ G0 (creg_eval _ _ _ GA) (ccof_sym _ _ (ccof_eval_app _ _ _ _ GA)) _).
  refine (cper_r_ccof _ _ _ _ _ _ G0 (creg_eval _ _ _ GA') (ccof_sym _ _ (ccof_eval_app _ _ _ _ GA')) _).
  refine (cper_l_ccof _ _ _ (capp (ceval (tm_ren S F) (ccons a E) D) a) _ _ G0
    (creg_app _ _ RF (creg_eval _ _ _ GA)) _ _).
  { apply ccof_app; [exact RF | exact RF | exact Ra | apply creg_eval, GA | apply ccof_refl |
      apply ccof_sym, (ccof_var 0 _ _ GA)]. }
  refine (cper_r_ccof _ _ _ _ (capp (ceval (tm_ren S F') (ccons a' E') D) a') _ G0
    (creg_app _ _ RF' (creg_eval _ _ _ GA')) _ _).
  { apply ccof_app; [exact RF' | exact RF' | exact Ra' | apply creg_eval, GA' | apply ccof_refl |
      apply ccof_sym, (ccof_var 0 _ _ GA')]. }
  refine (cper_l_sim _ _ _ (capp (ceval F E D) a) _ _ G0 (creg_app _ _ RF Ra)
    (csim_capp _ _ _ _ (csim_ren_cons F a E D) (csim_refl _)) _).
  exact (cper_r_sim _ _ _ _ (capp (ceval F' E' D) a') _ G0 (creg_app _ _ RF' Ra')
    (csim_capp _ _ _ _ (csim_ren_cons F' a' E' D) (csim_refl _)) H).
Qed.

(** * The family of two fibers *)

(** At related arguments, the families of two fibers are equal path
    types: their lines are the two [B]s, and their endpoints the two
    functions at the arguments and the two points. *)
Lemma cteq_fiber_fam l T B F v B' F' v' E E' D a a' : cereg E -> cereg E' ->
  cteq l B E D B' E' D ->
  (forall s, cteq l B (cenv_shift s E) (dcomp s D) B' (cenv_shift s E') (dcomp s D)) ->
  cper (TPi T (ty_ren S B)) E D (ceval F E D) (ceval F' E' D) ->
  cper B E D (ceval v E D) (ceval v' E' D) ->
  cper T E D a a' ->
  cteq l (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)) (ccons a E) D
    (TPath (ty_dshift (ty_ren S B')) (app (tm_ren S F') (var 0)) (tm_ren S v')) (ccons a' E') D.
Proof.
  intros G G' HB HBs HF Hv Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (GA : cereg (ccons a E)) by (apply cereg_ccons; [exact Ra | exact G]).
  assert (GA' : cereg (ccons a' E')) by (apply cereg_ccons; [exact Ra' | exact G']).
  eexists; eapply teq_path with
    (RA := fun sigma r => cper (ty_dshift (ty_ren S B)) (cenv_shift sigma (ccons a E)) (dscons r (dcomp sigma D)))
    (RA0 := cper (ty_dshift (ty_ren S B)) (ccons a E) (dscons d0 D))
    (RA1 := cper (ty_dshift (ty_ren S B)) (ccons a E) (dscons d1 D)).
  - intros sigma r; apply cteq_cper; [apply cereg_shift, GA | apply cereg_shift, GA' |].
    apply cteq_dshift_ren2; [apply cereg_shift, GA | apply cereg_shift, GA' | exact (HBs sigma)].
  - apply cteq_cper; [exact GA | exact GA' |]; apply cteq_dshift_ren2; [exact GA | exact GA' | exact HB].
  - apply cteq_cper; [exact GA | exact GA' |]; apply cteq_dshift_ren2; [exact GA | exact GA' | exact HB].
  - (* the two functions at the arguments *)
    apply (cper_dshift _ _ _ _ _ _ GA), (proj2 (cper_ty_ren B S _ _ _ _ GA)).
    apply (cper_app_cons _ _ _ _ _ _ _ _ _ _ G G G' Ra Ra').
    exact (cper_fun_app _ _ _ _ _ _ _ _ G HF Ha).
  - (* the two points *)
    apply (cper_dshift _ _ _ _ _ _ GA), (proj2 (cper_ty_ren B S _ _ _ _ GA)).
    refine (cper_l_sim _ _ _ (ceval v E D) _ _ G (creg_eval _ _ _ GA) (csim_ren_cons v a E D) _).
    exact (cper_r_sim _ _ _ _ (ceval v' E' D) _ G (creg_eval _ _ _ GA') (csim_ren_cons v' a' E' D) Hv).
  - apply releq_refl.
Qed.

(** * Two fibers *)

(** The parts of two fibers related at one environment: equal bases and
    types [B], [B] also at every later stage, and related functions and
    points. *)
Definition fiber_rel (l : nat) (T B : ty) (F v : tm) (T' B' : ty) (F' v' : tm) (E E' : cenv) (D : stage)
  : Prop :=
  cteq l T E D T' E' D /\ cteq l B E D B' E' D /\
  (forall s, cteq l B (cenv_shift s E) (dcomp s D) B' (cenv_shift s E') (dcomp s D)) /\
  cper (TPi T (ty_ren S B)) E D (ceval F E D) (ceval F' E' D) /\
  cper B E D (ceval v E D) (ceval v' E' D).

(** Two fibers whose parts are related at the environment and at its
    renamings and later stages are equal closures. *)
Theorem cteq_hfiber l T B F v T' B' F' v' E E' D : cereg E -> cereg E' ->
  fiber_rel l T B F v T' B' F' v' E E' D ->
  (forall xi sigma, fiber_rel l T B F v T' B' F' v' (cenv_ren xi (cenv_shift sigma E))
     (cenv_ren xi (cenv_shift sigma E')) (dcomp sigma D)) ->
  cteq l (hfiber T B F v) E D (hfiber T' B' F' v') E' D.
Proof.
  intros G G' H0 HK; unfold hfiber.
  assert (GK : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma E)))
    by (intros; apply cereg_ren, cereg_shift, G).
  assert (GK' : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma E')))
    by (intros; apply cereg_ren, cereg_shift, G').
  set (P := TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v)).
  assert (DB : forall xi sigma a a', cper T (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D) a a' ->
    teq l P (ccons a (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)
      (TPath (ty_dshift (ty_ren S B')) (app (tm_ren S F') (var 0)) (tm_ren S v'))
      (ccons a' (cenv_ren xi (cenv_shift sigma E'))) (dcomp sigma D)
      (cper P (ccons a (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D))).
  { intros xi sigma a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    destruct (HK xi sigma) as (_ & HB & HBs & HF & Hv).
    apply cteq_cper; [apply cereg_ccons; [exact Ra | apply GK] | apply cereg_ccons; [exact Ra' | apply GK'] |].
    exact (cteq_fiber_fam _ _ _ _ _ _ _ _ _ _ _ _ _ (GK xi sigma) (GK' xi sigma) HB HBs HF Hv Ha). }
  eexists; eapply teq_sigma with
    (RA0 := cper T E D) (RB0 := fun a a' => cper P (ccons a E) D)
    (RA := fun xi sigma => cper T (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D))
    (RB := fun xi sigma a a' => cper P (ccons a (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)).
  - exact (cteq_cper _ _ _ _ _ _ _ G G' (proj1 H0)).
  - intros a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    destruct H0 as (_ & HB & HBs & HF & Hv).
    apply cteq_cper; [apply cereg_ccons; [exact Ra | exact G] | apply cereg_ccons; [exact Ra' | exact G'] |].
    exact (cteq_fiber_fam _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HB HBs HF Hv Ha).
  - intros xi sigma; exact (cteq_cper _ _ _ _ _ _ _ (GK xi sigma) (GK' xi sigma) (proj1 (HK xi sigma))).
  - exact DB.
  - intros xi sigma a a' Ha e' He; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (GK xi sigma))
      (cereg_ccons _ _ Ra' (GK' xi sigma)) He (DB _ _ _ _ Ha)).
  - apply releq_refl.
Qed.
