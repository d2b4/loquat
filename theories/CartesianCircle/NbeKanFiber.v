(** The parts of C2's Kan equation of Glue types that compose in a
    fiber, in the completeness model: the family of the fiber of [F]
    over [v] at a related argument is its closure there, so the fiber
    is Kan where its base and its line of paths in [B] are, as a Σ type
    over a path type (NbeKanSigma.v, NbeKanPath.v). Contractions are in
    NbeKanContr.v.

    Source: Written here, following C2's NbeKanFiber.v (CartesianGlue),
    unchanged; C2's file follows C2's OpenFiber.v ([ocompty_hfiber]
    and [kan_comp_hfiber]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 ([HFiber], pp. 442–443),
    read in the completeness model of NbePer.v. As in OpenFiber.v, the
    fiber is Kan from its components ([ckan_at_sigma], [ckan_at_path]),
    not from smaller types.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanGlueOn, CartesianCircle.NbeKanSigma,
    CartesianCircle.NbeKanPath, CartesianCircle.FiberTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export NbeKanGlueOn NbeKanSigma NbeKanPath.
From Loquat.CartesianCircle Require Import FiberTyping.
Import ListNotations.

(** * The family of a fiber *)

(** A line read at a stage with a dimension consed is read at the
    stage, and renamed past a consed environment, under the
    environment. *)
Lemma cclo_sim_dshift B E D r : cclo_sim (ty_dshift B) E (dscons r D) B E D.
Proof.
  intros m; exists (fun n => n), dshift; rewrite ty_ren_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k s; apply rsim_refl]].
Qed.

Lemma cclo_sim_dshift_ren B E2 E D r : (forall m, env_sim S (cat E2 m) (cat E m)) ->
  cclo_sim (ty_dshift (ty_ren S B)) E2 (dscons r D) B E D.
Proof.
  intros H m; exists S, dshift; unfold ty_dshift; rewrite ty_dsubst_ren.
  split; [reflexivity | split; [intros i; reflexivity | apply H]].
Qed.

Lemma cper_dshift B E D r c c' : cereg E ->
  cper (ty_dshift B) E (dscons r D) c c' <-> cper B E D c c'.
Proof.
  intros G; split; intros P; destruct (cper_reg _ _ _ _ _ P) as (R & R');
    [refine (proj1 (proj1 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ G G (cclo_sim_dshift B E D r) R R' R R'
      (csim_refl _) (csim_refl _)) P) |
     refine (proj2 (proj1 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ G G (cclo_sim_dshift B E D r) R R' R R'
      (csim_refl _) (csim_refl _)) P)].
Qed.

Lemma cteq_dshift_ren B E E2 D r : cereg E -> cereg E2 ->
  (forall m, env_sim S (cat E2 m) (cat E m)) -> cteq B E D B E D ->
  cteq (ty_dshift B) E (dscons r D) (ty_dshift (ty_ren S B)) E2 (dscons r D).
Proof.
  intros G G2 H HB.
  exact (proj2 (proj2 (cper_cteq_sim B) _ _ _ _ _ _ _ _ _ _ _ G G G2 G (cclo_sim_dshift B E D r)
    (cclo_sim_dshift_ren B E2 E D r H)) HB).
Qed.

(** A function into a constant family applied at related arguments. *)
Lemma cper_fun_app T B rho delta F F' x x' : cereg rho ->
  cper (TPi T (ty_ren S B)) rho delta F F' -> cper T rho delta x x' ->
  cper B rho delta (capp F x) (capp F' x').
Proof.
  intros G P1 Px; destruct (cper_reg _ _ _ _ _ Px) as (Rx & Rx').
  destruct (cper_reg _ _ _ _ _ P1) as (Rf & Rf').
  assert (Gi : cereg (cenv_ren (fun n => n) rho)) by cregs.
  pose proof (cper_ext _ _ _ _ _ _ _ _ _ G Gi (ceenv_sym _ _ (ceenv_ren_id rho)) (seq_refl _)
                (comp_eq_refl _) (comp_eq_refl _) Rx Rx' Px) as Px1.
  pose proof (cper_pi_app _ _ _ _ _ _ (fun n => n) _ _ G P1 Px1) as Q.
  assert (Gx : cereg (ccons x (cenv_ren (fun n => n) rho))) by cregs.
  apply (proj1 (cper_ty_ren B S _ _ _ _ Gx)) in Q.
  refine (cper_ext _ _ _ _ _ _ _ _ _ _ G _ (seq_refl _) _ _
            (creg_app _ _ Rf Rx) (creg_app _ _ Rf' Rx') Q); [cregs | | |].
  - intros k; apply ceenv_ren_id.
  - apply comp_eq_app; [exact (ceenv_ren_id (fun _ => F) 0) | apply comp_eq_refl].
  - apply comp_eq_app; [exact (ceenv_ren_id (fun _ => F') 0) | apply comp_eq_refl].
Qed.

(** A term renamed past a consed environment reads as the term under
    the environment. *)
Lemma csim_ren_cons w U E D : csim (ceval (tm_ren S w) (ccons U E) D) (ceval w E D).
Proof.
  apply csim_eval; intros m; exists S, dvar; rewrite tm_dsubst_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k; apply vsim_refl]].
Qed.

(** The family of the fiber of [F] over [v], at an argument [u]
    related to itself, is the family's closure at [u]'s value. *)
Lemma hfiber_fam T B F u v E D : cereg E ->
  cper T E D (ceval u E D) (ceval u E D) -> cteq B E D B E D ->
  cper (TPi T (ty_ren S B)) E D (ceval F E D) (ceval F E D) ->
  cper B E D (ceval v E D) (ceval v E D) ->
  cteq (ty_subst1 u (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v))) E D
    (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v))
    (ccons (ceval u E D) E) D.
Proof.
  intros G Hu HB0 HF Hv; rewrite hfiber_path_ty; set (U := ceval u E D).
  assert (GU : cereg (ccons U E)) by (apply cereg_ccons; [apply creg_eval, G | exact G]).
  cbn [cteq ty_head]; split; [| split; [| split; [| split]]].
  - intros sigma r; apply cteq_dshift_ren;
      [apply cereg_shift, G | apply cereg_shift, GU | intros m k; apply vsim_refl |
       exact (cteq_shift _ _ _ _ _ _ _ G G HB0)].
  - apply cteq_dshift_ren; [exact G | exact GU | intros m k; apply vsim_refl | exact HB0].
  - apply cteq_dshift_ren; [exact G | exact GU | intros m k; apply vsim_refl | exact HB0].
  - (* [F u] against [F] renamed, at the consed [u] *)
    rewrite (cper_dshift _ _ _ _ _ _ G).
    pose proof (cper_fun_app _ _ _ _ _ _ _ _ G HF Hu) as P0.
    assert (RF : creg (ceval F E D)) by (apply creg_eval, G).
    assert (RF' : creg (ceval (tm_ren S F) (ccons U E) D)) by (apply creg_eval, GU).
    assert (RU : creg U) by (apply creg_eval, G).
    assert (RV : creg (ceval (var 0) (ccons U E) D)) by (apply creg_eval, GU).
    refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_app _ _ _ _ G)) _).
    refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ GU)
      (ccof_sym _ _ (ccof_eval_app _ _ _ _ GU)) _).
    refine (cper_r_ccof _ _ _ _ (capp (ceval (tm_ren S F) (ccons U E) D) U) _ G
      (creg_app _ _ RF' RV) _ _).
    2: exact (cper_r_sim _ _ _ _ (capp (ceval F E D) U) _ G (creg_app _ _ RF' RU)
         (csim_capp _ _ _ _ (csim_ren_cons F U E D) (csim_refl _)) P0).
    apply ccof_app; [exact RF' | exact RF' | exact RU | exact RV | apply ccof_refl |
      apply ccof_sym, (ccof_var 0 _ _ GU)].
  - rewrite (cper_dshift _ _ _ _ _ _ G).
    exact (cper_r_sim _ _ _ _ (ceval v E D) _ G (creg_eval _ _ _ GU) (csim_ren_cons v U E D) Hv).
Qed.

(** * The predicate at a fiber *)

(** The parts of a fiber valid at every point of the line: [B] equal
    to itself, [F] a function from [T] to [B], and [v] in [B]. *)
Definition fiber_ok (T B : ty) (F v : tm) (rho : cenv) (delta : stage) : Prop :=
  forall sigma x, let E := cenv_shift sigma rho in let D := dscons x (dcomp sigma delta) in
  cteq B E D B E D /\ cper (TPi T (ty_ren S B)) E D (ceval F E D) (ceval F E D) /\
  cper B E D (ceval v E D) (ceval v E D).

(** A fiber is Kan where its base is, also with a dimension inserted,
    and its path type is, with the two dimensions exchanged, as in the
    paper's [HFiber], a Σ type over a path type. *)
Theorem ckan_at_hfiber T B F v T' B' F' v' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at T T' rho rho' delta ->
  (forall sigma y, ckan_at (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
     (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta))) ->
  (forall sigma y, ckan_at (ty_dsubst dswap (ty_dshift B)) (ty_dsubst dswap (ty_dshift B'))
     (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta))) ->
  fiber_ok T B F v rho delta -> fiber_ok T' B' F' v' rho' delta ->
  ckan_at (hfiber T B F v) (hfiber T' B' F' v') rho rho' delta.
Proof.
  intros G G' KT KT1 KB HO HO'; unfold hfiber.
  apply ckan_at_sigma; [exact G | exact G' | exact KT | exact KT1 | | |].
  - intros u u' _; rewrite !hfiber_path_ty.
    apply ckan_at_path; [exact G | exact G' | exact KB].
  - intros u sigma x E D Hu; destruct (HO sigma x) as (HB & HF & Hv).
    exact (hfiber_fam _ _ _ _ _ _ _ (cereg_shift _ _ G) Hu HB HF Hv).
  - intros u sigma x E D Hu; destruct (HO' sigma x) as (HB & HF & Hv).
    exact (hfiber_fam _ _ _ _ _ _ _ (cereg_shift _ _ G') Hu HB HF Hv).
Qed.
