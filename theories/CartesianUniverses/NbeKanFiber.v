(** The parts of the Kan equation of Glue types that compose in a
    fiber, in C4's completeness model (C4's Norm, part (n3d8g5a),
    docs/plans/c4-norm.md): the family of the fiber of [F] over [v] at
    a related argument is its closure there, so the fiber is Kan where
    its base and its line of paths in [B] are, as a Σ type over a path
    type (NbeKanSigma.v, NbeKanPath.v), at a level [l].

    Source: Written here, following C3's NbeKanFiber.v
    (CartesianCircle), with a level on [ckan_at] and C4's relations:
    the family's closure is built from [teq_path] (NbePer.v), whose
    relations at the line and its ends are [cper] at the left closure
    (NbePerLeft.v's [cteq_cper]), and the renaming of [B] on the right
    is read by NbeSimLevels.v's [teq_sim_lvl] ([cteq_ty_ren_r], new),
    where C3 reads both by [cper_cteq_sim]; C4's [cper_pi_app]
    (NbeSemPi.v) applies a function without renaming its environment.
    C4's [ckan_at_sigma] also asks the family under renamings of the
    line's environments, so [fiber_ok] asks the fiber's parts there
    too. C3's file follows C2's NbeKanFiber.v (CartesianGlue) and C2's
    OpenFiber.v ([ocompty_hfiber] and [kan_comp_hfiber]), for the
    definitions of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.7 ([HFiber], pp. 442–443). As there, the fiber is Kan
    from its components ([ckan_at_sigma], [ckan_at_path]), not from
    smaller types.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanGlueOn,
    CartesianUniverses.NbeKanSigma, CartesianUniverses.NbeKanPath,
    CartesianUniverses.FiberTyping, CartesianUniverses.NbeSemPi,
    CartesianUniverses.NbePerLeft, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSimLevels, CartesianUniverses.NbeSemS1indNe,
    CartesianUniverses.NbeBeta, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanGlueOn NbeKanSigma NbeKanPath.
From Loquat.CartesianUniverses Require Import FiberTyping NbeSemPi NbePerLeft NbeSemDsubst
  NbeSimLevels NbeSemS1indNe NbeBeta.
Import ListNotations.

(** * Renaming the right closure *)

(** A right closure renamed by [ξ] is the closure under its environment
    read through [ξ]. *)
Lemma cteq_ty_ren_r l A rho delta B xi rho' delta' : cereg rho -> cereg rho' ->
  cteq l A rho delta (ty_ren xi B) rho' delta' <-> cteq l A rho delta B (fun k => rho' (xi k)) delta'.
Proof.
  intros G G'; assert (Gx : cereg (fun k => rho' (xi k))) by (intros k; apply G').
  pose proof (cclo_sim_ren_r B xi rho' delta') as K.
  pose proof (cclo_sim_refl A rho delta) as K0.
  split; intros (R & D); exists R.
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G') false _ _ _ _ _ _ G Gx K0 K).
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G Gx) true _ _ _ _ _ _ G G' K0 K).
Qed.

(** The line of the fiber's paths, [B] with a dimension consed, against
    [B] renamed past the first variable of an environment. *)
Lemma cteq_dshift_ren l B E D E' r : cereg E -> cereg E' -> cteq l B E D B (fun k => E' (S k)) D ->
  cteq l (ty_dshift B) E (dscons r D) (ty_dshift (ty_ren S B)) E' (dscons r D).
Proof.
  intros G G' HB; unfold ty_dshift; apply (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G G').
  apply (cteq_ty_ren_r _ _ _ _ _ _ _ _ G G'); exact HB.
Qed.

(** * The family of a fiber *)

(** A function into a constant family applied at related arguments. *)
Lemma cper_fun_app T B rho delta F F' x x' : cereg rho ->
  cper (TPi T (ty_ren S B)) rho delta F F' -> cper T rho delta x x' ->
  cper B rho delta (capp F x) (capp F' x').
Proof.
  intros G P1 Px; destruct (cper_reg _ _ _ _ _ Px) as (Rx & _).
  pose proof (cper_pi_app _ _ _ _ _ _ _ _ G P1 Px) as Q.
  exact (proj1 (cper_ty_ren B S _ _ _ _ (cereg_ccons _ _ Rx G)) Q).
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
Lemma hfiber_fam l T B F u v E D : cereg E ->
  cper T E D (ceval u E D) (ceval u E D) -> cteq l B E D B E D ->
  cper (TPi T (ty_ren S B)) E D (ceval F E D) (ceval F E D) ->
  cper B E D (ceval v E D) (ceval v E D) ->
  cteq l (ty_subst1 u (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v))) E D
    (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S F) (var 0)) (tm_ren S v))
    (ccons (ceval u E D) E) D.
Proof.
  intros G Hu HB0 HF Hv; rewrite hfiber_path_ty; set (U := ceval u E D).
  assert (RU : creg U) by (apply creg_eval, G).
  assert (GU : cereg (ccons U E)) by (apply cereg_ccons; [exact RU | exact G]).
  eexists; eapply teq_path with
    (RA := fun sigma r => cper (ty_dshift B) (cenv_shift sigma E) (dscons r (dcomp sigma D)))
    (RA0 := cper (ty_dshift B) E (dscons d0 D)) (RA1 := cper (ty_dshift B) E (dscons d1 D)).
  - intros sigma r.
    destruct HB0 as (R0 & D0); destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D0 G G sigma) as (R1 & D1 & _).
    apply cteq_cper; [apply cereg_shift, G | apply cereg_shift, GU |].
    apply cteq_dshift_ren; [apply cereg_shift, G | apply cereg_shift, GU | exists R1; exact D1].
  - apply cteq_cper; [exact G | exact GU |]; apply cteq_dshift_ren; [exact G | exact GU | exact HB0].
  - apply cteq_cper; [exact G | exact GU |]; apply cteq_dshift_ren; [exact G | exact GU | exact HB0].
  - (* [F u] against [F] renamed, at the consed [u] *)
    rewrite (cper_dshift _ _ _ _ _ _ G).
    pose proof (cper_fun_app _ _ _ _ _ _ _ _ G HF Hu) as P0.
    assert (RF : creg (ceval F E D)) by (apply creg_eval, G).
    assert (RF' : creg (ceval (tm_ren S F) (ccons U E) D)) by (apply creg_eval, GU).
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
  - apply releq_refl.
Qed.

(** * The predicate at a fiber *)

(** The parts of a fiber at a closure: [B] equal to itself, [F] a
    function from [T] to [B], and [v] in [B]. *)
Definition fiber_at (l : nat) (T B : ty) (F v : tm) (E : cenv) (D : stage) : Prop :=
  cteq l B E D B E D /\ cper (TPi T (ty_ren S B)) E D (ceval F E D) (ceval F E D) /\
  cper B E D (ceval v E D) (ceval v E D).

(** The parts of a fiber valid at every point of the line, also under
    renamings of the line's environments, as [ckan_at_sigma] asks of
    its family. *)
Definition fiber_ok (l : nat) (T B : ty) (F v : tm) (rho : cenv) (delta : stage) : Prop :=
  (forall sigma x, fiber_at l T B F v (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) /\
  (forall xi sigma x, fiber_at l T B F v (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma (dscons x delta))).

(** A fiber is Kan where its base is, also with a dimension inserted,
    and its path type is, with the two dimensions exchanged, as in the
    paper's [HFiber], a Σ type over a path type. *)
Theorem ckan_at_hfiber l T B F v T' B' F' v' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l T T' rho rho' delta ->
  (forall sigma y, ckan_at l (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
     (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta))) ->
  (forall sigma y, ckan_at l (ty_dsubst dswap (ty_dshift B)) (ty_dsubst dswap (ty_dshift B'))
     (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta))) ->
  fiber_ok l T B F v rho delta -> fiber_ok l T' B' F' v' rho' delta ->
  ckan_at l (hfiber T B F v) (hfiber T' B' F' v') rho rho' delta.
Proof.
  intros G G' KT KT1 KB (HO & HOr) (HO' & _); unfold hfiber.
  apply ckan_at_sigma; [exact G | exact G' | exact KT | exact KT1 | | | |].
  - intros u u' _; rewrite !hfiber_path_ty.
    apply ckan_at_path; [exact G | exact G' | exact KB].
  - intros u sigma x E D Hu; destruct (HO sigma x) as (HB & HF & Hv).
    exact (hfiber_fam _ _ _ _ _ _ _ _ (cereg_shift _ _ G) Hu HB HF Hv).
  - intros u sigma x E D Hu; destruct (HO' sigma x) as (HB & HF & Hv).
    exact (hfiber_fam _ _ _ _ _ _ _ _ (cereg_shift _ _ G') Hu HB HF Hv).
  - intros u xi sigma x E D Hu; destruct (HOr xi sigma x) as (HB & HF & Hv).
    exact (hfiber_fam _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G)) Hu HB HF Hv).
Qed.
