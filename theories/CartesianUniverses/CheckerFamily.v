(** The family of a closure's head at a term's value, for C4's
    checker. A closure related to a type equal to one with a former at
    its head, unfolded at a fuel to a closure with that former at its
    head, has its family, at the value of a term of the type's domain in
    the environment of the context's closures, related to the type's
    family at the term ([crel_former_fst]), by the model's motives
    (NbeSemMotive.v) and the parts of equal types with the former at
    their head (CheckerParts.v). So the checker can check a pair's
    second component and infer the type of an application or of a
    second projection. Its instances at Π and Σ are [crel_pi_fst] and
    [crel_sigma_fst]. Part (e3d3b4a) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, from CheckerPair.v's
    [crel_sigma_fst], which stated it for Σ, after CheckerParts.v's
    section [Former], and NbeSemMotive.v's [csem_motive].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Import NbeSemComplete NbeRenLaws NbeSemMotive SubstOrder GluingParts
  Presupposition CheckerCtx CheckerHead CheckerParts.
Import ListNotations.

(** * A former's family at a value *)

Section Former.

(** A former as in CheckerParts.v's section [Former], whose valid types
    have valid families. *)
Variable K : ty -> ty -> ty.
Hypothesis HK : forall A B rho delta, lhead (K A B) rho delta.
Hypothesis Hp : forall l A B rho delta A1 B1 rho1 delta1, cereg rho -> cereg rho1 ->
  cteq l (K A B) rho delta (K A1 B1) rho1 delta1 ->
  cteq l A rho delta A1 rho1 delta1 /\
  forall a a', cper A rho delta a a' -> cteq l B (ccons a rho) delta B1 (ccons a' rho1) delta1.
Hypothesis HI : forall Gamma A B, wf_ty [] Gamma (K A B) -> wf_ty [] (A :: Gamma) B.

(** A closure related to a type equal to [K X Y], unfolded at a fuel to
    some [K A' B']: its family, at the value of a term of [X] in the
    environment of the context's closures, is related to [Y]'s instance
    at that term. *)
Theorem crel_former_fst Gamma D T X Y A rho delta m A' B' rho' delta' u : crel_ctx Gamma D ->
  crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (K X Y) T ->
  cwhd m A rho delta = (K A' B', rho', delta') -> has_ty [] Gamma u X ->
  crel_ty Gamma (ty_subst1 u Y) (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta').
Proof.
  intros HD HC E Ew Hu.
  pose proof (crel_cwhd _ _ _ _ _ _ m HC E (fun _ => HK X Y _ _)) as Hc; rewrite Ew in Hc; destruct Hc as (Gr' & l & Hz).
  pose proof (cereg_senv_reg _ (crel_ctx_reg _ _ HD)) as GD.
  pose proof (HI _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E))) as WY.
  pose proof (cereg_ccons _ _ (creg_eval u _ dvar (GD (fun k => k))) Gr') as GI.
  split; [exact GI |].
  pose proof (proj1 (csem_of_wf _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E)))) as HG.
  destruct (csem_motive _ _ _ _ _ (csem_of_wf _ _ WY)) as (lM & M); exists (max lM l); intros zeta.
  set (E0 := cenv_ctx Gamma zeta); pose proof (cereg_cenv_ctx Gamma zeta) as G0.
  pose proof (cereg_ren zeta _ Gr') as G1; pose proof (crel_has _ _ _ _ Hu HD zeta) as Ha.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG (Instances.sat_nil dvar)) G0 (GD zeta)
    (csub_senv _ _ HD zeta)) as El.
  pose proof (proj2 (Hp _ _ _ _ _ _ _ _ _ G0 G1 (Hz zeta)) _ _ Ha) as Hf.
  assert (Ha0 : cper (ty_subst var X) E0 dvar (ceval u E0 dvar) (ceval u E0 dvar))
    by (rewrite ty_subst_id; exact (cper_refl _ _ _ _ _ G0 Ha)).
  pose proof (M _ _ _ _ _ _ _ (Instances.sat_nil dvar) G0 G0 El Ha0) as Mo.
  rewrite <- ty_subst1_up, !ty_subst_up_var in Mo.
  assert (Ee : ceenv (ccons (ceval u (senv D zeta) dvar) (cenv_ren zeta rho'))
    (cenv_ren zeta (ccons (ceval u (senv D (fun k => k)) dvar) rho'))).
  { intros [| k]; [| apply comp_eq_refl]; apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_ren_eval |].
    exact (comp_eq_eval _ _ _ _ _ (senv_ren _ _ HD zeta (fun k => k)) (seq_refl _)). }
  pose proof (cereg_ccons _ _ (creg_eval u E0 dvar G0) G0) as Ga.
  pose proof (cereg_ccons _ _ (creg_eval u _ dvar (GD zeta)) G1) as Ga'.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 Ga' G0 (cereg_ren _ _ GI) (fun k => comp_eq_refl _) (seq_refl _) Ee
    (seq_refl _) _).
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ G0 Ga Ga'
    (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) (cteq_sym _ _ _ _ _ _ _ Ga G0 Mo))
    (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) Hf)).
Qed.

End Former.

(** * Π and Σ *)

(** At the value of a term of the domain, the family is related to the
    family's instance at it. *)
Theorem crel_pi_fst Gamma D T X Y A rho delta m A' B' rho' delta' u : crel_ctx Gamma D ->
  crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TPi X Y) T ->
  cwhd m A rho delta = (TPi A' B', rho', delta') -> has_ty [] Gamma u X ->
  crel_ty Gamma (ty_subst1 u Y) (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta').
Proof.
  apply crel_former_fst;
    [intros; exact I | exact cteq_pi_dom_parts | intros Gamma0 A0 B0 W; exact (proj2 (wf_pi_inv _ _ _ _ W))].
Qed.

Theorem crel_sigma_fst Gamma D T X Y A rho delta m A' B' rho' delta' u : crel_ctx Gamma D ->
  crel_ty Gamma T (A, rho, delta) -> ty_eq [] Gamma (TSigma X Y) T ->
  cwhd m A rho delta = (TSigma A' B', rho', delta') -> has_ty [] Gamma u X ->
  crel_ty Gamma (ty_subst1 u Y) (B', ccons (ceval u (senv D (fun k => k)) dvar) rho', delta').
Proof.
  apply crel_former_fst;
    [intros; exact I | exact cteq_sigma_parts | intros Gamma0 A0 B0 W; exact (proj2 (wf_sigma_inv _ _ _ _ W))].
Qed.
