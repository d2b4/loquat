(** C4's rule of [s1ind] at a stage where both scrutinees read one
    normal form of the circle, stably where it is [base] or [loop] (the
    case [s1per_nf] of the circle's relation [s1per], NbePerS1.v): by
    the rule at [base] (NbeSemS1indStage.v), at [loop] at a dimension
    variable (NbeSemS1indLoop.v) or at a neutral (NbeSemS1indNe.v),
    [loop] at an endpoint reading [base]. The result is the disjunct,
    neutral or related, that NbeCperStat.v's [cper_reflect] asks at each
    stage. Its instance at the [s1ind] of a variable (NbeS1indVar.v's
    [s1var]) takes its premises from NbeS1indCtx.v, for a motive valid
    at every substitution of dimensions and substitutions related in
    [s1var]'s context, so that the case applies to the base and the tube
    of a stuck composition.

    Source: Written here, following C3's NbeSemS1indNf.v (CartesianCircle),
    unchanged but for C4's relations at the circle and its levels
    (part (n3d8d4b4c) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemS1indLoop,
    CartesianUniverses.NbeS1indCtx, CartesianUniverses.NbeSemEquiv,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeSemS1indLoop NbeS1indCtx.
From Loquat.CartesianUniverses Require Import NbeSemEquiv.

(** * The rule at one normal form *)

Section S1ind.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (b b' l l' x x' : tm) (lC : nat).
Hypotheses (HC : csem_ty_lvl phi (TS1 :: Gamma) lC C C')
  (HCl : csem_ty_lvl phi (TS1 :: Gamma) lC C C)
  (HCd : csem_wf_ty (cshift_ctx phi) (TS1 :: dshift_ctx Gamma) (ty_dshift C))
  (Hb : csem_tm_eq phi Gamma b b' (ty_subst1 tbase C))
  (Hl : csem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l'
          (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
  (Hl0 : csem_tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C))
  (Hl1 : csem_tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C))
  (Hx : csem_tm_eq phi Gamma x x' TS1).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation A := (ty_subst (scons (tm_subst tau x) tau) C).
Local Notation X := (ceval (tm_subst tau x) rho delta).
Local Notation X' := (ceval (tm_subst tau' x') rho' delta).
Local Notation c := (ceval (s1ind (ty_subst (up tau) C) (tm_subst tau b) (tm_subst (dlift tau) l)
                              (tm_subst tau x)) rho delta).
Local Notation c' := (ceval (s1ind (ty_subst (up tau') C') (tm_subst tau' b')
                               (tm_subst (dlift tau') l') (tm_subst tau' x')) rho' delta).

Theorem s1ind_stage_nf sigma t :
  crnf (comp_shift sigma X) t -> crnf (comp_shift sigma X') t ->
  cs1stab (comp_shift sigma X) t -> cs1stab (comp_shift sigma X') t ->
  (exists e, nterm e /\
     cneu lC (uels lC) A (cenv_shift sigma rho) (dcomp sigma delta) c sigma e /\
     cneu lC (uels lC) A (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e) \/
  cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c').
Proof.
  intros N N' S S'.
  assert (Bs : (forall s, crnf (comp_shift s (comp_shift sigma X)) tbase) ->
               (forall s, crnf (comp_shift s (comp_shift sigma X')) tbase) ->
               cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c'))
    by exact (s1ind_stage_base _ _ _ _ _ _ _ _ _ _ _ HCl Hb Hx _ _ _ _ _ Hs G G' E sigma).
  destruct t; try (left; refine (s1ind_stage_ne _ _ _ _ _ _ _ _ _ _ _ HC HCl HCd Hb Hl Hx _ _ _ _ _ Hs G G' E sigma _ _ N N');
    intros [Q | (j & Q)]; discriminate).
  - right; apply Bs; [exact (S (or_introl eq_refl)) | exact (S' (or_introl eq_refl))].
  - destruct d as [| | j]; right.
    + apply Bs; [exact (S (or_intror (ex_intro _ _ eq_refl))) | exact (S' (or_intror (ex_intro _ _ eq_refl)))].
    + apply Bs; [exact (S (or_intror (ex_intro _ _ eq_refl))) | exact (S' (or_intror (ex_intro _ _ eq_refl)))].
    + apply (s1ind_stage_loop _ _ _ _ _ _ _ _ _ _ _ HCl HCd Hb Hl Hl0 Hl1 Hx _ _ _ _ _ Hs G G' E sigma j);
        [exact (S (or_intror (ex_intro _ _ eq_refl))) | exact (S' (or_intror (ex_intro _ _ eq_refl)))].
Qed.

End S1ind.

(** * At the [s1ind] of a variable *)

Section Var.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (lC : nat).
Hypotheses (HK : csv phi (TS1 :: Gamma) C C')
  (HCm : csem_ty_lvl phi (TS1 :: s1vctx C Gamma) lC (ty_ren (up_ren (fun k => 3 + k)) C)
     (ty_ren (up_ren (fun k => 3 + k)) C'))
  (HCl : csem_ty_lvl phi (TS1 :: s1vctx C Gamma) lC (ty_ren (up_ren (fun k => 3 + k)) C)
     (ty_ren (up_ren (fun k => 3 + k)) C)).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per (s1vctx C Gamma) delta tau rho tau' rho').

Local Notation Cr := (ty_ren (up_ren (fun k => 3 + k)) C).
Local Notation X := (ceval (tau 0) rho delta).
Local Notation X' := (ceval (tau' 0) rho' delta).

Corollary s1v_stage_nf sigma t :
  crnf (comp_shift sigma X) t -> crnf (comp_shift sigma X') t ->
  cs1stab (comp_shift sigma X) t -> cs1stab (comp_shift sigma X') t ->
  (exists e, nterm e /\
     cneu lC (uels lC) (ty_subst (scons (tau 0) tau) Cr) (cenv_shift sigma rho) (dcomp sigma delta)
       (ceval (tm_subst tau (s1var C)) rho delta) sigma e /\
     cneu lC (uels lC) (ty_subst (scons (tau 0) tau) Cr) (cenv_shift sigma rho) (dcomp sigma delta)
       (ceval (tm_subst tau' (s1var C')) rho' delta) sigma e) \/
  cper (ty_subst (scons (tau 0) tau) Cr) (cenv_shift sigma rho) (dcomp sigma delta)
    (comp_shift sigma (ceval (tm_subst tau (s1var C)) rho delta))
    (comp_shift sigma (ceval (tm_subst tau' (s1var C')) rho' delta)).
Proof.
  pose proof (csv_id _ _ _ _ HK) as HC0. pose proof (csv_dshift _ _ _ _ HK) as HCd0.
  pose proof (s1v_csv _ _ _ _ HK) as K.
  exact (s1ind_stage_nf _ _ _ _ _ _ _ _ _ _ _ HCm HCl (csem_ty_wf_l _ _ _ _ (csv_dshift _ _ _ _ K))
    (s1v_branch_base _ _ _ _ HC0 HCd0) (s1v_loop _ _ _ _ HK) (s1v_loop_end _ _ _ _ HK false)
    (s1v_loop_end _ _ _ _ HK true) (s1v_scrut _ _ _ _ HC0 HCd0) _ _ _ _ _ Hs G G' E sigma t).
Qed.

End Var.
