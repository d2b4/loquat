(** The data of a pair in the guarded gluing judgments of C5
    (GluingGuard.v): NbeSemGuardSdata.v's data, with the type and the
    ends judged at [P :: Γ], the path's guarded gluing judgment and its
    constancy under [α] at every guarded glued substitution
    ([ggsdata]), which gives ScontrData.v's [sdata] at each guarded
    instance ([ggsdata_inst]), the path's instances judged
    ([ggsdata_papp]), and holds under a dimension binder
    ([ggsdata_shift]); the guarded judgments at fewer hypotheses
    ([ggsem_tm_le]). Part (n5d5e4c3g2) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemGuardSdata.v, restated
    over guarded glued substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingGuardPath NbeSemGuardSdata GluingWeaken Presupposition.
From Loquat.CartesianTarget Require Export GluingGuardDsubst.
Import ListNotations.

(** * Fewer hypotheses *)

Lemma ggenv_le psi phi Gamma P c k Delta tau rho delta : cof_le psi phi -> wf_ctx phi (P :: Gamma) ->
  ggenv psi Gamma P c k Delta tau rho delta -> ggenv phi Gamma P c k Delta tau rho delta.
Proof.
  intros Hi HG ((Hs & _ & H) & K & Hh); split; [| exact (Logic.conj K Hh)].
  exact (Logic.conj (csat_cof_le _ _ _ Hi Hs) (Logic.conj HG H)).
Qed.

Lemma ggsem_ty_le psi phi Gamma P c k A : cof_le psi phi -> wf_ctx phi (P :: Gamma) ->
  ggsem_ty phi Gamma P c k A -> ggsem_ty psi Gamma P c k A.
Proof. intros Hi HG (l & I); exists l; intros Delta tau rho delta Hg; exact (I _ _ _ _ (ggenv_le _ _ _ _ _ _ _ _ _ _ Hi HG Hg)). Qed.

Lemma ggsem_tm_le psi phi Gamma P c k t A : cof_le psi phi -> wf_ctx phi (P :: Gamma) ->
  ggsem_tm phi Gamma P c k t A -> ggsem_tm psi Gamma P c k t A.
Proof. intros Hi HG I Delta tau rho delta Hg; exact (I _ _ _ _ (ggenv_le _ _ _ _ _ _ _ _ _ _ Hi HG Hg)). Qed.

(** * The data *)

(** NbeSemGuardSdata.v's [cgsdata], with the type and the ends judged
    at [P :: Γ], the path's guarded gluing judgment, and its equation
    with the constant path under [α] at every guarded glued
    substitution, as GluingGuardIdPair.v's [ggsem_T_idpair] asks it. *)
Definition ggsdata phi Gamma P c k A a0 a1 a p : Prop :=
  (wf_ty phi (P :: Gamma) A /\ has_ty phi (P :: Gamma) a0 A /\ has_ty phi (P :: Gamma) a1 A) /\
  (gsem_ty phi (P :: Gamma) A /\ gsem_tm phi (P :: Gamma) a0 A /\ gsem_tm phi (P :: Gamma) a1 A) /\
  cgsdata phi Gamma P c k A a0 a1 a p /\ ggsem_tm phi Gamma P c k p (TPath (ty_dshift A) a0 a1) /\
  forall Delta tau rho delta, ggenv phi Gamma P c k Delta tau rho delta ->
    tm_eq [csubst delta a] Delta (tm_subst tau (tm_dsubst delta p))
      (tm_subst tau (tm_dsubst delta (plam (tm_dshift a0))))
      (ty_subst tau (ty_dsubst delta (TPath (ty_dshift A) a0 a1))).

Lemma ty_inst_path tau delta A a0 a1 :
  ty_subst tau (ty_dsubst delta (TPath (ty_dshift A) a0 a1))
  = TPath (ty_dshift (ty_subst tau (ty_dsubst delta A))) (tm_subst tau (tm_dsubst delta a0))
      (tm_subst tau (tm_dsubst delta a1)).
Proof. cbn [ty_dsubst ty_subst]; now rewrite ty_dsubst_up_shift, ty_subst_dshift. Qed.

Lemma tm_inst_plam_shift tau delta a0 :
  tm_subst tau (tm_dsubst delta (plam (tm_dshift a0))) = plam (tm_dshift (tm_subst tau (tm_dsubst delta a0))).
Proof. cbn [tm_dsubst tm_subst]; now rewrite tm_dsubst_up_shift, tm_subst_dshift. Qed.

Section Data.

Variables (phi : list cof) (Gamma : list ty) (P : ty) (c : cof) (k : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : ggsdata phi Gamma P c k A a0 a1 a p.

Local Notation PA := (TPath (ty_dshift A) a0 a1).

Lemma ggsdata_cpath : cgsem_tm_eq phi Gamma P c k p p PA.
Proof. exact (cgv_at _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 (proj1 (proj2 (proj2 D))))))). Qed.

Lemma ggsdata_path_ty : ggsem_ty phi Gamma P c k PA.
Proof.
  pose proof D as ((WA & T0 & T1) & (IA & I0 & I1) & (V0 & V1 & Vp & _) & _).
  apply ggsem_W_path.
  - intros zeta; exact (proj1 (Vp zeta)).
  - exact (ggsem_ty_of _ _ _ _ _ _ (gsem_ty_dshift _ _ _ WA IA)).
  - intros b; rewrite ty_dsubst1_shift; destruct b; assumption.
  - intros b; rewrite ty_dsubst1_shift; destruct b; apply ggsem_tm_of; assumption.
Qed.

(** ScontrData.v's [sdata] at each guarded instance. *)
Lemma ggsdata_inst Delta tau rho delta : ggenv phi Gamma P c k Delta tau rho delta ->
  sdata [] Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta a0))
    (tm_subst tau (tm_dsubst delta a1)) (csubst delta a) (tm_subst tau (tm_dsubst delta p)).
Proof.
  intros Hg; pose proof D as ((WA & T0 & T1) & _ & _ & Ip & Eh).
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ ggsdata_path_ty Ip _ _ _ _ Hg) as (l & G).
  pose proof (gl_typed _ _ _ _ _ _ _ _ G) as Tp; rewrite ty_inst_path in Tp.
  pose proof (Eh _ _ _ _ Hg) as E; rewrite ty_inst_path, tm_inst_plam_shift in E.
  split; [exact (genv_wf_ty _ _ _ _ _ _ (proj1 Hg) _ WA) |].
  split; [exact (genv_has_ty _ _ _ _ _ _ (proj1 Hg) _ _ T0) |].
  split; [exact (genv_has_ty _ _ _ _ _ _ (proj1 Hg) _ _ T1) |].
  exact (Logic.conj Tp (Logic.conj E (proj2 (tm_eq_has_ty _ _ _ _ _ E)))).
Qed.

Lemma ggsdata_papp r : ggsem_tm phi Gamma P c k (papp p r) A.
Proof.
  pose proof (ggsem_T_papp _ _ _ _ _ _ _ _ _ r ggsdata_cpath (proj1 (proj2 (proj2 (proj2 D))))) as H.
  now rewrite ty_dsubst1_shift in H.
Qed.

End Data.

(** * Under a dimension binder *)

Lemma ggsdata_shift phi Gamma P c k A a0 a1 a p : ggsdata phi Gamma P c k A a0 a1 a p ->
  ggsdata (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift c) (tm_dshift k)
    (ty_dshift A) (tm_dshift a0) (tm_dshift a1) (cshift a) (tm_dshift p).
Proof.
  intros D; pose proof D as ((WA & T0 & T1) & (IA & I0 & I1) & Dc & Ip & Eh).
  pose proof (wf_ty_wf_ctx _ _ _ WA) as HG.
  split; [exact (Logic.conj (wf_ty_dshift _ _ _ WA) (Logic.conj (has_ty_dshift _ _ _ _ T0) (has_ty_dshift _ _ _ _ T1))) |].
  split; [exact (Logic.conj (gsem_ty_dshift _ _ _ WA IA)
    (Logic.conj (gsem_tm_dshift _ _ _ _ T0 I0) (gsem_tm_dshift _ _ _ _ T1 I1))) |].
  split; [exact (cgsdata_shift _ _ _ _ _ _ _ _ _ _ Dc) |].
  split.
  - rewrite <- ty_dshift_path; exact (ggsem_tm_dshift _ _ _ _ _ _ _ HG (ggsdata_cpath _ _ _ _ _ _ _ _ _ _ D) Ip).
  - intros Delta tau rho delta Hg.
    pose proof (Eh _ _ _ _ (ggenv_dsubst dshift _ _ _ _ _ _ _ _ _ HG Hg)) as E.
    rewrite <- tm_dshift_plam_shift, <- ty_dshift_path.
    unfold cshift, tm_dshift, ty_dshift; rewrite csubst_comp, !tm_dsubst_comp, ty_dsubst_comp; exact E.
Qed.


(** * Examples *)

(** The constant path at [true], guarded by [⊤], with a guarded boolean
    in the context, as NbeSemGuardSdata.v's [cgsdata_refl_true]. *)
Example ggsdata_refl_true : ggsdata [] [] TBool ctop ttrue TBool ttrue ttrue ctop (plam ttrue).
Proof.
  pose proof (C_cons _ _ _ (C_nil []) (W_bool [] [] (C_nil []))) as W1.
  pose proof (W_bool _ _ W1) as HB.
  pose proof (T_true _ _ W1) as Ht.
  assert (Hp : has_ty [] [TBool] (plam ttrue) (TPath (ty_dshift TBool) ttrue ttrue)).
  { apply T_plam; cbn; [exact HB | exact Ht | apply Typing.E_refl, Ht | apply Typing.E_refl, Ht]. }
  assert (H0 : csem_ctx [] []) by apply csem_ctx_nil.
  assert (H1 : csem_ctx [] [TBool]) by exact (csem_ctx_cons _ _ _ H0 (csem_bool _ _ H0)).
  assert (Hc : cgsem_tm_eq [] [] TBool ctop ttrue ttrue ttrue TBool)
    by exact (cgsem_tm_of _ _ _ _ _ _ _ _ (csem_true _ _ H1)).
  split; [exact (Logic.conj HB (Logic.conj Ht Ht)) |].
  split; [exact (Logic.conj (gsem_W_bool _ _) (Logic.conj (gsem_T_true _ _) (gsem_T_true _ _))) |].
  split.
  { split; [| split; [| split]]; intros zeta; [exact Hc | exact Hc | exact cgsem_plam_true |].
    refine (cgsem_tm_le _ _ _ _ _ _ _ _ _ _ cgsem_plam_true); intros z []. }
  split.
  - apply ggsem_tm_of, gsem_T_plam; cbn; [exact HB | exact Ht | apply Typing.E_refl, Ht | apply Typing.E_refl, Ht
      | apply gsem_W_bool | apply gsem_T_true].
  - intros Delta tau rho delta Hg.
    pose proof (genv_has_ty _ _ _ _ _ _ (proj1 Hg) _ _ Hp) as H.
    apply Typing.E_refl; exact (CofStability.has_ty_cof_weaken _ _ _ _ _ H).
Qed.
