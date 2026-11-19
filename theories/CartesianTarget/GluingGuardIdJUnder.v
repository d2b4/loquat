(** [idJ_under] in the guarded gluing judgments of C5 (GluingGuard.v):
    [idJ_pair] under the pair's path, what [vidJ] evaluates at a pair
    (NbeIdJPair.v), glued at the context headed by the path's type
    guarded by the pair's cofibration at the constant path
    ([ggsem_idJ_under]): GluingGuardIdJ.v's [ggsem_idJ_pair] at the
    pair's data weakened past the head, the head as the pair's path
    ([ggsdata_wk]), the motive weakened under its binder by
    GluingWeakenUp.v. Part (n5d5e4c4b) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemGuardWk.v
    ([cgsdata_wk], [cgsem_idJ_under]), restated over guarded glued
    substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeSemGuardWk GluingWeaken GluingWeakenUp NbeKanPair
  NbeIdJPair.
From Loquat.CartesianTarget Require Export GluingGuardIdJ.

Section IdJUnder.

Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm) (a : cof) (C : ty) (c : tm).
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis WA : wf_ty phi Gamma A.
Hypothesis T0 : has_ty phi Gamma a0 A.
Hypothesis T1 : has_ty phi Gamma a1 A.
Hypothesis IA : gsem_ty phi Gamma A.
Hypothesis I0 : gsem_tm phi Gamma a0 A.
Hypothesis I1 : gsem_tm phi Gamma a1 A.
Hypothesis H0 : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0)
  (ty_dsubst zeta A).
Hypothesis H1 : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1)
  (ty_dsubst zeta A).
Hypothesis KA : ckp phi Gamma A A.
Hypothesis HS : wf_ty phi Gamma (singleton A a1).
Hypothesis KC : ckp phi (singleton A a1 :: Gamma) C C.
Hypothesis WC : wf_ty phi (singleton A a1 :: Gamma) C.
Hypothesis IC : gsem_ty phi (singleton A a1 :: Gamma) C.
Hypothesis Tc : has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C).
Hypothesis Ic : gsem_tm phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C).
Hypothesis Hc : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta c)
  (ty_dsubst zeta (ty_subst1 (pair a1 (trefl a1)) C)).

Local Notation PA := (TPath (ty_dshift A) a0 a1).
Local Notation k0 := (plam (tm_dshift a0)).

Lemma wf_path_A : wf_ty phi Gamma PA.
Proof.
  apply W_path; [exact (wf_ty_dshift _ _ _ WA) | |]; rewrite ty_dsubst1_shift; assumption.
Qed.

Lemma wf_ctx_PA : wf_ctx phi (PA :: Gamma).
Proof. exact (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ WA) wf_path_A). Qed.

Lemma csem_PA : forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta PA).
Proof. intros zeta; exact (csem_ty_wf_l _ _ _ _ (csv_path_ckp _ _ _ _ _ _ KA H0 H1 zeta)). Qed.

Lemma ty_ren_PA : ty_ren S PA = TPath (ty_dshift (ty_ren S A)) (tm_ren S a0) (tm_ren S a1).
Proof. cbn [ty_ren]; unfold ty_dshift; rewrite ty_dsubst_ren; reflexivity. Qed.

Lemma tm_ren_k0 : plam (tm_dshift (tm_ren S a0)) = tm_ren S k0.
Proof. cbn [tm_ren]; unfold tm_dshift; rewrite tm_dsubst_ren; reflexivity. Qed.

(** The pair's data at [Γ], weakened under its path's type guarded by
    [α] at the constant path, the head as the path. *)
Lemma ggsdata_wk : ggsdata phi Gamma PA a k0 (ty_ren S A) (tm_ren S a0) (tm_ren S a1) a (var 0).
Proof.
  pose proof (ren_ok_shift Gamma PA) as Ro.
  split; [split; [|split] |].
  - exact (wf_ty_ren _ _ _ _ _ Ro wf_ctx_PA WA).
  - exact (has_ty_ren _ _ _ _ _ _ Ro wf_ctx_PA T0).
  - exact (has_ty_ren _ _ _ _ _ _ Ro wf_ctx_PA T1).
  - split; [split; [|split] |].
    + exact (gsem_ty_wk _ _ _ _ WA IA).
    + exact (gsem_tm_wk _ _ _ _ _ T0 I0).
    + exact (gsem_tm_wk _ _ _ _ _ T1 I1).
    + split; [exact (cgsdata_wk _ _ _ _ _ _ H0 H1 csem_PA) |].
      rewrite <- ty_ren_PA; split.
      * exact (ggsem_tm_of _ _ _ _ _ _ _ (gsem_var _ _ _ _ (in_here _ _))).
      * intros Delta tau rho delta Hg; rewrite tm_ren_k0; exact (proj2 (proj2 Hg)).
Qed.

(** [idJ_pair] under the pair's path, glued at the motive at the pair
    of the weakened start and the head. *)
Theorem ggsem_idJ_under : ggsem_tm phi Gamma PA a k0 (idJ_under A C c a)
  (ty_subst1 (pair (tm_ren S a0) (idpair a (var 0))) (ty_ren (up_ren S) C)).
Proof.
  pose proof (ren_ok_shift Gamma PA) as Ro.
  assert (HB' : forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta (PA :: Gamma))
                  (ty_dsubst zeta (ty_ren S (singleton A a1)))).
  { intros zeta; pose proof (csem_ty_subst_dc _ _ _ _ _ _ (csem_subst_dc_wk _ _ _ csem_PA)
      (fun zeta => proj1 (ckp_csv _ _ _ _ KC zeta)) zeta) as E.
    rewrite ty_subst_var_ren in E; exact E. }
  pose proof (ckp_wk_up _ _ _ _ _ _ csem_PA HB' KC) as KC'; rewrite ty_ren_singleton in KC'.
  pose proof (wf_ty_ren _ _ _ _ _ Ro wf_ctx_PA HS) as HS0.
  pose proof (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ _ Ro) (C_cons _ _ _ wf_ctx_PA HS0) WC) as WC'.
  pose proof HS0 as HS'; rewrite ty_ren_singleton in HS', WC'.
  pose proof (gsem_ty_up_wk1 _ _ _ PA _ HS WC IC) as IC'; rewrite ty_ren_singleton in IC'.
  pose proof (ggsem_tm_of _ _ _ a k0 _ _ (gsem_tm_wk _ _ PA _ _ Tc Ic)) as Ib.
  pose proof (cgv_wk _ _ _ a k0 _ _ _ csem_PA Hc) as Vb.
  rewrite ty_ren_subst1 in Ib, Vb; cbn [tm_ren] in Ib, Vb; rewrite tm_ren_trefl in Ib, Vb.
  unfold idJ_under.
  exact (ggsem_idJ_pair _ _ _ _ _ _ _ _ _ _ _ _ ggsdata_wk HU (ckp_l _ _ _ _ (ckp_wk _ _ _ _ _ csem_PA KA))
    (csem_wk_dc _ _ _ _ _ _ csem_PA H1) HS' KC' WC' IC' Ib Vb).
Qed.

End IdJUnder.
