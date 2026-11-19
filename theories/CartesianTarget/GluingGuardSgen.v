(** [sgen_line] in the guarded gluing judgments of C5 (GluingGuard.v):
    from the data of a pair (GluingGuardSdata.v's [ggsdata]), the tube
    of the paper's [scontr] by the guarded split rule
    ([ggsem_sgen_tube_at]), its instances typed by ScontrLine.v, and
    [sgen_line] by the guarded composition rule ([ggsem_sgen_line]), its
    tube and base judged at every substitution of dimensions. Part
    (n5d5e4c3g2) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemGuardSgen.v, restated
    over guarded glued substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingGuardSplit GluingGuardComLine NbeSemGuardSgen ScontrLine
  GluingWeaken.
From Loquat.CartesianTarget Require Export GluingGuardSdata.
Import ListNotations.

Section Tube.

Variables (phi : list cof) (Gamma : list ty) (P : ty) (c : cof) (k : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : ggsdata phi Gamma P c k A a0 a1 a p.

Local Notation inner_at x y := (tsplit (ceq x d1) (papp p y) a (papp p d1)).
Local Notation tube_at x y :=
  (tsplit (ceq x d0) (papp p d1) (cor (ceq x d1) a) (tsplit (ceq x d1) (papp p y) a (papp p d1))).

(** * The tube at a dimension *)

Lemma ggsem_sgen_inner_at psi x y : cof_le psi phi -> entails psi (cor (ceq x d1) a) ->
  ggsem_tm psi Gamma P c k (inner_at x y) A.
Proof.
  intros Hi He; pose proof D as ((WA & _) & (IA & _) & Dc & _).
  pose proof (wf_ty_wf_ctx _ _ _ WA) as HG.
  apply ggsem_T_split; [exact He | exact (cgsem_ty_le _ _ _ _ _ _ _ _ Hi (cgsdata_ty _ _ _ _ _ _ _ _ _ _ Dc)) | | | | | | |].
  - exact (cgsem_tm_le _ _ _ _ _ _ _ _ _ (cgsem_le_cons _ _ _ Hi) (cgsdata_papp _ _ _ _ _ _ _ _ _ _ Dc y)).
  - exact (cgsem_tm_le _ _ _ _ _ _ _ _ _ (cgsem_le_cons _ _ _ Hi) (cgsdata_papp _ _ _ _ _ _ _ _ _ _ Dc d1)).
  - refine (cgsem_tm_le _ _ _ _ _ _ _ _ _ _ (cgsdata_const2 _ _ _ _ _ _ _ _ _ _ Dc y d1)).
    apply cof_le_cons, cgsem_le_cons, Hi.
  - intros Delta tau rho delta Hg; pose proof Hg as ((Hs & _) & _).
    pose proof (ggsdata_inst _ _ _ _ _ _ _ _ _ _ D _ _ _ _ (ggenv_le _ _ _ _ _ _ _ _ _ _ Hi HG Hg)) as Ds.
    apply Typing.E_refl.
    exact (sgen_inner_at_typed _ _ _ _ _ _ _ _ (dsubst delta y) Ds (sat_entails_nil _ _ (csat_entails _ _ _ Hs He))).
  - exact (ggsem_ty_le _ _ _ _ _ _ _ Hi HG (ggsem_ty_of _ _ _ _ _ _ IA)).
  - exact (ggsem_tm_le _ _ _ _ _ _ _ _ (cgsem_le_cons _ _ _ Hi) HG (ggsdata_papp _ _ _ _ _ _ _ _ _ _ D y)).
  - exact (ggsem_tm_le _ _ _ _ _ _ _ _ (cgsem_le_cons _ _ _ Hi) HG (ggsdata_papp _ _ _ _ _ _ _ _ _ _ D d1)).
Qed.

Lemma ggsem_sgen_tube_at psi x y : cof_le psi phi -> entails psi (cor (ceq x d0) (cor (ceq x d1) a)) ->
  ggsem_tm psi Gamma P c k (tube_at x y) A.
Proof.
  intros Hi He; pose proof D as ((WA & _) & (IA & _) & Dc & _).
  pose proof (wf_ty_wf_ctx _ _ _ WA) as HG.
  set (b := cor (ceq x d1) a).
  assert (Hb : entails (b :: ceq x d0 :: psi) b) by (apply E_hyp; now left).
  assert (Li : cof_le (b :: ceq x d0 :: psi) phi) by (apply cgsem_le_cons, cgsem_le_cons, Hi).
  apply ggsem_T_split; [exact He | exact (cgsem_ty_le _ _ _ _ _ _ _ _ Hi (cgsdata_ty _ _ _ _ _ _ _ _ _ _ Dc)) | | | | | | |].
  - exact (cgsem_sgen_papp_le _ _ _ _ _ _ _ _ _ _ Dc _ d1 (cgsem_le_cons _ _ _ Hi)).
  - exact (cgsem_sgen_inner_at _ _ _ _ _ _ _ _ _ _ Dc _ x y (cgsem_le_cons _ _ _ Hi) (E_hyp _ _ (in_eq _ _))).
  - pose proof (cgsem_sgen_inner_at _ _ _ _ _ _ _ _ _ _ Dc _ x y Li Hb) as HI.
    apply cgsem_tm_sym, (cgsem_split_to _ _ _ _ _ _ _ _ _ _ _ HI Hb).
    + apply cgsem_tm_absurd;
        [exact (proj1 (proj1 (cgsem_sgen_papp_le _ _ _ _ _ _ _ _ _ _ Dc _ d1 (cgsem_le_cons _ _ _ Li)))) |].
      apply (entails_bot01 _ x); apply E_hyp; [right; right; now left | now left].
    + exact (cgsem_sgen_papp_le _ _ _ _ _ _ _ _ _ _ Dc _ d1 (cgsem_le_cons _ _ _ Li)).
  - intros Delta tau rho delta Hg; pose proof Hg as ((Hs & _) & _).
    pose proof (ggsdata_inst _ _ _ _ _ _ _ _ _ _ D _ _ _ _ (ggenv_le _ _ _ _ _ _ _ _ _ _ Hi HG Hg)) as Ds.
    apply Typing.E_refl.
    exact (sgen_tube_at_typed _ _ _ _ _ _ _ _ (dsubst delta y) Ds (sat_entails_nil _ _ (csat_entails _ _ _ Hs He))).
  - exact (ggsem_ty_le _ _ _ _ _ _ _ Hi HG (ggsem_ty_of _ _ _ _ _ _ IA)).
  - exact (ggsem_tm_le _ _ _ _ _ _ _ _ (cgsem_le_cons _ _ _ Hi) HG (ggsdata_papp _ _ _ _ _ _ _ _ _ _ D d1)).
  - exact (ggsem_sgen_inner_at _ x y (cgsem_le_cons _ _ _ Hi) (E_hyp _ _ (in_eq _ _))).
Qed.

End Tube.

Lemma tm_subst_sgen_line tau A x y a p :
  tm_subst tau (sgen_line A x y a p) = sgen_line (ty_subst tau A) x y a (tm_subst tau p).
Proof.
  unfold sgen_line, sgen_tube, sgen_inner; cbn [tm_subst].
  rewrite !ty_subst_dshift, !tm_subst_dshift; cbn [tm_subst]; now rewrite ?tm_subst_dshift.
Qed.

(** * The line *)

Section Line.

Variables (phi : list cof) (Gamma : list ty) (P : ty) (c : cof) (k : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : ggsdata phi Gamma P c k A a0 a1 a p.
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckv phi (P :: Gamma) A A.

Local Notation tube_shift x :=
  (cshift (cor (ceq x d0) (cor (ceq x d1) a)) :: cshift_ctx phi).

Lemma ggsem_sgen_tube x :
  ggsem_tm (tube_shift x) (dshift_ctx Gamma) (ty_dshift P) (cshift c) (tm_dshift k) (sgen_tube x a p) (ty_dshift A).
Proof.
  exact (ggsem_sgen_tube_at _ _ _ _ _ _ _ _ _ _ (ggsdata_shift _ _ _ _ _ _ _ _ _ _ D) _ (dshift_dim x) (dvar 0)
    (cof_le_tl _ _) (E_hyp _ _ (in_eq _ _))).
Qed.

Lemma cgv_sgen_tube x :
  cgv_eq (tube_shift x) (dshift_ctx Gamma) (ty_dshift P) (cshift c) (tm_dshift k) (sgen_tube x a p) (sgen_tube x a p)
    (ty_dshift A).
Proof.
  pose proof D as (_ & _ & Dc & _); intros zeta.
  exact (cgsem_sgen_tube_at _ _ _ _ _ _ _ _ _ _ (cgsdata_dsubst zeta _ _ _ _ _ _ _ _ _ _ (cgsdata_shift _ _ _ _ _ _ _ _ _ _ Dc))
    _ (dsubst zeta (dshift_dim x)) (zeta 0) (cof_le_tl _ _) (E_hyp _ _ (in_eq _ _))).
Qed.

Lemma cgv_sgen_base : cgv_eq phi Gamma P c k (papp p d1) (papp p d1) (ty_dsubst1 d1 (ty_dshift A)).
Proof.
  pose proof D as (_ & _ & Dc & _); intros zeta; rewrite ty_dsubst1_shift.
  exact (cgsdata_papp _ _ _ _ _ _ _ _ _ _ (cgsdata_dsubst zeta _ _ _ _ _ _ _ _ _ _ Dc) d1).
Qed.

Theorem ggsem_sgen_line_at x y :
  ggsem_tm phi Gamma P c k (sgen_line A x y a p) (ty_dsubst1 y (ty_dshift A)).
Proof.
  pose proof D as ((WA & _) & (IA & _) & Dc & _).
  pose proof (ckv_dshift _ _ _ _ K) as Ks.
  destruct (csv_id _ _ _ _ (ckv_csv _ _ _ _ Ks)) as (_ & l & HAl).
  apply (ggsem_com_line l).
  - intros Delta tau rho delta Hg; pose proof (ggsdata_inst _ _ _ _ _ _ _ _ _ _ D _ _ _ _ Hg) as Ds.
    apply Typing.E_refl; rewrite ty_dsubst1_shift.
    pose proof (sgen_line_typed _ _ _ _ _ _ _ (dsubst delta x) (dsubst delta y) Ds) as H.
    rewrite <- tm_subst_sgen_line, <- tm_dsubst_sgen_line in H; exact H.
  - exact (ggsem_ty_of _ _ _ _ _ _ (gsem_ty_dshift _ _ _ WA IA)).
  - exact (cgline_lvl_of _ _ _ _ _ _ _ _ HAl).
  - exact (cgkan_line_of _ _ _ _ _ _ _ _ (ckan_line_dvar _ _ _ _ _ (fun zeta => ckanv_ckv _ _ _ _ HU Ks zeta l))).
  - intros zeta; exact (proj1 (cgv_dsubst dshift _ _ _ _ _ _ _ _ (proj1 Dc) zeta)).
  - exact (ggsem_sgen_tube x).
  - exact (cgv_sgen_tube x).
  - rewrite ty_dsubst1_shift; exact (ggsdata_papp _ _ _ _ _ _ _ _ _ _ D d1).
  - exact cgv_sgen_base.
  - exact (cgsem_sgen_tube1_at _ _ _ _ _ _ _ _ _ _ Dc x).
Qed.

Corollary ggsem_sgen_line x y : ggsem_tm phi Gamma P c k (sgen_line A x y a p) A.
Proof. pose proof (ggsem_sgen_line_at x y) as H; now rewrite ty_dsubst1_shift in H. Qed.

End Line.
