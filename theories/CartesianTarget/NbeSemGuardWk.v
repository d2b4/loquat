(** Judgments of C5's completeness model at [Γ] weakened under a guarded
    head [P] (NbeSemGuard.v): a judgment at every substitution of
    dimensions weakens to a guarded one at [P :: Γ] ([cgv_wk]), the
    head is typed at [P] ([cgv_var0]) and equal to the guard's term
    where its cofibration holds ([cgv_head]); so a pair's data at [Γ]
    weakens to [cgsdata] with the head as the pair's path
    ([cgsdata_wk]), no term at [Γ] being the path, and [idJ_pair] under
    the pair's path, what [vidJ] evaluates at a pair (NbeIdJPair.v's
    [idJ_under]), is congruent in the guarded judgments between two
    pairs' cofibrations equal under [phi], its types and motives
    related by NbeKanPair.v's [ckp] ([cgsem_idJ_under_cong]), as
    at two scrutinees that read pairs only in their values, and typed
    ([cgsem_idJ_under]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemGuardDc.v ([ckp_wk]),
    whose weakening of Kan validity these extend to judgments.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import TypingLaws NbeValidSubst NbeIdJPair
  NbeKanUCong NbeSemPath NbeKanPair.
From Loquat.CartesianTarget Require Export NbeSemGuardIdJ.

(** * Weakening under the head *)

Lemma csem_wk_dc phi Gamma P t u A :
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P)) ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t) (tm_dsubst zeta u)
     (ty_dsubst zeta A)) ->
  forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta (P :: Gamma)) (tm_dsubst zeta (tm_ren S t))
    (tm_dsubst zeta (tm_ren S u)) (ty_dsubst zeta (ty_ren S A)).
Proof.
  intros HP H zeta.
  pose proof (csem_tm_subst_dc _ _ _ _ _ _ _ (csem_subst_dc_wk _ _ _ HP) H zeta) as E.
  rewrite !NbeSemEquiv.tm_subst_var_ren, ty_subst_var_ren in E; exact E.
Qed.

Lemma cgv_wk phi Gamma PT cg kg t u A :
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta PT)) ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t) (tm_dsubst zeta u)
     (ty_dsubst zeta A)) ->
  cgv_eq phi Gamma PT cg kg (tm_ren S t) (tm_ren S u) (ty_ren S A).
Proof. intros HP H zeta; apply cgsem_tm_of; exact (csem_wk_dc _ _ _ _ _ _ HP H zeta). Qed.

(** * The head *)

Lemma cgv_var0 phi Gamma P cg kg :
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P)) ->
  cgv_eq phi Gamma P cg kg (var 0) (var 0) (ty_ren S P).
Proof.
  intros HP zeta; apply cgsem_tm_of; cbn [tm_dsubst]; rewrite ty_dsubst_ren.
  apply csem_var; [exact (csem_ctx_cons _ _ _ (proj1 (HP zeta)) (HP zeta)) | apply in_here].
Qed.

(** Where the guard's cofibration holds, the head is its term. *)
Lemma cgv_head phi Gamma P a k :
  (forall zeta, csem_wf_ty (map (csubst zeta) (a :: phi)) (dctx zeta Gamma) (ty_dsubst zeta P)) ->
  cgv_eq (a :: phi) Gamma P a k (var 0) (tm_ren S k) (ty_ren S P).
Proof.
  intros HP zeta; cbn [tm_dsubst]; rewrite ty_dsubst_ren, tm_dsubst_ren.
  exact (cgsem_head _ _ _ _ _ (csem_ctx_cons _ _ _ (proj1 (HP zeta)) (HP zeta)) (HP zeta)).
Qed.

(** * A pair's data under its path *)

(** The data of a pair [(a0, (α, p))] at [Γ], weakened under the
    pair's path's type guarded by [α] at the constant path, with the
    head as the path: no term at [Γ] is the path. *)
Lemma cgsdata_wk phi Gamma A a0 a1 a :
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0) (ty_dsubst zeta A)) ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A)) ->
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma)
     (ty_dsubst zeta (TPath (ty_dshift A) a0 a1))) ->
  cgsdata phi Gamma (TPath (ty_dshift A) a0 a1) a (plam (tm_dshift a0))
    (ty_ren S A) (tm_ren S a0) (tm_ren S a1) a (var 0).
Proof.
  intros H0 H1 HP.
  assert (E : ty_ren S (TPath (ty_dshift A) a0 a1) = TPath (ty_dshift (ty_ren S A)) (tm_ren S a0) (tm_ren S a1))
    by (cbn [ty_ren]; unfold ty_dshift; rewrite ty_dsubst_ren; reflexivity).
  split; [exact (cgv_wk _ _ _ _ _ _ _ _ HP H0) |]; split; [exact (cgv_wk _ _ _ _ _ _ _ _ HP H1) |].
  rewrite <- E; split; [exact (cgv_var0 _ _ _ _ _ HP) |].
  replace (plam (tm_dshift (tm_ren S a0))) with (tm_ren S (plam (tm_dshift a0)))
    by (cbn [tm_ren]; unfold tm_dshift; rewrite tm_dsubst_ren; reflexivity).
  apply cgv_head; intros zeta; exact (csem_ty_le _ _ _ _ _ (cof_le_tl _ _) (HP zeta)).
Qed.

(** The path types of two types related by [ckp], between the same
    ends. *)
Lemma csv_path_ckp phi Gamma A A' a0 a1 : ckp phi Gamma A A' ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0) (ty_dsubst zeta A)) ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A)) ->
  forall zeta, csem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma)
    (ty_dsubst zeta (TPath (ty_dshift A) a0 a1)) (ty_dsubst zeta (TPath (ty_dshift A') a0 a1)).
Proof.
  intros K H0 H1 zeta.
  pose proof (ckp_csv _ _ _ _ (ckp_dshift _ _ _ _ (ckp_dsubst zeta _ _ _ _ K)) dvar) as HA.
  rewrite (map_ext _ (fun z => z) csubst_id), map_id, (map_ext _ (fun z => z) ty_dsubst_id), map_id,
    !ty_dsubst_id in HA.
  cbn [ty_dsubst]; rewrite !ty_dsubst_up_shift.
  apply csem_ty_path; [exact HA | |]; rewrite ty_dsubst1_shift; [exact (H0 zeta) | exact (H1 zeta)].
Qed.

(** * [idJ_pair] under the pair's path *)

(** [idJ_pair] under the pair's path, congruent between two pairs'
    cofibrations equal under [phi], guarded by the left one. *)
Theorem cgsem_idJ_under_cong phi Gamma A A' a0 a1 a a' C C' c c' :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckp phi Gamma A A' ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0) (ty_dsubst zeta A)) ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A)) ->
  cof_eq phi a a' ->
  ckp phi (singleton A a1 :: Gamma) C C' ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta c) (tm_dsubst zeta c')
     (ty_dsubst zeta (ty_subst1 (pair a1 (trefl a1)) C))) ->
  cgsem_tm_eq phi Gamma (TPath (ty_dshift A) a0 a1) a (plam (tm_dshift a0))
    (idJ_under A C c a) (idJ_under A' C' c' a')
    (ty_subst1 (pair (tm_ren S a0) (idpair a (var 0))) (ty_ren (up_ren S) C)).
Proof.
  intros HU KA H0 H1 Ea KC Hc.
  pose proof (csv_path_ckp _ _ _ _ _ _ KA H0 H1) as HPP.
  assert (HP : forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma)
                 (ty_dsubst zeta (TPath (ty_dshift A) a0 a1))) by (intros zeta; exact (csem_ty_wf_l _ _ _ _ (HPP zeta))).
  assert (HB : forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta (singleton A a1)))
    by (intros zeta; exact (proj1 (ckp_csv _ _ _ _ KC zeta))).
  assert (HB' : forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta (TPath (ty_dshift A) a0 a1 :: Gamma))
                  (ty_dsubst zeta (ty_ren S (singleton A a1)))).
  { intros zeta; pose proof (csem_ty_subst_dc _ _ _ _ _ _ (csem_subst_dc_wk _ _ _ HP) HB zeta) as E.
    rewrite ty_subst_var_ren in E; exact E. }
  pose proof (ckp_wk_up _ _ _ _ _ _ HP HB' KC) as KC'; rewrite ty_ren_singleton in KC'.
  pose proof (cgv_wk _ _ _ a (plam (tm_dshift a0)) _ _ _ HP Hc) as Hc'.
  rewrite ty_ren_subst1 in Hc'; cbn [tm_ren] in Hc'; rewrite tm_ren_trefl in Hc'.
  (* The path types at [A] and [A'], weakened, convert guarded terms. *)
  assert (HPw : forall zeta, csem_ty_eq (map (csubst zeta) phi) (dctx zeta (TPath (ty_dshift A) a0 a1 :: Gamma))
     (ty_dsubst zeta (ty_ren S (TPath (ty_dshift A) a0 a1))) (ty_dsubst zeta (ty_ren S (TPath (ty_dshift A') a0 a1)))).
  { intros zeta; pose proof (csem_ty_subst_dc _ _ _ _ _ _ (csem_subst_dc_wk _ _ _ HP) HPP zeta) as E.
    rewrite !ty_subst_var_ren in E; exact E. }
  assert (Cv : forall psi t u, cof_le psi phi ->
    cgv_eq psi Gamma (TPath (ty_dshift A) a0 a1) a (plam (tm_dshift a0)) t u (ty_ren S (TPath (ty_dshift A) a0 a1)) ->
    cgv_eq psi Gamma (TPath (ty_dshift A) a0 a1) a (plam (tm_dshift a0)) t u (ty_ren S (TPath (ty_dshift A') a0 a1))).
  { intros psi t u Hi H zeta; apply (cgsem_tm_conv _ _ _ _ _ _ _ _ _ (H zeta)), cgsem_ty_of.
    exact (csem_ty_le _ _ _ _ _ (cof_le_csubst _ _ zeta Hi) (HPw zeta)). }
  assert (E' : forall B, ty_ren S (TPath (ty_dshift B) a0 a1) = TPath (ty_dshift (ty_ren S B)) (tm_ren S a0) (tm_ren S a1))
    by (intros B; cbn [ty_ren]; unfold ty_dshift; rewrite ty_dsubst_ren; reflexivity).
  (* The right pair's data, at [A'], its path the head, constant where [α'], so [α], holds. *)
  assert (D' : cgsdata phi Gamma (TPath (ty_dshift A) a0 a1) a (plam (tm_dshift a0))
                 (ty_ren S A') (tm_ren S a0) (tm_ren S a1) a' (var 0)).
  { pose proof (fun zeta => csem_tm_conv _ _ _ _ _ _ (H0 zeta) (ckp_csv _ _ _ _ KA zeta)) as H0'.
    pose proof (fun zeta => csem_tm_conv _ _ _ _ _ _ (H1 zeta) (ckp_csv _ _ _ _ KA zeta)) as H1'.
    split; [exact (cgv_wk _ _ _ _ _ _ _ _ HP H0') |]; split; [exact (cgv_wk _ _ _ _ _ _ _ _ HP H1') |].
    rewrite <- E'; split; [exact (Cv _ _ _ (fun _ H => E_hyp _ _ H) (cgv_var0 _ _ _ _ _ HP)) |].
    replace (plam (tm_dshift (tm_ren S a0))) with (tm_ren S (plam (tm_dshift a0)))
      by (cbn [tm_ren]; unfold tm_dshift; rewrite tm_dsubst_ren; reflexivity).
    apply (Cv _ _ _ (cof_le_tl _ _)), (cgv_le _ _ _ _ _ _ _ _ _ (cof_le_swap _ _ _ (proj2 Ea))), cgv_head.
    intros zeta; exact (csem_ty_le _ _ _ _ _ (cof_le_tl _ _) (HP zeta)). }
  refine (cgsem_idJ_pair_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HU (cgsdata_wk _ _ _ _ _ _ H0 H1 HP) D'
    _ (ckp_wk _ _ _ _ _ HP KA) (csem_wk_dc _ _ _ _ _ _ HP H1) KC' Hc').
  split; [exact Ea |]; rewrite <- E'; exact (cgv_var0 _ _ _ _ _ HP).
Qed.

Theorem cgsem_idJ_under phi Gamma A a0 a1 a C c :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv phi Gamma A A ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0) (ty_dsubst zeta A)) ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A)) ->
  ckv phi (singleton A a1 :: Gamma) C C ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta c)
     (ty_dsubst zeta (ty_subst1 (pair a1 (trefl a1)) C))) ->
  cgsem_tm_eq phi Gamma (TPath (ty_dshift A) a0 a1) a (plam (tm_dshift a0))
    (idJ_under A C c a) (idJ_under A C c a)
    (ty_subst1 (pair (tm_ren S a0) (idpair a (var 0))) (ty_ren (up_ren S) C)).
Proof.
  intros HU KA H0 H1 KC; exact (cgsem_idJ_under_cong _ _ _ _ _ _ _ _ _ _ _ _ HU (ckp_ckv _ _ _ _ HU KA) H0 H1
    (CartesianInterval_Conj.CofEquality.cof_eq_refl _ _) (ckp_ckv _ _ _ _ HU KC)).
Qed.
