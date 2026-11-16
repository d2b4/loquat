(** [GluingComIdEq.v]'s equation of a composition at an identity type in
    C5 ([com_id_pair]) from facts at the unifiers of clauses, as the
    gluing gives them, for part (n5d5c6c2) of C5's Norm
    (docs/plans/c5-norm.md): the tube a pair, its path typed and constant
    under the pair's cofibration at each consistent clause's unifier,
    lifted under the clause ([lift_eq], [lift_ty], [lift_const]); the
    paths of two clauses equal, and their cofibrations interprovable, at
    the unifier of the two clauses joined, hence under the two clauses
    ([tm_eq_overlap] by NfOfClauses.v's [tm_eq_clauses], and
    [entails_overlap] by the soundness and completeness of entailment for
    the cube model and [face_mgu_factor]). Then [com_id_pair_clauses].

    Source: Written here, following C5's NfOfClauses.v ([tm_eq_clauses],
    equality under a cofibration from equality at the unifier of each
    clause) and GluingComIdEq.v. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Import Clauses.
From Loquat.CartesianTarget Require Import CtxConv NfOfClauses GluingClauseSys GluingIdJoin GluingComIdEq Presupposition.
Import ListNotations.

(** * Lifting from a clause's unifier *)

Lemma conj_app C C' psi : entails psi (conj C) -> entails psi (conj C') -> entails psi (conj (C ++ C')).
Proof.
  revert psi; induction C as [| e C IH]; intros psi H H'; cbn [List.app conj] in *; [exact H' |].
  exact (E_and_intro _ _ _ (entails_and_l _ _ _ H) (IH _ (entails_and_r _ _ _ H) H')).
Qed.

Lemma clause_unifier_cons C x phi : clause_ok C = true -> entails_unifier (x :: conj C :: phi) (face_mgu C).
Proof. intros Hok k; exact (entails_le _ _ _ (clause_unifier C phi Hok k) (cof_le_tl _ _)). Qed.

Section Lift.
Variables (C : list Normal.eqn) (phi : list cof) (Gamma : list ty).
Hypotheses (Hok : clause_ok C = true) (HG : wf_ctx (conj C :: phi) Gamma).
Local Notation th := (face_mgu C).

Lemma lift_ty v X : wf_ty (conj C :: phi) Gamma X -> has_ty [] (dctx th Gamma) v (ty_dsubst th X) ->
  has_ty (conj C :: phi) Gamma v X.
Proof.
  intros HX H; pose proof (clause_unifier C phi Hok) as Hun.
  exact (T_conv _ _ _ _ _ (has_ty_unifier _ _ _ _ _ Hun HG H) (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HX Hun))).
Qed.

Lemma lift_eq u v X : has_ty (conj C :: phi) Gamma u X ->
  tm_eq [] (dctx th Gamma) (tm_dsubst th u) v (ty_dsubst th X) -> tm_eq (conj C :: phi) Gamma u v X.
Proof.
  intros Hu H; pose proof (clause_unifier C phi Hok) as Hun.
  pose proof (tm_eq_unifier_le _ [] _ _ _ _ _ Hun HG (fun _ (H : In _ []) => match H with end) H) as E.
  refine (E_trans _ _ _ _ _ _ (tm_eq_dsubst_conv _ _ _ _ _ Hu Hun) (E_conv _ _ _ _ _ _ E _)).
  exact (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ (has_ty_wf_ty _ _ _ _ Hu) Hun)).
Qed.

Lemma lift_eq_hyp x v w X : wf_ty (conj C :: phi) Gamma X ->
  tm_eq [x] (dctx th Gamma) v w (ty_dsubst th X) -> tm_eq (x :: conj C :: phi) Gamma v w X.
Proof.
  intros HX H; pose proof (clause_unifier_cons C x phi Hok) as Hun.
  assert (HX' : wf_ty (x :: conj C :: phi) Gamma X) by now apply wf_ty_cof_cons.
  pose proof (tm_eq_unifier_le _ [x] _ _ _ _ _ Hun (wf_ty_wf_ctx _ _ _ HX') (cof_le_head _ _) H) as E.
  exact (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HX' Hun))).
Qed.
End Lift.

(** * Overlaps *)

(** Cofibrations whose instances at the unifier of two clauses joined
    entail each other entail each other under the two clauses. *)
Lemma entails_overlap C C' x y psi : clause_ok C = true -> clause_ok C' = true ->
  (clause_ok (C ++ C') = true -> entails [csubst (face_mgu (C ++ C')) x] (csubst (face_mgu (C ++ C')) y)) ->
  entails (x :: conj C' :: conj C :: psi) y.
Proof.
  intros Hok Hok' H; apply entails_complete; intros sigma Hs.
  assert (Hj : Semantics.sat sigma (conj (C ++ C'))).
  { apply (Semantics.entails_sound (x :: conj C' :: conj C :: psi) (conj (C ++ C'))); [| exact Hs].
    apply conj_app; apply E_hyp; cbn; tauto. }
  destruct (clause_ok (C ++ C')) eqn:Hj'.
  - pose proof (proj1 (sat_conj_iff _ _) Hj) as Hc.
    assert (F : forall z, Semantics.sat sigma (csubst (face_mgu (C ++ C')) z) <-> Semantics.sat sigma z).
    { intros z; rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros n.
      exact (face_mgu_factor _ _ (dvar n) Hj' Hc). }
    apply F; apply (Semantics.entails_sound _ _ (H eq_refl)); intros z [<- | []]; apply F, Hs; now left.
  - exfalso; pose proof (Semantics.entails_sound _ _ (clause_not_ok _ Hj') sigma) as F; cbn in F.
    discriminate (F ltac:(intros z [<- | []]; exact Hj)).
Qed.

(** Terms equal at the unifier of two clauses joined are equal under the two clauses. *)
Lemma tm_eq_overlap C C' psi Gamma u v X : has_ty (conj C' :: conj C :: psi) Gamma u X ->
  has_ty (conj C' :: conj C :: psi) Gamma v X ->
  (clause_ok (C ++ C') = true -> tm_eq [] (dctx (face_mgu (C ++ C')) Gamma)
     (tm_dsubst (face_mgu (C ++ C')) u) (tm_dsubst (face_mgu (C ++ C')) v) (ty_dsubst (face_mgu (C ++ C')) X)) ->
  tm_eq (conj C' :: conj C :: psi) Gamma u v X.
Proof.
  intros Hu Hv H; apply (tm_eq_clauses [C ++ C']); [| | exact Hu | exact Hv].
  - intros D [<- | []] Hok; exact (H Hok).
  - cbn [dnf]; apply E_or_l, conj_app; apply E_hyp; cbn; tauto.
Qed.

(** A path equal, at a clause's unifier, to the instance of a constant
    path, is equal to the constant path under the clause. *)
Lemma lift_const C phi Gamma A a0 a1 x p : clause_ok C = true -> wf_ty (conj C :: phi) Gamma (TId A a0 a1) ->
  tm_eq [x] (dctx (face_mgu C) Gamma) p (tm_dsubst (face_mgu C) (plam (tm_dshift a0)))
    (ty_dsubst (face_mgu C) (TPath (ty_dshift A) a0 a1)) ->
  tm_eq (x :: conj C :: phi) Gamma p (plam (tm_dshift a0)) (TPath (ty_dshift A) a0 a1).
Proof.
  intros Hok HI H.
  set (psi := x :: conj C :: phi).
  assert (HIp : wf_ty psi Gamma (TId A a0 a1)) by now apply wf_ty_cof_cons.
  destruct (wf_id_inv _ _ _ _ _ HIp) as (HA & H0 & H1).
  pose proof (wf_id_path _ _ _ _ _ HIp psi (cof_le_incl _ _ (incl_refl _))) as HP.
  pose proof (lift_eq_hyp C phi Gamma Hok x _ _ _ (wf_id_path _ _ _ _ _ HI _ (cof_le_incl _ _ (incl_refl _))) H) as E.
  fold psi in E.
  pose proof (clause_unifier_cons C x phi Hok) as Hun; fold psi in Hun.
  pose proof (tm_eq_dsubst_conv _ _ _ _ _ H0 Hun) as Ea.
  pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ E)) as Hr.
  rewrite NbeSemIdJRead.tm_dsubst_plam_const in Hr.
  pose proof (E_papp1 _ _ _ _ _ _ Hr) as E1.
  pose proof (E_path_beta _ _ _ _ _ _ d1 Hr (has_ty_dshift _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ Ea)))) as E2.
  rewrite ty_dsubst1_shift in E1, E2; rewrite tm_dsubst1_shift in E2.
  pose proof (E_trans _ _ _ _ _ _ Ea (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E2) E1)) as Eends.
  pose proof (const_path_typed _ _ _ _ _ HIp psi (cof_le_incl _ _ (incl_refl _)) Eends) as HR.
  exact (E_trans _ _ _ _ _ _ E (E_sym _ _ _ _ _ (tm_eq_dsubst_conv _ _ _ _ _ HR Hun))).
Qed.

(** * The composition *)

Section Com.
Variables (Delta : list ty) (A : ty) (a0 a1 : tm) (r r' : dim) (a : cof) (t b : tm)
  (c : list Normal.eqn -> cof) (p : list Normal.eqn -> tm) (Cs : list (list Normal.eqn)) (cb : cof) (b0 : tm).
Local Notation P := (TPath (ty_dshift A) a0 a1).
Local Notation I := (TId A a0 a1).
Local Notation W th := (dctx th (dshift_ctx Delta)).
Hypotheses (HK : kan_ok [] Delta I r r' a t b) (Hent : entails [cshift a] (dnf Cs)).
Hypothesis Hcl : forall C, In C Cs -> clause_ok C = true ->
  has_ty [] (W (face_mgu C)) (p C) (ty_dsubst (face_mgu C) P) /\
  tm_eq [] (W (face_mgu C)) (tm_dsubst (face_mgu C) t) (idpair (c C) (p C)) (ty_dsubst (face_mgu C) I) /\
  tm_eq [c C] (W (face_mgu C)) (p C) (tm_dsubst (face_mgu C) (plam (tm_dshift a0))) (ty_dsubst (face_mgu C) P).
Hypothesis Hov : forall C C', In C Cs -> In C' Cs -> clause_ok C = true -> clause_ok C' = true ->
  clause_ok (C ++ C') = true ->
  tm_eq [] (W (face_mgu (C ++ C'))) (tm_dsubst (face_mgu (C ++ C')) (p C)) (tm_dsubst (face_mgu (C ++ C')) (p C'))
    (ty_dsubst (face_mgu (C ++ C')) P) /\
  entails [csubst (face_mgu (C ++ C')) (c C)] (csubst (face_mgu (C ++ C')) (c C')).
Hypothesis Htb : forall C, In C Cs -> clause_ok C = true ->
  tm_eq (csubst1 r (conj C) :: [a]) Delta (tm_dsubst1 r (p C)) b0 (ty_dsubst1 r P).
Hypotheses (Hb0 : has_ty [] Delta b0 (ty_dsubst1 r P))
  (Eb0 : tm_eq [cb] Delta b0 (tm_dsubst1 r (plam (tm_dshift a0))) (ty_dsubst1 r P))
  (Eb : tm_eq [] Delta b (idpair cb b0) (ty_dsubst1 r I)).

Let HW : wf_ty [] (dshift_ctx Delta) I := proj1 HK.
Let Htt : has_ty [cshift a] (dshift_ctx Delta) t I := proj1 (proj2 HK).

Let HWc C : wf_ty (conj C :: [cshift a]) (dshift_ctx Delta) I.
Proof. exact (proj1 (proj2 judg_cof_le) _ _ _ HW _ (fun _ (H : In _ []) => match H with end)). Qed.

Lemma cl_path C : In C Cs -> clause_ok C = true -> has_ty [conj C; cshift a] (dshift_ctx Delta) (p C) P.
Proof.
  intros HC Hok; apply (lift_ty C _ _ Hok (wf_ty_wf_ctx _ _ _ (HWc C))).
  - exact (wf_id_path _ _ _ _ _ (HWc C) _ (cof_le_incl _ _ (incl_refl _))).
  - exact (proj1 (Hcl C HC Hok)).
Qed.

Lemma cl_hyp C : In C Cs -> clause_ok C = true ->
  tm_eq [conj C; cshift a] (dshift_ctx Delta) t (idpair (c C) (p C)) I /\
  has_ty [conj C; cshift a] (dshift_ctx Delta) (p C) P /\
  tm_eq [c C; conj C; cshift a] (dshift_ctx Delta) (p C) (plam (tm_dshift a0)) P.
Proof.
  intros HC Hok; destruct (Hcl C HC Hok) as (_ & E1 & E2).
  split; [| split; [exact (cl_path C HC Hok) |]].
  - exact (lift_eq C _ _ Hok (wf_ty_wf_ctx _ _ _ (HWc C)) _ _ _ (has_ty_cof_weaken _ _ _ _ _ Htt) E1).
  - exact (lift_const C _ _ _ _ _ _ _ Hok (HWc C) E2).
Qed.

Lemma cl_ov C C' : In C Cs -> In C' Cs -> clause_ok C = true -> clause_ok C' = true ->
  tm_eq [conj C'; conj C; cshift a] (dshift_ctx Delta) (p C) (p C') P /\
  entails [c C; conj C'; conj C; cshift a] (c C').
Proof.
  intros HC HC' Hok Hok'; split.
  - apply tm_eq_overlap; [| | intros Hj; exact (proj1 (Hov C C' HC HC' Hok Hok' Hj))].
    + refine (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ (cl_path C HC Hok) _ _).
      apply cof_le_incl; intros x Hx; cbn in *; tauto.
    + refine (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ (cl_path C' HC' Hok') _ _).
      apply cof_le_incl; intros x Hx; cbn in *; tauto.
  - exact (entails_overlap C C' _ _ _ Hok Hok' (fun Hj => proj2 (Hov C C' HC HC' Hok Hok' Hj))).
Qed.

(** [GluingComIdEq.v]'s [com_id_pair] from the facts at each clause's
    unifier and at the unifier of two clauses joined. *)
Theorem com_id_pair_clauses : kan_ok [] Delta P r r' a (tsys p Cs) b0 /\
  tm_eq [] Delta (com I r r' a t b) (com_id A a0 a1 r r' a (tcof c Cs) (tsys p Cs) cb b0) (ty_dsubst1 r' I) /\
  tm_eq [cor (cand a (csubst1 r' (tcof c Cs))) (cand (ceq r r') cb)] Delta
    (com P r r' a (tsys p Cs) b0) (tm_dsubst1 r' (plam (tm_dshift a0))) (ty_dsubst1 r' P).
Proof. exact (com_id_pair Delta A a0 a1 r r' a t b c p Cs cb b0 HK Hent cl_hyp cl_ov Htb Hb0 Eb0 Eb). Qed.
End Com.
