(** The paper's singleton contractibility in the guarded judgments of
    C5's completeness model (NbeSemGuard.v): the pair of [sgen_line] at
    a dimension [r] and its path to [a1], in the singleton type, read as
    [(a1, refl)] where [r = 0] or the pair's cofibration holds and as
    [(a0, (α, p))] at [r = 1]; from them [scontr_path] typed and
    constant at [(a1, refl)] where the cofibration holds. A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's ScontrIdentity.v,
    ScontrTyping.v and TransportTyping.v's [scontr_path_at_cof],
    restated over guarded substitutions. Departure: the pair at [r] is
    typed directly, not as a substitution of dimensions of its typing at
    the dimension shift, which a judgment at one context does not give.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeKanLineAll NbeSemGuardId NbeSemGuardSigma ScontrTyping NbeKanValidDsubst.
From Loquat.CartesianTarget Require Export NbeSemGuardSgen.

(** * The path of the pair at [r] *)

Lemma tm_dsubst1_sgen_line_x y A r a p :
  tm_dsubst1 y (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p))
  = sgen_line A r y a p.
Proof.
  pose proof (ty_dsubst1_shift y A) as Ea; pose proof (tm_dsubst1_shift y p) as Ep;
    pose proof (csubst1_shift y a) as Ec.
  unfold ty_dsubst1 in Ea; unfold tm_dsubst1 in Ep |- *; unfold csubst1 in Ec.
  rewrite tm_dsubst_sgen_line, Ea, Ep, Ec; destruct r; reflexivity.
Qed.

Lemma tm_dshift_sgen_line A r y a p :
  tm_dshift (sgen_line A r y a p)
  = sgen_line (ty_dshift A) (dshift_dim r) (dshift_dim y) (cshift a) (tm_dshift p).
Proof. unfold tm_dshift; now rewrite tm_dsubst_sgen_line. Qed.

Section Or.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : cgsdata phi Gamma PT cg kg A a0 a1 a p.
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckv phi (PT :: Gamma) A A.

Local Notation J psi t u B := (cgsem_tm_eq psi Gamma PT cg kg t u B).

(** Where [x = 0] or [α] holds, [sgen_line] is the path's end. *)
Lemma cgsem_sgen_line_or x y : entails phi (cor (ceq x d0) a) ->
  J phi (sgen_line A x y a p) (papp p d1) A.
Proof.
  intros Hc; apply (cgsem_tm_or _ _ _ _ _ _ (ceq x d0) a _ _ Hc (cgsdata_ty _ _ _ _ _ _ _ _ _ _ D)).
  - assert (Hi : cof_le (ceq x d0 :: phi) phi) by apply cof_le_tl.
    exact (cgsem_sgen_line_x0 _ _ _ _ _ _ _ _ _ _ (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ Hi D) HU
      (ckv_le _ _ _ _ _ Hi K) x y (E_hyp _ _ (in_eq _ _))).
  - assert (Hi : cof_le (a :: phi) phi) by apply cof_le_tl.
    exact (cgsem_sgen_line_cof _ _ _ _ _ _ _ _ _ _ (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ Hi D) HU
      (ckv_le _ _ _ _ _ Hi K) x y (E_hyp _ _ (in_eq _ _))).
Qed.

End Or.

(** * The pair at [r] *)

Section Pair.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : cgsdata phi Gamma PT cg kg A a0 a1 a p.
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckv phi (PT :: Gamma) A A.

Local Notation J psi t u B := (cgsem_tm_eq psi Gamma PT cg kg t u B).
Local Notation J1 psi t u B :=
  (cgsem_tm_eq psi (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) t u B).
Local Notation line r := (sgen_line (ty_dshift A) (dshift_dim r) (dvar 0) (cshift a) (tm_dshift p)).

Lemma cgsem_sgen_plam r : J phi (plam (line r)) (plam (line r)) (TPath (ty_dshift A) (sgen_line A r d0 a p) a1).
Proof.
  pose proof (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D) as D1; pose proof (ckv_dshift _ _ _ _ K) as K1.
  apply cgsem_plam; [exact (cgsem_sgen_line _ _ _ _ _ _ _ _ _ _ D1 HU K1 (dshift_dim r) (dvar 0)) | |];
    rewrite tm_dsubst1_sgen_line_x, ty_dsubst1_shift.
  - exact (cgsem_sgen_line _ _ _ _ _ _ _ _ _ _ D HU K r d0).
  - exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_sgen_line_y1 _ _ _ _ _ _ _ _ _ _ D HU K r)
      (cgsdata_end1 _ _ _ _ _ _ _ _ _ _ D)).
Qed.

(** The path at [r] under [r = 0 ∨ α], read at the shifted context. *)
Lemma cgsem_sgen_line_or1 psi r y : cof_le psi (cshift_ctx phi) ->
  entails psi (cor (ceq (dshift_dim r) d0) (cshift a)) ->
  J1 psi (sgen_line (ty_dshift A) (dshift_dim r) y (cshift a) (tm_dshift p)) (papp (tm_dshift p) d1)
    (ty_dshift A).
Proof.
  intros Hi Hc.
  exact (cgsem_sgen_line_or _ _ _ _ _ _ _ _ _ _
    (cgsdata_le _ _ _ _ _ _ _ _ _ _ _ Hi (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D)) HU
    (ckv_le _ _ _ _ _ Hi (ckv_dshift _ _ _ _ K)) _ y Hc).
Qed.

(** Under [r = 0 ∨ α], the path at [r] is constant. *)
Lemma cgsem_sgen_plam_eq r :
  J (cor (ceq r d0) a :: phi) (plam (line r)) (plam (tm_dshift (sgen_line A r d0 a p)))
    (TPath (ty_dshift A) (sgen_line A r d0 a p) a1).
Proof.
  apply cgsem_plam_cong; [exact (cgsem_tm_le _ _ _ _ _ _ _ _ _ (cof_le_tl _ _) (cgsem_sgen_plam r)) |].
  rewrite tm_dshift_sgen_line.
  assert (Hi : cof_le (cshift_ctx (cor (ceq r d0) a :: phi)) (cshift_ctx phi)) by apply cof_le_tl.
  assert (Hc : entails (cshift_ctx (cor (ceq r d0) a :: phi)) (cor (ceq (dshift_dim r) d0) (cshift a)))
    by (apply E_hyp; now left).
  exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_sgen_line_or1 _ r (dvar 0) Hi Hc)
    (cgsem_tm_sym _ _ _ _ _ _ _ _ (cgsem_sgen_line_or1 _ r d0 Hi Hc))).
Qed.

Lemma cgsem_sgen_tid r : cgsem_ty_eq phi Gamma PT cg kg (TId A (sgen_line A r d0 a p) a1)
  (TId A (sgen_line A r d0 a p) a1).
Proof.
  exact (cgsem_ty_id _ _ _ _ _ _ _ _ _ _ _ (cgsdata_ty _ _ _ _ _ _ _ _ _ _ D)
    (cgsem_sgen_line _ _ _ _ _ _ _ _ _ _ D HU K r d0) (cgv_at _ _ _ _ _ _ _ _ (proj1 (proj2 D)))).
Qed.

Lemma cgsem_sgen_second r :
  J phi (idpair (cor (ceq r d0) a) (plam (line r))) (idpair (cor (ceq r d0) a) (plam (line r)))
    (TId A (sgen_line A r d0 a p) a1).
Proof.
  apply cgsem_idpair; [exact (cgsem_sgen_tid r) | split; apply E_hyp; now left
    | exact (cgsem_sgen_plam r) | exact (cgsem_sgen_plam_eq r)].
Qed.

Lemma cgsem_sgen_pair r : csem_has_ty phi (PT :: Gamma) a1 A ->
  J phi (pair (sgen_line A r d0 a p) (idpair (cor (ceq r d0) a) (plam (line r))))
    (pair (sgen_line A r d0 a p) (idpair (cor (ceq r d0) a) (plam (line r)))) (singleton A a1).
Proof.
  intros Ha1; apply cgsem_pair_singleton; [exact (ckv_eq _ _ _ _ K) | exact Ha1
    | exact (cgsem_sgen_line _ _ _ _ _ _ _ _ _ _ D HU K r d0) | exact (cgsem_sgen_second r)].
Qed.

(** Where [r = 0] or [α] holds, the pair is [(a1, refl)]. *)
Lemma cgsem_sgen_pair_refl r : csem_has_ty phi (PT :: Gamma) a1 A -> entails phi (cor (ceq r d0) a) ->
  J phi (pair (sgen_line A r d0 a p) (idpair (cor (ceq r d0) a) (plam (line r))))
    (pair a1 (trefl a1)) (singleton A a1).
Proof.
  intros Ha1 Hc.
  assert (Hu : J phi (sgen_line A r d0 a p) a1 A)
    by exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _ (cgsem_sgen_line_or _ _ _ _ _ _ _ _ _ _ D HU K r d0 Hc)
      (cgsdata_end1 _ _ _ _ _ _ _ _ _ _ D)).
  apply cgsem_pair_singleton; [exact (ckv_eq _ _ _ _ K) | exact Ha1 | exact Hu |].
  unfold trefl; apply cgsem_idpair; [exact (cgsem_sgen_tid r) | split | | exact (cgsem_sgen_plam_eq r)].
  - exact (CartesianInterval_Conj.Entailment.E_refl _ _).
  - exact (entails_le _ _ _ Hc (cof_le_tl _ _)).
  - apply cgsem_plam_cong; [exact (cgsem_sgen_plam r) |].
    pose proof (cgsdata_end1 _ _ _ _ _ _ _ _ _ _ (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D)) as E1.
    exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _
      (cgsem_sgen_line_or1 _ r (dvar 0) (fun z Hz => E_hyp _ _ Hz) (entails_shift _ _ Hc)) E1).
Qed.

(** At [r = 1], the pair is [(a0, (α, p))]. *)
Lemma cgsem_sgen_pair_one : csem_has_ty phi (PT :: Gamma) a1 A ->
  J phi (pair (sgen_line A d1 d0 a p) (idpair (cor (ceq d1 d0) a) (plam (line d1))))
    (pair a0 (idpair a p)) (singleton A a1).
Proof.
  intros Ha1; pose proof (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D) as D1; pose proof (ckv_dshift _ _ _ _ K) as K1.
  assert (Hu : J phi (sgen_line A d1 d0 a p) a0 A)
    by exact (cgsem_tm_trans _ _ _ _ _ _ _ _ _
      (cgsem_sgen_line_x1 _ _ _ _ _ _ _ _ _ _ D HU K d1 d0 (CartesianInterval_Conj.Entailment.E_refl _ _))
      (cgsdata_end0 _ _ _ _ _ _ _ _ _ _ D)).
  apply cgsem_pair_singleton; [exact (ckv_eq _ _ _ _ K) | exact Ha1 | exact Hu |].
  apply cgsem_idpair; [exact (cgsem_sgen_tid d1) | split | | exact (cgsem_sgen_plam_eq d1)].
  - apply (E_or_elim _ (ceq d1 d0) a); [| apply E_hyp; now left | apply E_hyp; now left].
    apply CartesianInterval_Conj.Entailment.E_absurd, dim_conv_sym; apply E_hyp; now left.
  - apply E_or_r, E_hyp; now left.
  - (* The path at [1] is [p], by η. *)
    assert (Hp : J phi p p (TPath (ty_dshift A) (sgen_line A d1 d0 a p) a1)).
    { refine (cgsem_tm_conv _ _ _ _ _ _ _ _ _ (cgv_at _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 D)))) _).
      apply cgsem_ty_path; [exact (cgsdata_ty _ _ _ _ _ _ _ _ _ _ D1) | |];
        rewrite ty_dsubst1_shift;
        [exact (cgsem_tm_sym _ _ _ _ _ _ _ _ Hu) | exact (cgv_at _ _ _ _ _ _ _ _ (proj1 (proj2 D)))]. }
    refine (cgsem_tm_trans _ _ _ _ _ _ _ _ _ _ (cgsem_tm_sym _ _ _ _ _ _ _ _ (cgsem_path_eta _ _ _ _ _ _ _ _ _ Hp))).
    apply cgsem_plam_cong; [exact (cgsem_sgen_plam d1) |].
    exact (cgsem_sgen_line_x1 _ _ _ _ _ _ _ _ _ _ D1 HU K1 d1 (dvar 0) (CartesianInterval_Conj.Entailment.E_refl _ _)).
Qed.

End Pair.

(** * The path in the singleton type *)

Section Path.

Variables (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm)
  (A : ty) (a0 a1 : tm) (a : cof) (p : tm).
Hypothesis D : cgsdata phi Gamma PT cg kg A a0 a1 a p.
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis K : ckv phi (PT :: Gamma) A A.
Hypothesis Ha1 : csem_has_ty phi (PT :: Gamma) a1 A.
Hypothesis Ha1s : csem_has_ty (cshift_ctx phi) (dshift_ctx (PT :: Gamma)) (tm_dshift a1) (ty_dshift A).

Local Notation J psi t u B := (cgsem_tm_eq psi Gamma PT cg kg t u B).

(** The body of [scontr_path], under its binder. *)
Lemma cgsem_scontr_body :
  cgsem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg)
    (pair (tm_dsubst1 d0 (scontr_line A a p))
       (idpair (cor (ceq (dvar 0) d0) (cshift a)) (plam (scontr_line A a p))))
    (pair (tm_dsubst1 d0 (scontr_line A a p))
       (idpair (cor (ceq (dvar 0) d0) (cshift a)) (plam (scontr_line A a p))))
    (ty_dshift (singleton A a1)).
Proof.
  change (ty_dshift (singleton A a1)) with (ty_dsubst dshift (singleton A a1)).
  rewrite ty_dsubst_singleton, tm_dsubst1_scontr_line.
  exact (cgsem_sgen_pair _ _ _ _ _ _ _ _ _ _ (cgsdata_shift _ _ _ _ _ _ _ _ _ _ D) HU
    (ckv_dshift _ _ _ _ K) (dvar 0) Ha1s).
Qed.

Theorem cgsem_scontr_path :
  J phi (scontr_path A a p) (scontr_path A a p)
    (TPath (ty_dshift (singleton A a1)) (pair a1 (trefl a1)) (pair a0 (idpair a p))).
Proof.
  unfold scontr_path; apply cgsem_plam; [exact cgsem_scontr_body | |];
    rewrite ty_dsubst1_shift, tm_dsubst1_pair, tm_dsubst1_scontr_second, tm_dsubst1_scontr_line,
      tm_dsubst1_sgen_first.
  - exact (cgsem_sgen_pair_refl _ _ _ _ _ _ _ _ _ _ D HU K d0 Ha1
      (E_or_l _ _ _ (CartesianInterval_Conj.Entailment.E_refl _ _))).
  - exact (cgsem_sgen_pair_one _ _ _ _ _ _ _ _ _ _ D HU K Ha1).
Qed.

(** Where its cofibration holds, [scontr_path] is constant at
    [(a1, refl)]. *)
Theorem cgsem_scontr_path_cof r : entails phi a ->
  J phi (papp (scontr_path A a p) r) (pair a1 (trefl a1)) (singleton A a1).
Proof.
  intros Ha; pose proof (cgsem_path_beta _ _ _ _ _ _ _ _ _ r cgsem_scontr_path) as E.
  unfold scontr_path in E |- *; rewrite ty_dsubst1_shift in E.
  refine (cgsem_tm_trans _ _ _ _ _ _ _ _ _ E _).
  rewrite tm_dsubst1_pair, tm_dsubst1_scontr_second, tm_dsubst1_scontr_line, tm_dsubst1_sgen_first.
  exact (cgsem_sgen_pair_refl _ _ _ _ _ _ _ _ _ _ D HU K r Ha1 (E_or_r _ _ _ Ha)).
Qed.

End Path.
