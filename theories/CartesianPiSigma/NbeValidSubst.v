(** Semantic substitutions for C1c's completeness model, and validity
    at every substitution of dimensions ([ckv], NbeKanLine.v) under
    them. A substitution [σ] from [Γ] to [Δ] is semantic when it takes
    substitutions related at [Γ] to substitutions related at [Δ]; the
    semantic judgments of types are closed under it by composition of
    substitutions, without evaluating a substituted term. A pair valid
    at every substitution of dimensions stays so under a substitution
    semantic at every substitution of dimensions: the instance at one
    term, weakening, and context conversion, which the fundamental
    lemma uses for the types of application, of the second projection,
    of [if] and of variables.

    Source: Written here, following the validity of substitutions of
    LogRel-Coq's logical relation (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), as NbeSubst.v
    does, read in the completeness model of NbeSemJudg.v.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeKanLineAll, CartesianPiSigma.NbeSemForm,
    CartesianPiSigma.ContextLaws, CartesianPiSigma.SubstLaws,
    CartesianPiSigma.SyntaxLaws, CartesianInterval.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Syntax.
From Loquat.CartesianPiSigma Require Export NbeKanLineAll.
From Loquat.CartesianPiSigma Require Import NbeSemForm ContextLaws SubstLaws SyntaxLaws.
Import ListNotations.

(** * Semantic substitutions *)

(** [σ] takes substitutions related at [Γ] to substitutions related at
    [Δ], at each stage that satisfies [φ]. *)
Definition csem_subst (phi : list cof) (Gamma : list ty) (sigma : nat -> tm) (Delta : list ty) : Prop :=
  csem_ctx phi Gamma /\
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' ->
    csub_per Delta delta (fun k => tm_subst tau (sigma k)) rho (fun k => tm_subst tau' (sigma k)) rho'.

(** Related substitutions along pointwise equal substitutions. *)
Lemma csub_per_sext Gamma delta tau1 tau2 rho tau1' tau2' rho' :
  (forall n, tau1 n = tau2 n) -> (forall n, tau1' n = tau2' n) ->
  csub_per Gamma delta tau1 rho tau1' rho' -> csub_per Gamma delta tau2 rho tau2' rho'.
Proof.
  revert tau1 tau2 tau1' tau2'; induction Gamma as [| A Gamma IH];
    intros tau1 tau2 tau1' tau2' E E' H; [exact I |].
  destruct H as (H1 & H2); split.
  - apply (IH (stl tau1) _ (stl tau1')); [intros n; apply E | intros n; apply E' | exact H1].
  - simpl; rewrite <- (ty_subst_ext A (stl tau1) (stl tau2)), <- E, <- E'; [exact H2 |].
    intros n; apply E.
Qed.

Lemma csem_subst_sext phi Gamma sigma sigma' Delta : (forall n, sigma n = sigma' n) ->
  csem_subst phi Gamma sigma Delta -> csem_subst phi Gamma sigma' Delta.
Proof.
  intros E (HG & H); split; [exact HG |]; intros delta tau rho tau' rho' Hs G G' S.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (H _ _ _ _ _ Hs G G' S)); intros n; now rewrite E.
Qed.

(** The semantic judgments of types under a semantic substitution. *)
Lemma csem_ty_subst phi Gamma sigma Delta A B :
  csem_subst phi Gamma sigma Delta -> csem_ty_eq phi Delta A B ->
  csem_ty_eq phi Gamma (ty_subst sigma A) (ty_subst sigma B).
Proof.
  intros (HG & Hs) (_ & H); split; [exact HG |].
  intros delta tau rho tau' rho' Hd G G' E; rewrite !ty_subst_comp.
  exact (H _ _ _ _ _ Hd G G' (Hs _ _ _ _ _ Hd G G' E)).
Qed.

(** The lifted substitution, at a domain valid after substitution. *)
Lemma csem_subst_up phi Gamma sigma Delta A :
  csem_subst phi Gamma sigma Delta -> csem_wf_ty phi Gamma (ty_subst sigma A) ->
  csem_subst phi (ty_subst sigma A :: Gamma) (up sigma) (A :: Delta).
Proof.
  intros (HG & H) HA; split; [exact (csem_ctx_cons _ _ _ HG HA) |].
  intros delta tau rho tau' rho' Hs G G' (E1 & E2); split.
  - refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (H _ _ _ _ _ Hs G G' E1));
      intros n; unfold stl, up, scons; rewrite tm_subst_ren; reflexivity.
  - cbn [stl up scons]; rewrite (ty_subst_ext A _ (fun n => tm_subst (stl tau) (sigma n)))
      by (intros n; unfold stl, up, scons; rewrite tm_subst_ren; reflexivity).
    rewrite <- ty_subst_comp; exact E2.
Qed.

(** * At every substitution of dimensions *)

Definition csem_subst_dc (phi : list cof) (Gamma : list ty) (sigma : nat -> tm) (Delta : list ty) : Prop :=
  forall zeta, csem_subst (map (csubst zeta) phi) (dctx zeta Gamma) (fun k => tm_dsubst zeta (sigma k))
    (dctx zeta Delta).

Lemma csem_ty_subst_dc phi Gamma sigma Delta A A' : csem_subst_dc phi Gamma sigma Delta ->
  (forall zeta, csem_ty_eq (map (csubst zeta) phi) (dctx zeta Delta) (ty_dsubst zeta A) (ty_dsubst zeta A')) ->
  forall zeta, csem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma)
    (ty_dsubst zeta (ty_subst sigma A)) (ty_dsubst zeta (ty_subst sigma A')).
Proof. intros S H zeta; rewrite !ty_dsubst_subst; exact (csem_ty_subst _ _ _ _ _ _ (S zeta) (H zeta)). Qed.

Lemma csem_subst_dc_up phi Gamma sigma Delta A : csem_subst_dc phi Gamma sigma Delta ->
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta (ty_subst sigma A))) ->
  csem_subst_dc phi (ty_subst sigma A :: Gamma) (up sigma) (A :: Delta).
Proof.
  intros S HA zeta; simpl; specialize (HA zeta); rewrite ty_dsubst_subst in HA |- *.
  refine (csem_subst_sext _ _ _ _ _ _ (csem_subst_up _ _ _ _ _ (S zeta) HA)).
  intros [| n]; [reflexivity |]; symmetry; apply tm_dsubst_ren.
Qed.

Lemma csem_subst_dc_dlift phi Gamma sigma Delta : csem_subst_dc phi Gamma sigma Delta ->
  csem_subst_dc (cshift_ctx phi) (dshift_ctx Gamma) (dlift sigma) (dshift_ctx Delta).
Proof.
  intros S zeta; set (z := fun n => dsubst zeta (dshift n)).
  assert (Ec : map (csubst zeta) (cshift_ctx phi) = map (csubst z) phi).
  { unfold cshift_ctx, cshift; rewrite map_map; apply map_ext; intros a; apply Syntax.csubst_comp. }
  rewrite Ec, <- (dctx_dshift Gamma), <- (dctx_dshift Delta), (dctx_comp dshift zeta Gamma),
    (dctx_comp dshift zeta Delta).
  refine (csem_subst_sext _ _ _ _ _ _ (S z)); intros n; unfold dlift, tm_dshift.
  symmetry; apply tm_dsubst_comp.
Qed.

(** * Validity under a semantic substitution *)

(** A valid pair is equal at every substitution of dimensions. *)
Lemma ckv_dc phi Gamma A A' : ckv phi Gamma A A' -> forall zeta,
  csem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A').
Proof. destruct A; intros HK; exact (proj1 HK). Qed.

Lemma ckv_subst B : forall phi Gamma sigma Delta B', csem_subst_dc phi Gamma sigma Delta ->
  ckv phi Delta B B' -> ckv phi Gamma (ty_subst sigma B) (ty_subst sigma B').
Proof.
  induction B as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1]; intros phi Gamma sigma Delta B' S (H & K);
    (split; [exact (csem_ty_subst_dc _ _ _ _ _ _ S H) |]);
    destruct B'; simpl in K |- *; try contradiction; try exact I.
  1, 2: assert (HA := IHA _ _ _ _ _ S (proj1 K)); split; [exact HA |];
    refine (IHB _ _ _ (A :: Delta) _ _ (proj2 K));
    exact (csem_subst_dc_up _ _ _ _ _ S (fun zeta => csem_ty_wf_l _ _ _ _ (ckv_dc _ _ _ _ HA zeta))).
  exact (IHA _ _ _ _ _ (csem_subst_dc_dlift _ _ _ _ S) K).
Qed.

(** ** The instance at one term *)

Lemma csem_subst_one phi Gamma A u : csem_has_ty phi Gamma u A ->
  csem_subst phi Gamma (scons u var) (A :: Gamma).
Proof.
  intros ((HG & _) & H); split; [exact HG |]; intros delta tau rho tau' rho' Hs G G' E.
  split; [exact E | exact (H _ _ _ _ _ Hs G G' E)].
Qed.

Corollary ckv_subst1 phi Gamma A B B' u :
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta u) (ty_dsubst zeta A)) ->
  ckv phi (A :: Gamma) B B' -> ckv phi Gamma (ty_subst1 u B) (ty_subst1 u B').
Proof.
  intros Hu; apply ckv_subst; intros zeta.
  refine (csem_subst_sext _ _ _ _ _ _ (csem_subst_one _ _ _ _ (Hu zeta))); intros [| n]; reflexivity.
Qed.

(** ** Weakening *)

Lemma csem_subst_wk phi Gamma A : csem_wf_ty phi Gamma A ->
  csem_subst phi (A :: Gamma) (fun k => var (S k)) Gamma.
Proof.
  intros HA; split; [exact (csem_ctx_cons _ _ _ (proj1 HA) HA) |].
  intros delta tau rho tau' rho' Hs G G' E; exact (proj1 E).
Qed.

Corollary ckv_wk phi Gamma A B B' :
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A)) ->
  ckv phi Gamma B B' -> ckv phi (A :: Gamma) (ty_ren S B) (ty_ren S B').
Proof.
  intros HA K; rewrite <- !ty_subst_var_ren; refine (ckv_subst _ _ _ _ _ _ _ K); intros zeta.
  refine (csem_subst_sext _ _ _ _ _ _ (csem_subst_wk _ _ _ (HA zeta))); intros n; reflexivity.
Qed.

(** ** Context conversion *)

Lemma csem_subst_conv phi Gamma A A' : csem_ty_eq phi Gamma A A' ->
  csem_subst phi (A' :: Gamma) var (A :: Gamma).
Proof.
  intros HA; pose proof (csem_ty_wf_r _ _ _ _ HA) as HA'; pose proof (proj1 HA') as HG.
  split; [exact (csem_ctx_cons _ _ _ HG HA') |].
  intros delta tau rho tau' rho' Hs G G' (E1 & E2); split; [exact E1 |].
  refine (proj2 (cper_teq _ _ _ _ _ _ _ _ (proj2 HA _ _ _ _ _ Hs G G _)) E2).
  exact (csub_per_refl_l _ _ _ _ _ _ (HG _ Hs) G G' E1).
Qed.

Corollary ckv_ctx_conv phi Gamma A A' B B' :
  (forall zeta, csem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A')) ->
  ckv phi (A :: Gamma) B B' -> ckv phi (A' :: Gamma) B B'.
Proof.
  intros HA K; rewrite <- (ty_subst_id B), <- (ty_subst_id B').
  refine (ckv_subst _ _ _ _ _ _ _ K); intros zeta.
  refine (csem_subst_sext _ _ _ _ _ _ (csem_subst_conv _ _ _ _ (HA zeta))); intros n; reflexivity.
Qed.
