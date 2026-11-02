(** The glued validity of the types of equivalences in C3's gluing
    relation (GluingSemantic.v): [equiv T B] is glued valid at every
    glued substitution (GluingSubst.v) at which [T] and [B] are
    ([gw_ty]). The proof follows NbeSemEquiv.v's [csem_ty_equiv]
    through the glued rules of formation (GluingPiSigma.v,
    GluingPaths.v), of variables and of application. Validity at every
    glued substitution makes weakening and the shift of a path type's
    line, which NbeSemEquiv.v reads as semantic substitutions, a
    restriction of the substitution. The rule of Glue types
    (GluingGlueType.v) asks the type of its equivalences glued valid
    where the cofibration holds, to relate the equivalence to its
    readback there; the fundamental lemma (GluingFundamental.v) has it
    from this. Part (l4a) of docs/plans/c3-plainness.md.

    Source: Written here, following C2's GluingEquiv.v (CartesianGlue),
    unchanged but for its terms, and through it C2's NbeSemEquiv.v's
    [csem_ty_equiv], for the definitions of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.7 ([Contractible], p. 442;
    [HFiber] and equivalences, p. 443), read in the gluing relation.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingSubst, CartesianCircle.GluingPiSigma,
    CartesianCircle.GluingPaths, CartesianCircle.GluingValid,
    CartesianCircle.Equivalences, CartesianCircle.EquivTyping,
    CartesianCircle.Injectivity, CartesianCircle.Presupposition,
    CartesianCircle.SubstInstances, CartesianCircle.SubstLaws,
    CartesianCircle.SyntaxLaws, CartesianCircle.ContextLaws,
    CartesianInterval.Stability, CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Stages.
From Loquat.CartesianCircle Require Export GluingSubst.
From Loquat.CartesianCircle Require Import GluingPiSigma GluingPaths GluingValid Equivalences
  EquivTyping Injectivity Presupposition SubstInstances SubstLaws SyntaxLaws ContextLaws.
Import ListNotations.

(** * Validity at every glued substitution *)

Definition gw_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  forall psi Delta zeta sigma, glued_subst phi Gamma psi Delta zeta sigma ->
  glued_wf_ty psi Delta (ty_subst sigma (ty_dsubst zeta A)).

Definition gw_tm (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  forall psi Delta zeta sigma, glued_subst phi Gamma psi Delta zeta sigma ->
  glued_has_ty psi Delta (tm_subst sigma (tm_dsubst zeta t)) (ty_subst sigma (ty_dsubst zeta A)).

(** * Glued substitutions restricted *)

Lemma glued_subst_tl phi Gamma psi Delta zeta sigma A :
  glued_subst phi (A :: Gamma) psi Delta zeta sigma ->
  glued_subst phi Gamma psi Delta zeta (fun n => sigma (S n)).
Proof.
  intros (Hle & HD & Hs & Hg); split; [exact Hle | split; [exact HD | split]].
  - intros n B Hn; pose proof (Hs _ _ (in_there _ _ _ _ Hn)) as H.
    rewrite ty_subst_ren in H; exact H.
  - intros n B Hn; pose proof (Hg _ _ (in_there _ _ _ _ Hn)) as H.
    rewrite ty_dsubst_ren, ty_subst_ren in H; exact H.
Qed.

Lemma glued_subst_cof_tl phi a Gamma psi Delta zeta sigma :
  glued_subst (a :: phi) Gamma psi Delta zeta sigma -> glued_subst phi Gamma psi Delta zeta sigma.
Proof. intros (Hle & H); exact (conj (cof_le_trans _ _ _ Hle (cof_le_tl _ _)) H). Qed.

Lemma glued_subst_undsubst tau phi Gamma psi Delta zeta sigma :
  glued_subst (map (csubst tau) phi) (dctx tau Gamma) psi Delta zeta sigma ->
  glued_subst phi Gamma psi Delta (dcomp zeta tau) sigma.
Proof.
  intros (Hle & HD & Hs & Hg); rewrite map_csubst_comp in Hle; rewrite dctx_comp in Hs.
  split; [exact Hle | split; [exact HD | split; [exact Hs |]]].
  intros n A HA; pose proof (Hg _ _ (in_ctx_dsubst tau _ _ _ HA)) as G.
  rewrite ty_dsubst_comp in G; exact G.
Qed.

(** * Weakening and substitution of dimensions *)

Lemma gw_ty_wk phi Gamma A B : gw_ty phi Gamma B -> gw_ty phi (A :: Gamma) (ty_ren S B).
Proof.
  intros H psi Delta zeta sigma Hs; rewrite ty_dsubst_ren, ty_subst_ren.
  exact (H _ _ _ _ (glued_subst_tl _ _ _ _ _ _ _ Hs)).
Qed.

Lemma gw_tm_wk phi Gamma A t B :
  gw_tm phi Gamma t B -> gw_tm phi (A :: Gamma) (tm_ren S t) (ty_ren S B).
Proof.
  intros H psi Delta zeta sigma Hs; rewrite ty_dsubst_ren, ty_subst_ren, tm_dsubst_ren, tm_subst_ren.
  exact (H _ _ _ _ (glued_subst_tl _ _ _ _ _ _ _ Hs)).
Qed.

Lemma gw_ty_dsubst tau phi Gamma A :
  gw_ty phi Gamma A -> gw_ty (map (csubst tau) phi) (dctx tau Gamma) (ty_dsubst tau A).
Proof.
  intros H psi Delta zeta sigma Hs; rewrite ty_dsubst_comp.
  exact (H _ _ _ _ (glued_subst_undsubst _ _ _ _ _ _ _ Hs)).
Qed.

Lemma gw_ty_dshift phi Gamma A :
  gw_ty phi Gamma A -> gw_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A).
Proof. intros H; rewrite <- dctx_dshift; exact (gw_ty_dsubst dshift _ _ _ H). Qed.

(** * The rules of formation, variables and application *)

Lemma gw_bind k phi Gamma A B :
  wf_ty phi Gamma (tbind k A B) -> gw_ty phi Gamma A -> gw_ty phi (A :: Gamma) B ->
  gw_ty phi Gamma (tbind k A B).
Proof.
  intros HW GA GB psi Delta zeta sigma Hs.
  assert (HA : wf_ty phi Gamma A)
    by (destruct k; [exact (proj1 (wf_pi_inv _ _ _ _ HW)) | exact (proj1 (wf_sigma_inv _ _ _ _ HW))]).
  pose proof (wf_ty_gsub _ _ _ _ _ _ _ HA Hs) as HA'.
  pose proof (GB _ _ _ _ (glued_subst_up _ _ _ _ _ _ A Hs HA')) as GB'.
  pose proof (wf_ty_gsub _ _ _ _ _ _ _ HW Hs) as HW'.
  destruct k; [exact (glued_W_pi _ _ _ _ HW' (GA _ _ _ _ Hs) GB') |
               exact (glued_W_sigma _ _ _ _ HW' (GA _ _ _ _ Hs) GB')].
Qed.

Corollary gw_pi phi Gamma A B :
  wf_ty phi Gamma (TPi A B) -> gw_ty phi Gamma A -> gw_ty phi (A :: Gamma) B ->
  gw_ty phi Gamma (TPi A B).
Proof. exact (gw_bind true phi Gamma A B). Qed.

Corollary gw_sigma phi Gamma A B :
  wf_ty phi Gamma (TSigma A B) -> gw_ty phi Gamma A -> gw_ty phi (A :: Gamma) B ->
  gw_ty phi Gamma (TSigma A B).
Proof. exact (gw_bind false phi Gamma A B). Qed.

Lemma gw_path phi Gamma A a0 a1 :
  wf_ty phi Gamma (TPath A a0 a1) -> gw_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  gw_tm phi Gamma a0 (ty_dsubst1 d0 A) -> gw_tm phi Gamma a1 (ty_dsubst1 d1 A) ->
  gw_ty phi Gamma (TPath A a0 a1).
Proof.
  intros HW GA G0 G1 psi Delta zeta sigma Hs.
  pose proof (G0 _ _ _ _ Hs) as H0; pose proof (G1 _ _ _ _ Hs) as H1.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H0, H1.
  exact (glued_W_path _ _ _ _ _ (wf_ty_gsub _ _ _ _ _ _ _ HW Hs)
    (GA _ _ _ _ (glued_subst_dlift _ _ _ _ _ _ Hs)) H0 H1).
Qed.

Lemma gw_var phi Gamma n A : in_ctx Gamma n A -> gw_tm phi Gamma (var n) A.
Proof. intros Hn psi Delta zeta sigma (_ & _ & _ & Hg); exact (Hg _ _ Hn). Qed.

Lemma gw_app phi Gamma A B t u :
  has_ty phi Gamma (app t u) (ty_subst1 u B) -> gw_tm phi Gamma t (TPi A B) ->
  gw_tm phi Gamma u A -> gw_tm phi Gamma (app t u) (ty_subst1 u B).
Proof.
  intros H Gt Gu psi Delta zeta sigma Hs.
  pose proof (has_ty_gsub _ _ _ _ _ _ _ _ H Hs) as H'.
  rewrite ty_dsubst_subst1, ty_subst_subst1 in H' |- *.
  exact (glued_T_app _ _ _ _ _ _ (Gt _ _ _ _ Hs) (Gu _ _ _ _ Hs) H').
Qed.

(** * Contractible types, fibers and equivalences *)

Lemma gw_contractible phi Gamma X :
  wf_ty phi Gamma (contractible X) -> gw_ty phi Gamma X -> gw_ty phi Gamma (contractible X).
Proof.
  intros HW GX; unfold contractible in *.
  destruct (wf_sigma_inv _ _ _ _ HW) as [_ HP]; destruct (wf_pi_inv _ _ _ _ HP) as [_ HQ].
  apply gw_sigma; [exact HW | exact GX |].
  apply gw_pi; [exact HP | exact (gw_ty_wk _ _ _ _ GX) |].
  apply gw_path; [exact HQ | apply gw_ty_dshift, gw_ty_wk, gw_ty_wk, GX | |];
    rewrite ty_dsubst1_shift; apply gw_var; [apply in_there |]; apply in_here.
Qed.

Lemma gw_hfiber phi Gamma T B f b :
  wf_ty phi Gamma (hfiber T B f b) -> gw_ty phi Gamma T -> gw_ty phi Gamma B ->
  gw_tm phi Gamma f (TPi T (ty_ren S B)) -> gw_tm phi Gamma b B ->
  gw_ty phi Gamma (hfiber T B f b).
Proof.
  intros HW GT GB Gf Gb; unfold hfiber in *.
  destruct (wf_sigma_inv _ _ _ _ HW) as [_ HP]; destruct (wf_path_inv _ _ _ _ _ HP) as (_ & H0 & _).
  apply gw_sigma; [exact HW | exact GT |].
  apply gw_path; [exact HP | apply gw_ty_dshift, gw_ty_wk, GB | |].
  - rewrite ty_dsubst1_shift in H0 |- *; rewrite <- (ty_subst1_var0_shift (ty_ren S B)) in H0 |- *.
    apply (gw_app _ _ (ty_ren S T)); [exact H0 | exact (gw_tm_wk _ _ _ _ _ Gf) |].
    apply gw_var, in_here.
  - rewrite ty_dsubst1_shift; exact (gw_tm_wk _ _ _ _ _ Gb).
Qed.

Theorem gw_equiv phi Gamma T B :
  wf_ty phi Gamma (equiv T B) -> gw_ty phi Gamma T -> gw_ty phi Gamma B ->
  gw_ty phi Gamma (equiv T B).
Proof.
  intros HW GT GB; unfold equiv in *.
  destruct (wf_sigma_inv _ _ _ _ HW) as [HF HC]; destruct (wf_pi_inv _ _ _ _ HC) as [_ HX].
  pose proof (proj1 (wf_sigma_inv _ _ _ _ HX)) as HH.
  apply gw_sigma; [exact HW | exact (gw_pi _ _ _ _ HF GT (gw_ty_wk _ _ _ _ GB)) |].
  apply gw_pi; [exact HC | exact (gw_ty_wk _ _ _ _ GB) |].
  apply gw_contractible; [exact HX |].
  apply gw_hfiber; [exact HH | apply gw_ty_wk, gw_ty_wk, GT | apply gw_ty_wk, gw_ty_wk, GB | |].
  - replace (TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))))
      with (ty_ren S (ty_ren S (TPi T (ty_ren S B)))).
    2: { cbn [ty_ren]; f_equal; rewrite !ty_ren_comp; apply ty_ren_ext; intros [| n]; reflexivity. }
    apply gw_var, in_there, in_here.
  - apply gw_var, in_here.
Qed.

(** * Examples *)

(** The type of equivalences from [bool] to itself is glued valid at
    every glued substitution. *)
Example gw_equiv_bool : gw_ty [] [] (equiv TBool TBool).
Proof.
  pose proof (W_bool [] [] (C_nil _)) as HB.
  apply gw_equiv; [| intros psi Delta zeta sigma _; apply glued_W_bool ..].
  exact (proj1 (ty_eq_wf_ty _ _ _ _ (equiv_eq _ _ _ _ _ _ HB HB (TE_refl _ _ _ HB) (TE_refl _ _ _ HB)))).
Qed.
