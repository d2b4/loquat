(** Closures related to types under pointed cofibration hypotheses, for
    C4's checker, which reads the head of a type at the stage of the
    unifier of the face its hypotheses entail (decisions.md, 2026-11-07,
    part (e3c)). A closure related to a type is related to the type's
    instance at every stage, at the closure's instance there
    ([crel_ty_at]), by the model's stability under stages and the
    environment of a context at a later stage (GluingEnvStage.v). Under
    hypotheses that entail the equations of a face that unification
    solves ([pointed], Pointed.v), every face's unifier factors through
    that face's ([pointed_later]), so a closure is related to a type
    face by face exactly when its instance at that unifier is related to
    the type's ([crel_ty_cof_pointed]), and likewise contexts
    ([crel_ctx_cof_pointed]). The hypotheses entail the unifier's
    equations ([pointed_unifier]), so a cofibration they do not entail
    does not hold at the unifier ([pointed_not_entails]), and the
    checker's contexts and types
    related under them are related at the unifier under none
    ([ctx_of_pointed], [ty_of_pointed]), and a closure related there to
    a type is related to it under them ([crel_ty_cof_unifier]). Parts
    (e3d3b3c1), (e3d3b3c2a) and (e3d3d3c2) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after CheckerSyn.v's
    [crel_ty_syn], which relates a syntactic type face by face at each
    face's unifier, and CartesianInterval's Pointed.v, whose
    [face_entails] reads a solved face's hypotheses at its unifier.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision Unify Unifiers Stability InstanceLaws.
From Loquat.CartesianUniverses Require Import GluingEnvModel GluingEnvStage NbeSemDsubst NbeS1indSides
  NbeUnatOfTeq NbeSemComplete Presupposition CtxConv CheckerCtx CheckerConvFaces CheckerCtxCof CheckerCases.
Import ListNotations.

(** * Closures at a stage *)

(** A closure whose instance at a stage is related to a type at the
    environments of the type's context moved there is related to the
    type's instance at the stage, at the closure's instance. *)

Lemma crel_ty_stage s Gamma T A rho delta l : wf_ctx [] Gamma -> wf_ty [] (dctx s Gamma) (ty_dsubst s T) ->
  cereg rho ->
  (forall xi, cteq l T (cenv_shift s (cenv_ctx Gamma xi)) (dcomp s dvar) A (cenv_shift s (cenv_ren xi rho)) (dcomp s delta)) ->
  crel_ty (dctx s Gamma) (ty_dsubst s T) (A, cenv_shift s rho, dcomp s delta).
Proof.
  intros HG W Gr H; split; [exact (cereg_shift _ _ Gr) |].
  destruct (csem_of_wf _ _ W) as (_ & lW & Hl); exists (max lW l); intros xi.
  pose proof (cereg_cenv_ctx (dctx s Gamma) xi) as G0.
  pose proof (cereg_shift s _ (cereg_cenv_ctx Gamma xi)) as G1.
  pose proof (cereg_shift s _ (cereg_ren xi _ Gr)) as G2.
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil dvar) G0 G1
    (csub_per_cenv _ _ _ _ G0 G1 (fun k => k) (cenv_per_stage s _ HG xi))) as D1.
  rewrite !ty_subst_id in D1.
  assert (D3 : cteq l (ty_dsubst s T) (cenv_shift s (cenv_ctx Gamma xi)) dvar (ty_dsubst dvar A)
    (cenv_shift s (cenv_ren xi rho)) (dcomp s delta)).
  { apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G1 G2)).
    refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G2 G1 G2 (fun k => comp_eq_refl _) _ (fun k => comp_eq_refl _) _ (H xi)).
    - exact (seq_trans _ _ _ (dcomp_id_r _) (seq_sym _ _ (dcomp_id_l _))).
    - exact (seq_sym _ _ (dcomp_id_r _)). }
  rewrite ty_dsubst_id in D3; pose proof (cereg_ren xi _ (cereg_shift s _ Gr)) as G3.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 G2 G0 G3 (fun k => comp_eq_refl _) (seq_refl _)
    (ceenv_shift_ren _ _ _) (seq_refl _) _).
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ G0 G1 G2 (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) D1)
    (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) D3)).
Qed.

(** So a closure related to a type is related to the type's instance at
    a stage, at the closure's instance there. *)
Lemma crel_ty_at s Gamma T A rho delta : wf_ty [] Gamma T -> crel_ty Gamma T (A, rho, delta) ->
  crel_ty (dctx s Gamma) (ty_dsubst s T) (A, cenv_shift s rho, dcomp s delta).
Proof.
  intros W (Gr & l & H); apply (crel_ty_stage _ _ _ _ _ _ l (wf_ty_wf_ctx _ _ _ W) (wf_ty_dsubst s _ _ W) Gr).
  intros xi; exact (cteq_shift _ _ _ _ _ _ _ s (cereg_cenv_ctx Gamma xi) (cereg_ren xi _ Gr) (H xi)).
Qed.

(** * Under pointed hypotheses *)

(** A relation at a unifier, at every later one. *)
Lemma crel_ty_later Gamma T A rho delta theta theta' : cereg rho ->
  wf_ty [] (dctx theta Gamma) (ty_dsubst theta T) -> (forall k, dsubst theta' (theta k) = theta' k) ->
  crel_ty (dctx theta Gamma) (ty_dsubst theta T) (clo_at theta (A, rho, delta)) ->
  crel_ty (dctx theta' Gamma) (ty_dsubst theta' T) (clo_at theta' (A, rho, delta)).
Proof.
  intros Gr W Ht H; pose proof (crel_ty_at theta' _ _ _ _ _ W H) as H'; cbn [clo_at] in H' |- *.
  rewrite dctx_comp, ty_dsubst_comp, (ty_dsubst_ext T _ _ Ht), (map_ext _ _ (fun X => ty_dsubst_ext X _ _ Ht)) in H'.
  refine (crel_ty_eenv _ _ _ _ _ _ _ (cereg_shift _ _ Gr) _ _ H').
  - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ Gr) (ceenv_shift_seq _ _ _ Gr Ht)).
  - exact (seq_trans _ _ _ (seq_sym _ _ (dcomp_assoc _ _ _)) (dcomp_seq _ _ _ _ Ht (seq_refl _))).
Qed.

(** Under hypotheses that entail a solved face's equations, every
    stage that makes them hold factors through the face's unifier. *)
Lemma pointed_later phi F theta theta' : In F (choices (map nf phi)) -> solve dvar F = Some theta ->
  (forall e, In e F -> entails phi (eqc e)) -> Instances.sat theta' phi ->
  forall k, dsubst theta' (theta k) = theta' k.
Proof.
  intros HF Hs He Hsat' k; pose proof (face_solve phi F HF) as Hf; rewrite Hs in Hf; destruct Hf as [_ Hun].
  symmetry; apply (sat_entails_eq _ phi (dvar k) (theta k) Hsat').
  apply (entails_cut_all _ _ (Hun k)); intros c Hc; apply in_app_iff in Hc as [Hc | Hc]; [| now apply E_hyp].
  apply in_map_iff in Hc as (e & <- & Hi); exact (He e Hi).
Qed.

(** A closure related to a type face by face is related to it at that
    unifier, and conversely. *)
Theorem crel_ty_cof_pointed phi Gamma T A rho delta F theta :
  cereg rho -> wf_ty phi Gamma T -> In F (choices (map nf phi)) -> solve dvar F = Some theta ->
  (forall e, In e F -> entails phi (eqc e)) ->
  crel_ty_cof phi Gamma T (A, rho, delta) <->
  crel_ty (dctx theta Gamma) (ty_dsubst theta T) (clo_at theta (A, rho, delta)).
Proof.
  intros Gr W HF Hs He; unfold crel_ty_cof; rewrite Forall_forall; split.
  - intros (_ & H); specialize (H F HF); unfold crel_face in H; rewrite Hs in H; exact H.
  - intros H; split; [exact Gr |]; intros F' HF'; unfold crel_face.
    pose proof (face_solve phi F' HF') as Hf'; destruct (solve dvar F') as [theta' |]; [| exact I].
    pose proof (face_solve phi F HF) as Hf; rewrite Hs in Hf.
    exact (crel_ty_later _ _ _ _ _ _ _ Gr (wf_ty_inst _ _ _ _ W (proj1 Hf))
      (pointed_later _ _ _ _ HF Hs He (proj1 Hf')) H).
Qed.

(** Contexts of closures, the same. *)
Lemma crel_ctx_later phi Gamma D theta theta' : wf_ctx phi Gamma -> Forall clo_reg D -> Instances.sat theta phi ->
  (forall k, dsubst theta' (theta k) = theta' k) ->
  crel_ctx (dctx theta Gamma) (map (clo_at theta) D) -> crel_ctx (dctx theta' Gamma) (map (clo_at theta') D).
Proof.
  intros HG HR Hsat Ht; revert D HR HG; induction Gamma as [| X Gamma IH]; intros [| [[B rho] delta] D] HR HG H;
    try contradiction; [exact I |].
  inversion HG as [| ? ? ? HG' WX]; inversion HR as [| ? ? Gr HR']; destruct H as [H HC].
  split; [exact (IH _ HR' HG' H) |].
  exact (crel_ty_later _ _ _ _ _ _ _ Gr (wf_ty_inst _ _ _ _ WX Hsat) Ht HC).
Qed.

Theorem crel_ctx_cof_pointed phi Gamma D F theta :
  wf_ctx phi Gamma -> length D = length Gamma -> Forall clo_reg D ->
  In F (choices (map nf phi)) -> solve dvar F = Some theta -> (forall e, In e F -> entails phi (eqc e)) ->
  crel_ctx_cof phi Gamma D <-> crel_ctx (dctx theta Gamma) (map (clo_at theta) D).
Proof.
  intros HG HL HR HF Hs He; split.
  - intros (_ & _ & H); rewrite Forall_forall in H; specialize (H F HF); unfold crel_ctx_face in H.
    rewrite Hs in H; exact H.
  - intros H; split; [exact HL | split; [exact HR |]]; rewrite Forall_forall; intros F' HF'; unfold crel_ctx_face.
    pose proof (face_solve phi F' HF') as Hf'; destruct (solve dvar F') as [theta' |]; [| exact I].
    pose proof (face_solve phi F HF) as Hf; rewrite Hs in Hf.
    exact (crel_ctx_later _ _ _ _ _ HG HR (proj1 Hf) (pointed_later _ _ _ _ HF Hs He (proj1 Hf')) H).
Qed.

(** * At the unifier *)

Section Unifier.

(** Hypotheses that entail the equations of a face that unification
    solves. *)
Variables (phi : list cof) (F : list eqn) (theta : nat -> dim).
Hypothesis HF : In F (choices (map nf phi)).
Hypothesis Hs : solve dvar F = Some theta.
Hypothesis He : forall e, In e F -> entails phi (eqc e).

(** The hypotheses entail the unifier's equations, which make them
    hold, and the unifier is idempotent. *)
Lemma pointed_unifier : entails_unifier phi theta.
Proof.
  intros k; pose proof (face_solve phi F HF) as Hf; rewrite Hs in Hf; destruct Hf as [_ Hun].
  apply (entails_cut_all _ _ (Hun k)); intros c Hc; apply in_app_iff in Hc as [Hc | Hc]; [| now apply E_hyp].
  apply in_map_iff in Hc as (e & <- & Hi); exact (He e Hi).
Qed.

(** A cofibration the hypotheses do not entail does not hold at the
    unifier. *)
Lemma pointed_not_entails c : ~ entails phi c -> decide [] (csubst theta c) = false.
Proof. intros Nc; exact (decide_not_entails _ _ (unifier_not_entails _ _ _ pointed_unifier Nc)). Qed.

Lemma pointed_sat : Instances.sat theta phi.
Proof. pose proof (face_solve phi F HF) as Hf; rewrite Hs in Hf; exact (proj1 Hf). Qed.

Lemma pointed_idem : forall k, dsubst theta (theta k) = theta k.
Proof. exact (proj1 (solve_unifies F dvar theta (fun k => eq_refl) Hs)). Qed.

Lemma ty_dsubst_pointed X : ty_dsubst theta (ty_dsubst theta X) = ty_dsubst theta X.
Proof. rewrite ty_dsubst_comp; apply ty_dsubst_ext, pointed_idem. Qed.

Lemma dctx_pointed Gamma : dctx theta (dctx theta Gamma) = dctx theta Gamma.
Proof. rewrite dctx_comp; apply map_ext; intros X; apply ty_dsubst_ext, pointed_idem. Qed.

(** A context and a type related to closures under the hypotheses are
    related to their instances at the unifier under none. *)
Theorem ctx_of_pointed D Gamma : ctx_of phi D Gamma -> ctx_of [] (map (clo_at theta) D) (dctx theta Gamma).
Proof.
  intros (HG & HD); split.
  - exact (proj1 judg_cof_le _ _ (proj1 judg_dsubst _ _ HG theta) _ (Instances.sat_le _ _ pointed_sat)).
  - exact (crel_ctx_cof_nil _ _ (proj1 (crel_ctx_cof_pointed _ _ _ _ _ HG (proj1 HD) (proj1 (proj2 HD)) HF Hs He) HD)).
Qed.

Theorem ty_of_pointed Gamma C T : ty_of phi Gamma C T -> ty_of [] (dctx theta Gamma) (clo_at theta C) (ty_dsubst theta T).
Proof.
  intros (W & H); split; [exact (wf_ty_inst _ _ _ _ W pointed_sat) |].
  apply crel_ty_cof_nil; destruct H as (_ & H); rewrite Forall_forall in H; specialize (H F HF).
  unfold crel_face in H; rewrite Hs in H; exact H.
Qed.

(** A closure related to a type at the unifier, under no hypotheses,
    is related to it face by face under the hypotheses, at a type valid
    under them. *)
Theorem crel_ty_cof_unifier Gamma X C : cereg (let '(_, r, _) := C in r) -> wf_ctx phi Gamma ->
  wf_ty [] (dctx theta Gamma) X -> crel_ty (dctx theta Gamma) X C ->
  wf_ty phi Gamma X /\ crel_ty_cof phi Gamma X C.
Proof.
  intros Gr HG W H; destruct C as [[A rho] delta].
  pose proof (proj1 (ty_eq_wf_ty _ _ _ _ (ty_eq_unifier _ _ _ _ _ pointed_unifier HG (TE_refl _ _ _ W)))) as W'.
  split; [exact W' |].
  apply (proj2 (crel_ty_cof_pointed _ _ _ _ _ _ _ _ Gr W' HF Hs He)).
  pose proof (crel_ty_at theta _ _ _ _ _ W H) as H'; rewrite dctx_pointed in H'; exact H'.
Qed.

End Unifier.

(** * Examples *)

(** The booleans' closure in the empty context, at any stage, is
    related to the booleans. *)
Example crel_bool_at s : crel_ty [] TBool (TBool, cenv_shift s (senv [] (fun k => k)), dcomp s dvar).
Proof. exact (crel_ty_at s [] TBool _ _ _ (W_bool _ _ (C_nil _)) (crel_ty_wf _ [] _ (W_bool _ _ (C_nil _)) I)). Qed.
