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
    ([crel_ctx_cof_pointed]). Part (e3d3b3c1) of C4's Dec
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
  NbeUnatOfTeq NbeSemComplete CheckerCtx CheckerConvFaces CheckerCtxCof.
Import ListNotations.

(** * Closures at a stage *)

(** A closure related to a type is related to the type's instance at a
    stage, at the closure's instance there. *)

Lemma crel_ty_at s Gamma T A rho delta : wf_ty [] Gamma T -> crel_ty Gamma T (A, rho, delta) ->
  crel_ty (dctx s Gamma) (ty_dsubst s T) (A, cenv_shift s rho, dcomp s delta).
Proof.
  intros W (Gr & l & H); pose proof (wf_ty_wf_ctx _ _ _ W) as HG.
  split; [exact (cereg_shift _ _ Gr) |].
  destruct (csem_of_wf _ _ (wf_ty_dsubst s _ _ W)) as (_ & lW & Hl); exists (max lW l); intros xi.
  pose proof (cereg_cenv_ctx (dctx s Gamma) xi) as G0.
  pose proof (cereg_shift s _ (cereg_cenv_ctx Gamma xi)) as G1.
  pose proof (cereg_shift s _ (cereg_ren xi _ Gr)) as G2.
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil dvar) G0 G1
    (csub_per_cenv _ _ _ _ G0 G1 (fun k => k) (cenv_per_stage s _ HG xi))) as D1.
  rewrite !ty_subst_id in D1.
  pose proof (cteq_shift _ _ _ _ _ _ _ s (cereg_cenv_ctx Gamma xi) (cereg_ren xi _ Gr) (H xi)) as D2.
  assert (D3 : cteq l (ty_dsubst s T) (cenv_shift s (cenv_ctx Gamma xi)) dvar (ty_dsubst dvar A)
    (cenv_shift s (cenv_ren xi rho)) (dcomp s delta)).
  { apply (proj2 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G1 G2)).
    refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G2 G1 G2 (fun k => comp_eq_refl _) _ (fun k => comp_eq_refl _) _ D2).
    - exact (seq_trans _ _ _ (dcomp_id_r _) (seq_sym _ _ (dcomp_id_l _))).
    - exact (seq_sym _ _ (dcomp_id_r _)). }
  rewrite ty_dsubst_id in D3; pose proof (cereg_ren xi _ (cereg_shift s _ Gr)) as G3.
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 G2 G0 G3 (fun k => comp_eq_refl _) (seq_refl _)
    (ceenv_shift_ren _ _ _) (seq_refl _) _).
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ G0 G1 G2 (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) D1)
    (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) D3)).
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
  - intros H; specialize (H F HF); unfold crel_face in H; rewrite Hs in H; exact H.
  - intros H F' HF'; unfold crel_face.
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

(** * Examples *)

(** The booleans' closure in the empty context, at any stage, is
    related to the booleans. *)
Example crel_bool_at s : crel_ty [] TBool (TBool, cenv_shift s (senv [] (fun k => k)), dcomp s dvar).
Proof. exact (crel_ty_at s [] TBool _ _ _ (W_bool _ _ (C_nil _)) (crel_ty_wf _ [] _ (W_bool _ _ (C_nil _)) I)). Qed.
