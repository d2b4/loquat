(** Contexts of closures under stronger hypotheses and past a fresh
    dimension, for C4's checker, which reads types as closures of the
    completeness model (decisions.md, 2026-11-07, part (e3c)) over
    contexts related to closures face by face (CheckerCtxCof.v). A stage
    that makes the hypotheses hold factors through the unifier of one of
    their solved faces (C1a's Unifiers.v), so a context related to
    closures under [φ] is related at every such stage
    (CheckerPointed.v's [crel_ctx_later]). Hence the context, and a type
    related to a closure, stay related under hypotheses that entail
    [φ], each of whose solved faces gives a stage of [φ]; the cases
    whose premises stand under stronger hypotheses, [split]'s branches
    and the comparison of terms where they agree (CheckerTmConv.v),
    check them there. Past a fresh dimension, likewise, each solved
    face of the shifted hypotheses gives a stage of [φ], and the shifted
    context is related to the closures moved along the shift; the cases
    whose premises stand at a fresh dimension, [s1ind]'s loop branch
    first, check them there. Part (e3d3c2) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after CheckerPointed.v's
    [crel_ctx_cof_pointed], with C1a's unification (Unifiers.v's
    [sat_face] and [face_solve]).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Unifiers InstanceLaws.
From Loquat.CartesianUniverses Require Import DimStability NbeRegular GluingEnvModel CheckerCtx CheckerConvFaces CheckerCtxCof
  CheckerCases CheckerPointed.
Import ListNotations.

(** * Stages that make the hypotheses hold *)

(** A context related to closures under [φ] is related to them at every
    stage that makes [φ] hold. *)
Theorem crel_ctx_cof_sat phi Gamma D sigma : wf_ctx phi Gamma -> crel_ctx_cof phi Gamma D ->
  Instances.sat sigma phi -> crel_ctx (dctx sigma Gamma) (map (clo_at sigma) D).
Proof.
  intros HG (_ & HR & HD) Hs; destruct (sat_face _ _ Hs) as (F & theta & HF & E & Ht).
  rewrite Forall_forall in HD; specialize (HD F HF); unfold crel_ctx_face in HD; rewrite E in HD.
  pose proof (face_solve phi F HF) as Hf; rewrite E in Hf.
  exact (crel_ctx_later _ _ _ _ _ HG HR (proj1 Hf) Ht HD).
Qed.

(** A type related to a closure under [φ], likewise. *)
Theorem crel_ty_cof_sat phi Gamma T C sigma : wf_ty phi Gamma T -> crel_ty_cof phi Gamma T C ->
  Instances.sat sigma phi -> crel_ty (dctx sigma Gamma) (ty_dsubst sigma T) (clo_at sigma C).
Proof.
  destruct C as [[A rho] delta]; intros W (Gr & H) Hs; destruct (sat_face _ _ Hs) as (F & theta & HF & E & Ht).
  rewrite Forall_forall in H; specialize (H F HF); unfold crel_face in H; rewrite E in H.
  pose proof (face_solve phi F HF) as Hf; rewrite E in Hf.
  exact (crel_ty_later _ _ _ _ _ _ _ Gr (wf_ty_inst _ _ _ _ W (proj1 Hf)) Ht H).
Qed.

(** * Under stronger hypotheses *)

(** A context related to closures under [φ] is related to them under
    hypotheses that entail [φ], each of whose solved faces' unifiers
    makes [φ] hold. *)
Theorem ctx_of_le psi phi D Gamma : cof_le psi phi -> ctx_of phi D Gamma -> ctx_of psi D Gamma.
Proof.
  intros Hle (HG & HD); pose proof HD as (HL & HR & _); split; [exact (proj1 judg_cof_le _ _ HG _ Hle) |].
  split; [exact HL | split; [exact HR |]]; rewrite Forall_forall; intros F HF; unfold crel_ctx_face.
  pose proof (face_solve _ F HF) as Hf; destruct (solve dvar F) as [theta |]; [| exact I].
  exact (crel_ctx_cof_sat _ _ _ _ HG HD (sat_cof_le _ _ _ Hle (proj1 Hf))).
Qed.

(** A type related to a closure, likewise. *)
Theorem ty_of_le psi phi Gamma C A : cof_le psi phi -> ty_of phi Gamma C A -> ty_of psi Gamma C A.
Proof.
  intros Hle (W & H); split; [exact (proj1 (proj2 judg_cof_le) _ _ _ W _ Hle) | split; [exact (proj1 H) |]].
  rewrite Forall_forall; intros F HF; unfold crel_face.
  pose proof (face_solve _ F HF) as Hf; destruct (solve dvar F) as [theta |]; [| exact I].
  exact (crel_ty_cof_sat _ _ _ _ _ W H (sat_cof_le _ _ _ Hle (proj1 Hf))).
Qed.

(** * Past a fresh dimension *)

(** Closures moved to one stage and then another, as moved to the
    composite. *)
Lemma crel_ctx_comp Gamma D s t : Forall clo_reg D ->
  crel_ctx Gamma (map (clo_at (dcomp t s)) D) -> crel_ctx Gamma (map (clo_at t) (map (clo_at s) D)).
Proof.
  revert D; induction Gamma as [| X Gamma IH]; intros [| [[A rho] delta] D] HR H; try contradiction; [exact I |].
  inversion HR as [| ? ? Gr HR']; destruct H as [H HC]; split; [exact (IH _ HR' H) |].
  refine (crel_ty_eenv _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ Gr)) _ (dcomp_assoc _ _ _) HC).
  exact (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Gr)).
Qed.

(** A context related to closures under [φ], shifted past a fresh
    dimension, is related under the shifted hypotheses to the closures
    moved along the shift. *)
Theorem ctx_of_dshift phi D Gamma : ctx_of phi D Gamma ->
  ctx_of (cshift_ctx phi) (map (clo_at dshift) D) (dshift_ctx Gamma).
Proof.
  intros (HG & HD); pose proof HD as (HL & HR & _); split; [exact (wf_ctx_dshift _ _ HG) |].
  split; [unfold dshift_ctx; rewrite !length_map; exact HL | split].
  - apply Forall_map; refine (Forall_impl _ _ HR); intros [[A rho] delta] Gr; exact (cereg_shift _ _ Gr).
  - rewrite Forall_forall; intros F HF; unfold crel_ctx_face.
    pose proof (face_solve _ F HF) as Hf; destruct (solve dvar F) as [theta |]; [| exact I].
    assert (Hs : Instances.sat (dcomp theta dshift) phi).
    { intros c Hc; pose proof (proj1 Hf (cshift c) (in_map _ _ _ Hc)) as H.
      unfold cshift in H; rewrite csubst_comp in H; exact H. }
    rewrite <- dctx_dshift, dctx_comp.
    exact (crel_ctx_comp _ _ _ _ HR (crel_ctx_cof_sat _ _ _ _ HG HD Hs)).
Qed.
