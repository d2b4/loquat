(** Closures read from syntax for C4's checker, under cofibration
    hypotheses. A type read at the environment of a context of closures
    ([syn_clo]) is related, face by face, to that type at every context
    related to the closures: on each face the closures' instances at its
    unifier read the type's instance there, since shifting the
    environment of a context of closures gives that of their instances
    ([senv_shift]) and a type substituted in its dimensions reads as the
    type at the composed stage. So the checker extends its context by a
    type it has decided well formed, and reads the type it infers for
    a term whose type is syntax, such as an [if]'s. Part (e3d3b2) of
    C4's Dec (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, from CheckerCtx.v's
    [crel_ty_wf] at each face's unifier, NbeSemDsubst.v's
    [cteq_ty_dsubst] and GluingTieLaws.v's [comp_eq_shift_reflect].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Unifiers.
From Loquat.CartesianUniverses Require Import NbeSemComplete GluingEnvModel NbeUnatOfTeq
  GluingTieLaws CheckerCtx CheckerConv CheckerCtxCof CheckerConvFaces CheckerCases.
Import ListNotations.

(** * Closures at a stage *)

(** A closure related to a type substituted in its dimensions is related
    to the type at the composed stage. *)
Lemma crel_ty_dsubst Gamma X T theta rho delta : crel_ty Gamma X (ty_dsubst theta T, rho, delta) ->
  crel_ty Gamma X (T, rho, dcomp delta theta).
Proof.
  intros (Gr & l & H); split; [exact Gr |]; exists l; intros xi.
  pose proof (cereg_cenv_ctx Gamma xi) as G0; pose proof (cereg_ren xi _ Gr) as G1.
  specialize (H xi); rewrite <- (ty_dsubst_id X) in H.
  apply (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ G0 G1)) in H.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 G1 G0 G1 (fun k => comp_eq_refl _) (dcomp_id_l _)
    (fun k => comp_eq_refl _) (seq_refl _) H).
Qed.

(** The environment of closures with regular environments is regular. *)
Lemma cereg_senv_reg D : Forall clo_reg D -> forall xi, cereg (senv D xi).
Proof.
  induction D as [| [[A rho] delta] D IH]; intros HD xi; [apply cereg_cenv_ctx |].
  apply cereg_ccons; [apply creg_reflect, cereg_ren, (Forall_inv HD) | exact (IH (Forall_inv_tail HD) _)].
Qed.

(** The environment of closures, shifted to a stage, is that of their
    instances there. *)
Lemma senv_shift s D : Forall clo_reg D ->
  forall xi, ceenv (cenv_shift s (senv D xi)) (senv (map (clo_at s) D) xi).
Proof.
  induction D as [| [[A rho] delta] D IH]; intros HD xi; cbn.
  - intros k m sigma; apply req_refl.
  - intros [| k]; cbn.
    + eapply comp_eq_trans; [apply comp_eq_shift_reflect, cereg_ren, (Forall_inv HD) |].
      apply creflect_ext; [apply ceenv_shift_ren | apply seq_refl].
    + exact (IH (Forall_inv_tail HD) _ k).
Qed.

(** * Types read at a context of closures *)

(** A type read at the environment of a context of closures. *)
Definition syn_clo (D : list clo) (T : ty) : clo := (T, senv D (fun k => k), dvar).

(** A valid type is related under [φ] to itself read at closures related
    to its context. *)
Theorem crel_ty_syn phi Gamma D T : wf_ty phi Gamma T -> crel_ctx_cof phi Gamma D ->
  crel_ty_cof phi Gamma T (syn_clo D T).
Proof.
  intros W (HL & HR & HF); unfold crel_ty_cof; rewrite Forall_forall in HF |- *; intros F HFi.
  specialize (HF F HFi); pose proof (face_solve phi F HFi) as Hf; unfold crel_ctx_face, crel_face in *.
  destruct (solve dvar F) as [theta |]; [| exact I].
  pose proof (crel_ty_dsubst _ _ _ _ _ _ (crel_ty_wf _ _ _ (wf_ty_inst _ _ _ _ W (proj1 Hf)) HF)) as H.
  exact (crel_ty_eenv _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_senv_reg _ HR _))
    (ceenv_sym _ _ (senv_shift _ _ HR _)) (seq_trans _ _ _ (dcomp_id_l _) (seq_sym _ _ (dcomp_id_r _))) H).
Qed.

Lemma ty_of_syn phi D Gamma T : ctx_of phi D Gamma -> wf_ty phi Gamma T -> ty_of phi Gamma (syn_clo D T) T.
Proof. intros (_ & HD) W; split; [exact W | exact (crel_ty_syn _ _ _ _ W HD)]. Qed.

(** * Contexts of closures extended *)

Lemma crel_ctx_cof_cons phi Gamma D A C : crel_ctx_cof phi Gamma D -> clo_reg C -> crel_ty_cof phi Gamma A C ->
  crel_ctx_cof phi (A :: Gamma) (C :: D).
Proof.
  intros (HL & HR & HF) GC HC; split; [cbn; rewrite HL; reflexivity | split; [constructor; assumption |]].
  unfold crel_ty_cof in HC; rewrite Forall_forall in HF, HC |- *; intros F HFi.
  specialize (HF F HFi); specialize (HC F HFi); unfold crel_ctx_face, crel_face in *.
  destruct (solve dvar F) as [theta |]; [| exact I].
  split; assumption.
Qed.

(** A context extended by a valid type is related to its closures
    extended by the type read at them. *)
Theorem ctx_of_cons phi D Gamma T : ctx_of phi D Gamma -> wf_ty phi Gamma T ->
  ctx_of phi (syn_clo D T :: D) (T :: Gamma).
Proof.
  intros (HG & HD) W; split; [exact (C_cons _ _ _ HG W) |].
  exact (crel_ctx_cof_cons _ _ _ _ (syn_clo D T) HD (cereg_senv_reg _ (proj1 (proj2 HD)) _)
    (crel_ty_syn _ _ _ _ W HD)).
Qed.

(** * Examples *)

(** The booleans, read at the closures of a context of one boolean, are
    related to the booleans under no hypotheses. *)
Example crel_ty_syn_bool : crel_ty_cof [] [TBool] TBool (syn_clo (ctx_clo [TBool]) TBool).
Proof.
  apply crel_ty_syn; [apply W_bool; constructor; [constructor | apply W_bool; constructor] |].
  apply crel_ctx_cof_nil, crel_ctx_bool.
Qed.
