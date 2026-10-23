(** Presupposition for C4-SNe: a judgment's context, types and terms
    are well formed. A well-typed term has a well-formed type, the
    sides of a type equality are well-formed types, and the sides of a
    term equality are well typed. No inversion of type equality is
    needed: [E_path_beta] takes the typing of the body, as C4's does,
    and a code of a path type is inverted at any type, since its
    premises do not mention the type. Also: the line of a path type at
    a dimension term, and the context of every judgment.

    Source: Written here, following CartesianUniverses.Presupposition
    (C4) for the fragment.

    System: CartesianUniverses_SNe. Layer: metatheory.
    Dependencies: CartesianUniverses_SNe.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export Stability.
Import ListNotations.

(** * Contexts *)

Lemma judg_wf_ctx :
  (forall Gamma, wf_ctx Gamma -> wf_ctx Gamma) /\
  (forall Gamma A, wf_ty Gamma A -> wf_ctx Gamma) /\
  (forall Gamma t A, has_ty Gamma t A -> wf_ctx Gamma) /\
  (forall Gamma A B, ty_eq Gamma A B -> wf_ctx Gamma) /\
  (forall Gamma t u A, tm_eq Gamma t u A -> wf_ctx Gamma).
Proof. apply judg_mut; intros; auto using C_nil, C_cons. Qed.

Lemma in_ctx_wf Gamma n A : wf_ctx Gamma -> in_ctx Gamma n A -> wf_ty Gamma A.
Proof.
  intros HG H; revert HG; induction H as [Gamma A | Gamma A B n H IH]; intros HG;
    inversion HG; subst; apply wf_ty_weaken; auto.
Qed.

(** * A line at a dimension term *)

Lemma wf_ty_line r Gamma A : wf_ty (dshift_ctx Gamma) A -> wf_ty Gamma (ty_dsubst1 r A).
Proof.
  intros H; pose proof (wf_ty_dsubst (dscons r dvar) _ _ H) as H'.
  now rewrite dctx_dscons_dshift, dctx_id in H'.
Qed.

Lemma has_ty_line_at r Gamma t A :
  has_ty (dshift_ctx Gamma) t A -> has_ty Gamma (tm_dsubst1 r t) (ty_dsubst1 r A).
Proof.
  intros H; pose proof (has_ty_dsubst (dscons r dvar) _ _ _ H) as H'.
  now rewrite dctx_dscons_dshift, dctx_id in H'.
Qed.

Lemma ty_eq_line r Gamma A B :
  ty_eq (dshift_ctx Gamma) A B -> ty_eq Gamma (ty_dsubst1 r A) (ty_dsubst1 r B).
Proof.
  intros H; pose proof (ty_eq_dsubst (dscons r dvar) _ _ _ H) as H'.
  now rewrite dctx_dscons_dshift, dctx_id in H'.
Qed.

Lemma tm_eq_line_at r Gamma t u A :
  tm_eq (dshift_ctx Gamma) t u A ->
  tm_eq Gamma (tm_dsubst1 r t) (tm_dsubst1 r u) (ty_dsubst1 r A).
Proof.
  intros H; pose proof (tm_eq_dsubst (dscons r dvar) _ _ _ _ H) as H'.
  now rewrite dctx_dscons_dshift, dctx_id in H'.
Qed.

(** The application of a term of a path type to the fresh dimension, in
    the context weakened by a dimension. *)
Lemma line_shift B : ty_dsubst1 (dvar 0) (ty_dsubst (dup dshift) B) = B.
Proof. now rewrite ty_dsubst1_dup, ty_dsubst_dscons_shift. Qed.

Lemma has_ty_line Gamma t B b0 b1 :
  has_ty Gamma t (TPath B b0 b1) ->
  has_ty (dshift_ctx Gamma) (papp (tm_dshift t) (dvar 0)) B.
Proof.
  intros H; rewrite <- (line_shift B).
  exact (T_papp _ _ _ _ _ _ (has_ty_dsubst dshift _ _ _ H)).
Qed.

(** * Inversion *)

Lemma wf_path_inv Gamma A a0 a1 :
  wf_ty Gamma (TPath A a0 a1) ->
  wf_ty (dshift_ctx Gamma) A /\ has_ty Gamma a0 (ty_dsubst1 d0 A) /\
  has_ty Gamma a1 (ty_dsubst1 d1 A).
Proof. intros H; inversion H; subst; auto. Qed.

(** A code of a path type, at any type. *)
Lemma cpath_inv Gamma a a0 a1 B :
  has_ty Gamma (cpath a a0 a1) B ->
  has_ty (dshift_ctx Gamma) a (TU 0) /\ has_ty Gamma a0 (TEl (tm_dsubst1 d0 a)) /\
  has_ty Gamma a1 (TEl (tm_dsubst1 d1 a)).
Proof.
  intros H; remember (cpath a a0 a1) as t eqn:Et; induction H; try discriminate; auto.
  injection Et as -> -> ->; auto.
Qed.

(** * Presupposition *)

Theorem presup :
  (forall Gamma, wf_ctx Gamma -> True) /\
  (forall Gamma A, wf_ty Gamma A -> True) /\
  (forall Gamma t A, has_ty Gamma t A -> wf_ty Gamma A) /\
  (forall Gamma A B, ty_eq Gamma A B -> wf_ty Gamma A /\ wf_ty Gamma B) /\
  (forall Gamma t u A, tm_eq Gamma t u A -> has_ty Gamma t A /\ has_ty Gamma u A).
Proof.
  apply judg_mut; intros; try exact I.
  - (* T_var *) eapply in_ctx_wf; eassumption.
  - (* T_true *) now apply W_bool.
  - (* T_false *) now apply W_bool.
  - (* T_if *) assumption.
  - (* T_plam *) apply W_path; [assumption | apply H0 | apply H1].
  - (* T_papp *) apply wf_ty_line, (wf_path_inv _ _ _ _ H).
  - (* T_cbool *) now apply W_U.
  - (* T_cpath *) apply W_U, (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ h0).
  - (* T_conv *) apply H0.
  - (* TE_refl *) auto.
  - (* TE_sym *) tauto.
  - (* TE_trans *) tauto.
  - (* TE_path *)
    split; apply W_path; try apply H; try apply H0; try apply H1.
    + eapply T_conv; [apply H0 | apply ty_eq_line, t].
    + eapply T_conv; [apply H1 | apply ty_eq_line, t].
  - (* TE_El *) split; apply W_El, H.
  - (* TE_El_bool *) split; [apply W_El, T_cbool | apply W_bool]; assumption.
  - (* TE_El_path *)
    split; [apply W_El, T_cpath; assumption | apply W_path; [now apply W_El | assumption ..]].
  - (* E_refl *) auto.
  - (* E_sym *) tauto.
  - (* E_trans *) tauto.
  - (* E_conv *) split; eapply T_conv; try apply H; eassumption.
  - (* E_if *)
    split; [apply T_if; [apply H | apply H0 | apply H1 | apply H2] |].
    eapply T_conv; [apply T_if; [apply H | apply H0 | ..] | apply TE_sym, t];
      (eapply T_conv; [apply H1 || apply H2 | exact t]).
  - (* E_plam *)
    split; apply T_plam; try apply H; try assumption.
    + eapply E_trans; [apply E_sym, tm_eq_line_at, t0 | exact t1].
    + eapply E_trans; [apply E_sym, tm_eq_line_at, t0 | exact t2].
  - (* E_papp *) split; eapply T_papp; apply H.
  - (* E_cpath *)
    split; apply T_cpath; try apply H; try apply H0; try apply H1.
    + eapply T_conv; [apply H0 | apply TE_El, (tm_eq_line_at _ _ _ _ (TU 0) t)].
    + eapply T_conv; [apply H1 | apply TE_El, (tm_eq_line_at _ _ _ _ (TU 0) t)].
  - (* E_if_true *)
    split; [apply T_if; [assumption | apply T_true | assumption ..] | assumption].
    apply (proj1 (proj2 judg_wf_ctx) _ _ w).
  - (* E_if_false *)
    split; [apply T_if; [assumption | apply T_false | assumption ..] | assumption].
    apply (proj1 (proj2 judg_wf_ctx) _ _ w).
  - (* E_path_beta *) split; [eapply T_papp; eassumption | apply has_ty_line_at; assumption].
  - (* E_path_eta *)
    split; [assumption |].
    destruct (wf_path_inv _ _ _ _ H) as (_ & H0 & H1).
    apply T_plam; [exact (has_ty_line _ _ _ _ _ h) | ..];
      cbn [tm_dsubst1 tm_dsubst dsubst dscons]; fold (tm_dsubst1 d0 (tm_dshift t));
      fold (tm_dsubst1 d1 (tm_dshift t)); rewrite tm_dsubst1_shift;
      [eapply E_papp0 | eapply E_papp1]; exact h.
  - (* E_papp0 *) split; [eapply T_papp; eassumption | apply (wf_path_inv _ _ _ _ H)].
  - (* E_papp1 *) split; [eapply T_papp; eassumption | apply (wf_path_inv _ _ _ _ H)].
Qed.

Corollary has_ty_wf Gamma t A : has_ty Gamma t A -> wf_ty Gamma A.
Proof. apply presup. Qed.

Corollary ty_eq_wf Gamma A B : ty_eq Gamma A B -> wf_ty Gamma A /\ wf_ty Gamma B.
Proof. apply presup. Qed.

Corollary tm_eq_typed Gamma t u A :
  tm_eq Gamma t u A -> has_ty Gamma t A /\ has_ty Gamma u A.
Proof. apply presup. Qed.
