(** Completeness of C4-SNe's normalization function: judgmentally
    equal terms have the same normal form, and so do judgmentally equal
    types, by the fundamental lemma of the model of Model.v and the
    environment of reflected variables; and, as corollaries, [bool],
    path types and the universe are distinct type formers, and the
    codes of [bool] and of path types distinct codes.

    Source: Written here, following CartesianPaths_SNe.Completeness
    (C1b-SNe), which follows Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, Theorem
    6.8 (completeness), from the fundamental lemma of Fundamental.v.
    The distinctness of type formers is the part of their injectivity
    that the model gives without soundness.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.Fundamental.

    License: MIT. *)

From Loquat.CartesianUniverses_SNe Require Export Fundamental.

(** * The environment of a context *)

Lemma env_good Gamma : wf_ctx Gamma -> forall xi, good Gamma (env Gamma xi) dvar.
Proof.
  induction 1 as [| Gamma A HG IH HA]; intros xi; split; try apply env_ext.
  - intros n A Hin; inversion Hin.
  - intros n B Hin sigma; inversion Hin as [? ? | ? ? ? m Hm]; subst;
      eapply rtyped_rteq';
      [| apply rteq_sym, (evalty_ren _ S _ dvar (env_ext _ _)), seq_refl
       | | apply rteq_sym, (evalty_ren _ S _ dvar (env_ext _ _)), seq_refl].
    + apply rreflect_typed', (wf_ty_wf _ _ _ _ HA (IH _)).
    + apply (proj2 (IH (fun n => xi (S n))) _ _ Hm).
Qed.

Lemma judg_wf_ctx :
  (forall Gamma, wf_ctx Gamma -> wf_ctx Gamma) /\
  (forall Gamma A, wf_ty Gamma A -> wf_ctx Gamma) /\
  (forall Gamma t A, has_ty Gamma t A -> wf_ctx Gamma) /\
  (forall Gamma A B, ty_eq Gamma A B -> wf_ctx Gamma) /\
  (forall Gamma t u A, tm_eq Gamma t u A -> wf_ctx Gamma).
Proof. apply judg_mut; intros; auto using C_nil, C_cons. Qed.

(** * Completeness *)

Lemma tm_eq_model Gamma t u A :
  tm_eq Gamma t u A ->
  forall sigma, req (eval t (env Gamma (fun n => n)) dvar sigma)
                  (eval u (env Gamma (fun n => n)) dvar sigma).
Proof.
  intros H; apply (proj2 (proj2 (proj2 (proj2 fundamental_model))) _ _ _ _ H),
    env_good, (proj2 (proj2 (proj2 (proj2 judg_wf_ctx))) _ _ _ _ H).
Qed.

Lemma ty_eq_model Gamma A B :
  ty_eq Gamma A B ->
  forall sigma, rteq (evalty A (env Gamma (fun n => n)) dvar sigma)
                  (evalty B (env Gamma (fun n => n)) dvar sigma).
Proof.
  intros H; apply (proj1 (proj2 (proj2 (proj2 fundamental_model))) _ _ _ H),
    env_good, (proj1 (proj2 (proj2 (proj2 judg_wf_ctx))) _ _ _ H).
Qed.

Theorem completeness Gamma t u A : tm_eq Gamma t u A -> norm Gamma A t = norm Gamma A u.
Proof.
  intros H; pose proof (tm_eq_model _ _ _ _ H) as E; unfold norm, fuel.
  rewrite (vdepth_req _ _ (E dvar)); apply readback_ext; [intros; apply rteq_refl | exact E].
Qed.

Theorem completeness_ty Gamma A B : ty_eq Gamma A B -> normty Gamma A = normty Gamma B.
Proof.
  intros H; pose proof (ty_eq_model _ _ _ H) as E; unfold normty, tfuel.
  rewrite (rdepth_rteq _ _ (E dvar)); apply readback_ty_ext, E.
Qed.

(** * Distinct type formers and codes *)

(** Types with different heads among [bool], path types and the
    universe are never equal, and nor are the codes of [bool] and of a
    path type: their values differ at the identity stage. No inversion
    of type equality is used, so these hold although a decoding [TEl a]
    may equal a type of any head (Examples.v). *)
Theorem ty_eq_bool_path Gamma A a0 a1 : ~ ty_eq Gamma TBool (TPath A a0 a1).
Proof. intros H; exact (ty_eq_model _ _ _ H dvar). Qed.

Theorem ty_eq_bool_U Gamma : ~ ty_eq Gamma TBool (TU 0).
Proof. intros H; exact (ty_eq_model _ _ _ H dvar). Qed.

Theorem ty_eq_path_U Gamma A a0 a1 : ~ ty_eq Gamma (TPath A a0 a1) (TU 0).
Proof. intros H; exact (ty_eq_model _ _ _ H dvar). Qed.

Theorem tm_eq_cbool_cpath Gamma a a0 a1 : ~ tm_eq Gamma (cbool 0) (cpath a a0 a1) (TU 0).
Proof. intros H; exact (tm_eq_model _ _ _ _ H dvar). Qed.
