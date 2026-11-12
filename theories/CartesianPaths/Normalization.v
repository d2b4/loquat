(** Normalization for C1b: every term and type judged under no
    cofibration hypotheses is judgmentally equal to a normal one, by
    the fundamental lemma of the computability predicates for open
    terms, at the identity, whose variables are computable by
    reflection.

    Source: Written here, following Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, §V, Theorems 41 and 42 (p. 12), for C1b, with a
    variable reflected as a neutral whose locus of instability is empty
    (Construction 39, p. 12); and CartesianPaths_SNe's Normalization.v
    (C1b-SNe), which proves the same for its fragment. Departures:
    - A judgment under cofibration hypotheses is not normalized as a
      whole, which would need a normal system over the hypotheses;
      each of its instances that satisfies them is, by the fundamental
      lemma, and NormalTrees.v builds that system from them.
    - The statement is that a judgmentally equal normal form exists, not
      Theorem 41's normalization function; uniqueness of normal forms,
      which with it would give Theorem 42's completeness and decision of
      equality, is not proved.

    System: CartesianPaths. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export OpenFundamental.
Import ListNotations.

(** * Contexts of judgments *)

Lemma judg_wf_ctx :
  (forall phi Gamma, wf_ctx phi Gamma -> wf_ctx phi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> wf_ctx phi Gamma) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> wf_ctx phi Gamma) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> wf_ctx phi Gamma) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> wf_ctx phi Gamma).
Proof. apply judg_mut; intros; auto using C_nil, C_cons. Qed.

Corollary has_ty_wf_ctx phi Gamma t A : has_ty phi Gamma t A -> wf_ctx phi Gamma.
Proof. apply judg_wf_ctx. Qed.

(** * The identity substitution is computable *)

Lemma osub_id Gamma : wf_ctx [] Gamma -> osub var Gamma Gamma.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG.
  - split; [exact HG |]; intros n A Hn; inversion Hn.
  - inversion HG as [| ? ? ? HG' HA]; subst.
    pose proof (IH HG') as Hos.
    assert (Hty : forall B, wf_ty [] Gamma B -> ocompty Gamma B).
    { intros B HB; pose proof (proj1 (proj2 fundamental_open) _ _ _ HB dvar var Gamma
        (Instances.sat_nil _) ltac:(rewrite dctx_id; exact Hos)) as H.
      now rewrite ty_dsubst_id, ty_subst_id in H. }
    split; [exact HG |]; intros n B Hn; rewrite ty_subst_id.
    apply reflect_var; [| now apply T_var].
    inversion Hn; subst; apply ocompty_weaken; auto.
    apply Hty; eapply in_ctx_wf; eassumption.
Qed.

Corollary has_ty_ocomp Gamma t A : has_ty [] Gamma t A -> ocomp Gamma A t.
Proof.
  intros H; pose proof (proj1 (proj2 (proj2 fundamental_open)) _ _ _ _ H dvar var Gamma
    (Instances.sat_nil _) ltac:(rewrite dctx_id; exact (osub_id _ (has_ty_wf_ctx _ _ _ _ H)))) as H'.
  now rewrite ty_dsubst_id, ty_subst_id, tm_dsubst_id, tm_subst_id in H'.
Qed.

Corollary wf_ty_ocompty Gamma A : wf_ty [] Gamma A -> ocompty Gamma A.
Proof.
  intros H; pose proof (proj1 (proj2 fundamental_open) _ _ _ H dvar var Gamma
    (Instances.sat_nil _) ltac:(rewrite dctx_id; exact (osub_id _ (proj1 (proj2 judg_wf_ctx) _ _ _ H))))
    as H'.
  now rewrite ty_dsubst_id, ty_subst_id in H'.
Qed.

(** * Normalization *)

Theorem normalization Gamma t A :
  has_ty [] Gamma t A -> exists v, nf_tm (shape_of A) v /\ tm_eq [] Gamma t v A.
Proof. intros H; apply reify, has_ty_ocomp, H. Qed.

Theorem normalization_ty Gamma A :
  wf_ty [] Gamma A -> exists N, nfty N /\ ty_eq [] Gamma A N.
Proof. intros H; apply reify_ty, wf_ty_ocompty, H. Qed.

(** Each instance of a judgment under cofibrations that satisfies
    them has a normal form. *)
Corollary normalization_inst phi Gamma t A rho :
  has_ty phi Gamma t A -> Instances.sat rho phi ->
  exists v, nf_tm (shape_of A) v /\
    tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) v (ty_dsubst rho A).
Proof.
  intros H Hs; rewrite <- (shape_of_dsubst rho A).
  apply normalization, (has_ty_inst _ _ _ _ _ H Hs).
Qed.

(** * Examples *)

(** A composition at [bool] from [0] to [x] under [y = 0], with tube
    [p z] there for a variable [p] of [Path bool true true], and base
    [true], has a normal form: [x] is index 0 and [y] index 1. *)
Example normalization_com_example :
  let Gamma := [TPath TBool ttrue ttrue] in
  exists v, nf_tm SBool v /\
    tm_eq [] Gamma
      (com TBool d0 (dvar 0) (ceq (dvar 1) d0) (papp (var 0) (dvar 0)) ttrue) v TBool.
Proof.
  intros Gamma.
  assert (HG : wf_ctx [] Gamma).
  { apply C_cons; [apply C_nil |].
    apply W_path; [apply W_bool, C_nil | apply T_true, C_nil | apply T_true, C_nil]. }
  apply (normalization Gamma _ (ty_dsubst1 (dvar 0) TBool)), T_com.
  - apply W_bool, wf_ctx_dshift, HG.
  - pose proof (T_papp [cshift (ceq (dvar 1) d0)] (dshift_ctx Gamma) TBool ttrue ttrue
                  (var 0) (dvar 0)) as H; apply H.
    apply T_var; [apply wf_ctx_cof_weaken; exact (wf_ctx_dshift [] Gamma HG) |
      exact (in_here [] (TPath TBool ttrue ttrue))].
  - apply T_true, HG.
  - apply (E_papp0 _ _ TBool ttrue ttrue); apply T_var; [apply wf_ctx_cof_weaken, HG |
      exact (in_here [] (TPath TBool ttrue ttrue))].
Qed.
