(** Normalization for C3: every term and type judged under no
    cofibration hypotheses is judgmentally equal to a normal one, by
    the fundamental lemma of the computability predicates for open
    terms (OpenFundamental.v), at the identity, whose variables are
    computable by reflection.

    Source: Written here, following C2's Normalization.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments; through it, following C1c's Normalization.v
    (CartesianPiSigma), and through it Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, §V, Theorems 41 and 42 (p. 12). Departures, as in C1c:
    a judgment under cofibration hypotheses is normalized at each of its
    instances that satisfies them, and NormalTrees.v builds a normal
    system from those; the statement is that a judgmentally equal normal
    form exists, not Theorem 41's normalization function, and uniqueness
    of normal forms, which with it would give Theorem 42's completeness,
    is not proved. A normal type's shape is below its type's
    (ReflectionTypes.v), not equal to it, since a Glue type whose
    cofibration holds equals its partial type.

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenFundamental Restriction.
Import ListNotations.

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
    inversion Hn as [? ? | ? ? A' ? Hn']; subst;
      apply (ocompty_ren _ _ _ _ (ren_ok_shift _ _) HG), Hty; [exact HA |].
    exact (in_ctx_wf _ _ _ _ HG' Hn').
Qed.

Corollary has_ty_ocomp Gamma t A :
  has_ty [] Gamma t A -> ocompty Gamma A /\ ocomp Gamma A t.
Proof.
  intros H; pose proof (proj1 (proj2 (proj2 fundamental_open)) _ _ _ _ H dvar var Gamma
    (Instances.sat_nil _) ltac:(rewrite dctx_id; exact (osub_id _ (has_ty_wf_ctx _ _ _ _ H)))) as H'.
  now rewrite ty_dsubst_id, ty_subst_id, tm_dsubst_id, tm_subst_id in H'.
Qed.

Corollary wf_ty_ocompty Gamma A : wf_ty [] Gamma A -> ocompty Gamma A.
Proof.
  intros H; pose proof (proj1 (proj2 fundamental_open) _ _ _ H dvar var Gamma
    (Instances.sat_nil _) ltac:(rewrite dctx_id; exact (osub_id _ (wf_ty_wf_ctx _ _ _ H)))) as H'.
  now rewrite ty_dsubst_id, ty_subst_id in H'.
Qed.

(** * Normalization *)

Theorem normalization Gamma t A :
  has_ty [] Gamma t A -> exists v, nf_tm (shape_of A) v /\ tm_eq [] Gamma t v A.
Proof. intros H; destruct (has_ty_ocomp _ _ _ H) as [HA Ht]; exact (reify _ _ _ HA Ht). Qed.

Theorem normalization_ty Gamma A :
  wf_ty [] Gamma A -> exists N, nfty N /\ ty_eq [] Gamma A N.
Proof.
  intros H; destruct (reify_ty _ _ (wf_ty_ocompty _ _ H)) as (N & HN & _ & HAN).
  now exists N.
Qed.

(** Each instance of a judgment under cofibrations that satisfies
    them has a normal form, of the shape of the type's instance. *)
Corollary normalization_inst phi Gamma t A rho :
  has_ty phi Gamma t A -> Instances.sat rho phi ->
  exists v, nf_tm (shape_dsubst rho (shape_of A)) v /\
    tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) v (ty_dsubst rho A).
Proof.
  intros H Hs; rewrite <- shape_of_dsubst.
  apply normalization, (has_ty_inst _ _ _ _ _ H Hs).
Qed.

(** * Examples *)

(** The application of the identity of [bool] to a variable of type
    [bool] has a normal form. *)
Example normalization_app_example :
  exists v, nf_tm SBool v /\ tm_eq [] [TBool] (app (lam (var 0)) (var 0)) v TBool.
Proof.
  assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
  apply (normalization _ _ (ty_subst1 (var 0) TBool)).
  apply (T_app _ _ TBool); [| apply T_var; [exact HG | exact (in_here [] TBool)]].
  apply T_lam; [apply W_bool, HG |].
  apply T_var; [apply C_cons; [exact HG | apply W_bool, HG] | exact (in_here _ TBool)].
Qed.
