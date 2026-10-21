(** Computability predicates for normalization of C1c, for open terms
    judged under no cofibration hypotheses: a term is computable at
    [bool] when, after every substitution of dimensions, it is
    judgmentally equal to a normal form; at a Π type when, after every
    substitution of dimensions and every typed renaming into a larger
    context, its application to a computable argument is computable; at
    a Σ type when, after every substitution of dimensions, its
    projections are computable; and at a path type when each of its
    applications, at any dimension term and after any substitution of
    dimensions, is computable at the line's instance. Computability of
    types is in OpenTypes.v, closure under substitution of dimensions
    and renaming in OpenStability.v.

    Source: Written here, following C1b's OpenComputability.v
    (CartesianPaths), whose predicates at [bool] and path types these
    restate for C1c's judgments, and through it Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3 (pp. 5–13), whose
    predicates at Π and Σ (Case Pi-C and Case Si-C, p. 7) these
    follow; Huber's terms are closed. Departures from C1b's and
    Huber's:
    - At Π the predicate quantifies over typed renamings into any
      well-formed context as well as substitutions of dimensions, as
      Huber's quantifies over all substitutions [J → I]: the argument
      lives in the larger context, so closure under renaming is
      immediate there and not by induction.
    - At Σ the predicate quantifies over substitutions of dimensions,
      as at the other types, where Huber's asks only for the
      projections at the stage itself.
    - The predicates are by recursion on a fuel bounded below by the
      size of the type, since the instances of a family are not
      subterms of it; any fuel at least the size gives the same
      predicate ([ocompn_fuel]).

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.NormalForms,
    CartesianPiSigma.Injectivity, Stdlib.

    License: MIT. *)
From Stdlib Require Import List Arith Lia.
From Loquat.CartesianPiSigma Require Export NormalForms Injectivity.
Import ListNotations.

Lemma ty_size_ren xi A : ty_size (ty_ren xi A) = ty_size A.
Proof. revert xi; induction A; intros xi; simpl; auto. Qed.

(** A renaming after a substitution of dimensions after a renaming. *)
Lemma ty_ren_dsubst_ren xi zeta rho A :
  ty_ren xi (ty_dsubst rho (ty_ren zeta A))
  = ty_ren (fun n => xi (zeta n)) (ty_dsubst rho A).
Proof. rewrite ty_dsubst_ren; apply ty_ren_comp. Qed.

Lemma ty_ren_dsubst_ren_up xi zeta rho A :
  ty_ren (up_ren xi) (ty_dsubst rho (ty_ren (up_ren zeta) A))
  = ty_ren (up_ren (fun n => xi (zeta n))) (ty_dsubst rho A).
Proof. rewrite ty_ren_dsubst_ren; apply ty_ren_ext, up_ren_comp. Qed.

(** * The predicates *)

(** [ocompn n Γ A u], for [n] at least the size of [A]. *)
Fixpoint ocompn (n : nat) (Gamma : list ty) (A : ty) (u : tm) : Prop :=
  match n with
  | 0 => False
  | S n =>
      has_ty [] Gamma u A /\
      match A with
      | TBool =>
          forall rho, exists v,
            nf_tm SBool v /\ tm_eq [] (dctx rho Gamma) (tm_dsubst rho u) v TBool
      | TPi A B =>
          forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
          forall a, ocompn n Delta (ty_ren xi (ty_dsubst rho A)) a ->
          ocompn n Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
            (app (tm_ren xi (tm_dsubst rho u)) a)
      | TSigma A B =>
          forall rho,
          ocompn n (dctx rho Gamma) (ty_dsubst rho A) (fst (tm_dsubst rho u)) /\
          ocompn n (dctx rho Gamma)
            (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
            (snd (tm_dsubst rho u))
      | TPath B a0 a1 =>
          forall rho r,
          ocompn n (dctx rho Gamma) (ty_dsubst (dscons r rho) B)
            (papp (tm_dsubst rho u) r)
      end
  end.

Ltac size_tac :=
  repeat rewrite ?ty_size_ren, ?ty_size_dsubst, ?ty_size_subst1 in *;
  cbn [ty_size] in *; lia.

Lemma ocompn_fuel n m Gamma A u :
  ty_size A <= n -> ty_size A <= m -> ocompn n Gamma A u <-> ocompn m Gamma A u.
Proof.
  revert m Gamma A u; induction n as [|n IH]; intros m Gamma A u Hn Hm;
    [pose proof (ty_size_pos A); lia |].
  destruct m as [|m]; [pose proof (ty_size_pos A); lia |].
  cbn [ocompn]; destruct A as [| A B | A B | B a0 a1]; cbn [ty_size] in Hn, Hm.
  - reflexivity.
  - split; intros [Hu H]; split; try exact Hu; intros rho xi Delta Hxi HD a Ha.
    + refine (proj1 (IH m _ _ _ _ _) (H _ _ _ Hxi HD _ (proj2 (IH m _ _ _ _ _) Ha)));
        size_tac.
    + refine (proj2 (IH m _ _ _ _ _) (H _ _ _ Hxi HD _ (proj1 (IH m _ _ _ _ _) Ha)));
        size_tac.
  - split; intros [Hu H]; split; try exact Hu; intros rho;
      destruct (H rho) as [H1 H2]; split.
    + refine (proj1 (IH m _ _ _ _ _) H1); size_tac.
    + refine (proj1 (IH m _ _ _ _ _) H2); size_tac.
    + refine (proj2 (IH m _ _ _ _ _) H1); size_tac.
    + refine (proj2 (IH m _ _ _ _ _) H2); size_tac.
  - split; intros [Hu H]; split; try exact Hu; intros rho r.
    + refine (proj1 (IH m _ _ _ _ _) (H rho r)); size_tac.
    + refine (proj2 (IH m _ _ _ _ _) (H rho r)); size_tac.
Qed.

Definition ocomp (Gamma : list ty) (A : ty) (u : tm) : Prop :=
  ocompn (ty_size A) Gamma A u.

Lemma ocomp_fuel n Gamma A u :
  ty_size A <= n -> ocompn n Gamma A u <-> ocomp Gamma A u.
Proof. intros H; apply ocompn_fuel; [exact H | lia]. Qed.

Lemma ocomp_bool Gamma u :
  ocomp Gamma TBool u <->
  has_ty [] Gamma u TBool /\
  forall rho, exists v,
    nf_tm SBool v /\ tm_eq [] (dctx rho Gamma) (tm_dsubst rho u) v TBool.
Proof. reflexivity. Qed.

Lemma ocomp_pi Gamma A B u :
  ocomp Gamma (TPi A B) u <->
  has_ty [] Gamma u (TPi A B) /\
  forall rho xi Delta, ren_ok xi (dctx rho Gamma) Delta -> wf_ctx [] Delta ->
  forall a, ocomp Delta (ty_ren xi (ty_dsubst rho A)) a ->
  ocomp Delta (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
    (app (tm_ren xi (tm_dsubst rho u)) a).
Proof.
  unfold ocomp at 1; cbn [ty_size ocompn].
  split; intros [Hu H]; split; try exact Hu; intros rho xi Delta Hxi HD a Ha.
  - refine (proj1 (ocomp_fuel _ _ _ _ _) (H _ _ _ Hxi HD _ (proj2 (ocomp_fuel _ _ _ _ _) Ha)));
      size_tac.
  - refine (proj2 (ocomp_fuel _ _ _ _ _) (H _ _ _ Hxi HD _ (proj1 (ocomp_fuel _ _ _ _ _) Ha)));
      size_tac.
Qed.

Lemma ocomp_sigma Gamma A B u :
  ocomp Gamma (TSigma A B) u <->
  has_ty [] Gamma u (TSigma A B) /\
  forall rho,
  ocomp (dctx rho Gamma) (ty_dsubst rho A) (fst (tm_dsubst rho u)) /\
  ocomp (dctx rho Gamma) (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
    (snd (tm_dsubst rho u)).
Proof.
  unfold ocomp at 1; cbn [ty_size ocompn].
  split; intros [Hu H]; split; try exact Hu; intros rho;
    destruct (H rho) as [H1 H2]; split.
  - refine (proj1 (ocomp_fuel _ _ _ _ _) H1); size_tac.
  - refine (proj1 (ocomp_fuel _ _ _ _ _) H2); size_tac.
  - refine (proj2 (ocomp_fuel _ _ _ _ _) H1); size_tac.
  - refine (proj2 (ocomp_fuel _ _ _ _ _) H2); size_tac.
Qed.

Lemma ocomp_path Gamma B a0 a1 u :
  ocomp Gamma (TPath B a0 a1) u <->
  has_ty [] Gamma u (TPath B a0 a1) /\
  forall rho r,
    ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r).
Proof.
  unfold ocomp at 1; cbn [ty_size ocompn].
  split; intros [Hu H]; split; try exact Hu; intros rho r.
  - refine (proj1 (ocomp_fuel _ _ _ _ _) (H rho r)); size_tac.
  - refine (proj2 (ocomp_fuel _ _ _ _ _) (H rho r)); size_tac.
Qed.

Lemma ocomp_typed Gamma A u : ocomp Gamma A u -> has_ty [] Gamma u A.
Proof.
  unfold ocomp; destruct (ty_size A) eqn:E; [pose proof (ty_size_pos A); lia |].
  now intros [H _].
Qed.

(** * The predicates at the stage itself *)

Lemma ocomp_bool_nf Gamma u :
  ocomp Gamma TBool u -> exists v, nf_tm SBool v /\ tm_eq [] Gamma u v TBool.
Proof.
  intros [_ H]; destruct (H dvar) as (v & Hv & Huv).
  rewrite dctx_id, tm_dsubst_id in Huv; now exists v.
Qed.

Lemma ocomp_app Gamma Delta A B u xi a :
  ocomp Gamma (TPi A B) u -> ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  ocomp Delta (ty_ren xi A) a ->
  ocomp Delta (ty_subst1 a (ty_ren (up_ren xi) B)) (app (tm_ren xi u) a).
Proof.
  rewrite ocomp_pi; intros [_ H] Hxi HD Ha; specialize (H dvar xi Delta).
  rewrite dctx_id, !ty_dsubst_id, tm_dsubst_id in H; exact (H Hxi HD a Ha).
Qed.

Lemma ocomp_proj Gamma A B u :
  ocomp Gamma (TSigma A B) u ->
  ocomp Gamma A (fst u) /\ ocomp Gamma (ty_subst1 (fst u) B) (snd u).
Proof.
  rewrite ocomp_sigma; intros [_ H]; specialize (H dvar).
  rewrite dctx_id, !ty_dsubst_id, tm_dsubst_id in H; exact H.
Qed.

(** * Examples *)

Example ocomp_true : ocomp [] TBool ttrue.
Proof.
  apply ocomp_bool; split; [repeat constructor |].
  intros rho; exists ttrue; split; [constructor | repeat constructor].
Qed.
