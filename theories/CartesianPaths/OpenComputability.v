(** Computability predicates for normalization of C1b, extended from
    closed terms to open ones judged under no cofibration hypotheses: a
    term is computable at [bool] when, after every substitution of
    dimensions, it is judgmentally equal to a normal form, and at a
    path type when each of its applications, at any dimension term and
    after any substitution of dimensions, is computable at the line's
    instance. A type is computable when, after every substitution of
    dimensions, its line is, and its endpoints are computable. The
    predicates are closed under substitution of dimensions, judgmental
    equality, conversion and weakening.

    Source: Written here, following CartesianPaths_SNe's
    Computability.v (C1b-SNe), whose predicates these restate for
    C1b's judgments, and through it Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3 (pp. 5–13), as C1b's closed
    predicates (Computability.v) do. Departures from C1b's closed
    predicates are C1b-SNe's:
    - Terms are open, and the predicate at [bool] asks for a normal
      form of NormalForms.v at every stage, where the closed one asks
      for [true] or [false]: a normal form is not stable under
      substitution of dimensions, so each stage gets its own.
    - The predicates carry the typing of the term, since C1b has no
      lemma that judgmental equality presupposes typing.
    - Computability of types is new: reflection of a neutral of a path
      type needs its endpoints computable.
    The judgments are under no cofibration hypotheses, as the stages of
    C1b's fundamental lemma (Fundamental.v) are: a judgment under
    hypotheses is reached through its instances that satisfy them.

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.NormalForms, CartesianPaths.DimLaws,
    CartesianPaths.Renaming, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianPaths Require Export NormalForms DimLaws Renaming.
Import ListNotations.

(** * The predicates *)

(** [ocompn n Γ A u], for [n] the size of [A]. *)
Fixpoint ocompn (n : nat) (Gamma : list ty) (A : ty) (u : tm) : Prop :=
  match n with
  | 0 => False
  | S n =>
      match A with
      | TBool =>
          has_ty [] Gamma u TBool /\
          forall rho, exists v,
            nf_tm SBool v /\ tm_eq [] (dctx rho Gamma) (tm_dsubst rho u) v TBool
      | TPath B a0 a1 =>
          has_ty [] Gamma u (TPath B a0 a1) /\
          forall rho r,
            ocompn n (dctx rho Gamma) (ty_dsubst (dscons r rho) B)
              (papp (tm_dsubst rho u) r)
      end
  end.

Definition ocomp (Gamma : list ty) (A : ty) (u : tm) : Prop :=
  ocompn (ty_size A) Gamma A u.

(** [ocomptyn n Γ A], for [n] the size of [A]. *)
Fixpoint ocomptyn (n : nat) (Gamma : list ty) (A : ty) : Prop :=
  match n with
  | 0 => False
  | S n =>
      match A with
      | TBool => wf_ctx [] Gamma
      | TPath B a0 a1 =>
          wf_ty [] Gamma (TPath B a0 a1) /\
          (forall rho r, ocomptyn n (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
          ocomp Gamma (ty_dsubst1 d0 B) a0 /\
          ocomp Gamma (ty_dsubst1 d1 B) a1
      end
  end.

Definition ocompty (Gamma : list ty) (A : ty) : Prop := ocomptyn (ty_size A) Gamma A.

Lemma ocomp_bool Gamma u :
  ocomp Gamma TBool u <->
  has_ty [] Gamma u TBool /\
  forall rho, exists v, nf_tm SBool v /\ tm_eq [] (dctx rho Gamma) (tm_dsubst rho u) v TBool.
Proof. reflexivity. Qed.

Lemma ocomp_path Gamma B a0 a1 u :
  ocomp Gamma (TPath B a0 a1) u <->
  has_ty [] Gamma u (TPath B a0 a1) /\
  forall rho r,
    ocomp (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r).
Proof.
  unfold ocomp; cbn [ty_size ocompn].
  split; intros [Hu H]; split; auto; intros rho r; specialize (H rho r);
    now rewrite ty_size_dsubst in *.
Qed.

Lemma ocompty_bool Gamma : ocompty Gamma TBool <-> wf_ctx [] Gamma.
Proof. reflexivity. Qed.

Lemma ocompty_path Gamma B a0 a1 :
  ocompty Gamma (TPath B a0 a1) <->
  wf_ty [] Gamma (TPath B a0 a1) /\
  (forall rho r, ocompty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
  ocomp Gamma (ty_dsubst1 d0 B) a0 /\ ocomp Gamma (ty_dsubst1 d1 B) a1.
Proof.
  unfold ocompty; cbn [ty_size ocomptyn].
  split; intros (Hw & H & H0 & H1); repeat split; auto; intros rho r;
    specialize (H rho r); now rewrite ty_size_dsubst in *.
Qed.

Lemma ocomp_typed Gamma A u : ocomp Gamma A u -> has_ty [] Gamma u A.
Proof. destruct A; [now intros [H _] | now rewrite ocomp_path; intros [H _]]. Qed.

Lemma ocompty_wf Gamma A : ocompty Gamma A -> wf_ty [] Gamma A.
Proof.
  destruct A; [intros H; now apply W_bool | now rewrite ocompty_path; intros [H _]].
Qed.

(** * Substitution of dimensions *)

Theorem ocomp_dsubst sigma Gamma A u :
  ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u).
Proof.
  destruct A as [| B a0 a1].
  - intros [Hu H]; split; [exact (has_ty_dsubst sigma _ _ _ Hu) |].
    intros rho; rewrite dctx_comp, tm_dsubst_comp; apply H.
  - cbn [ty_dsubst]; rewrite !ocomp_path; intros [Hu H]; split;
      [exact (has_ty_dsubst sigma _ _ _ Hu) |].
    intros rho r; rewrite dctx_comp, tm_dsubst_comp, ty_dsubst_dup_dscons; apply H.
Qed.

Theorem ocompty_dsubst sigma Gamma A :
  ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A).
Proof.
  destruct A as [| B a0 a1].
  - apply wf_ctx_dsubst.
  - cbn [ty_dsubst]; rewrite !ocompty_path; intros (Hw & H & H0 & H1);
      repeat split.
    + exact (wf_ty_dsubst sigma _ _ Hw).
    + intros rho r; rewrite dctx_comp, ty_dsubst_dup_dscons; apply H.
    + rewrite ty_dsubst1_dup; apply ocomp_dsubst with (sigma := sigma) in H0.
      unfold ty_dsubst1 in H0; rewrite ty_dsubst_dscons_comp in H0.
      exact H0.
    + rewrite ty_dsubst1_dup; apply ocomp_dsubst with (sigma := sigma) in H1.
      unfold ty_dsubst1 in H1; rewrite ty_dsubst_dscons_comp in H1.
      exact H1.
Qed.

(** * Judgmental equality *)

(** Closure under judgmental equality, which stands for Huber's
    Expansion Lemma (Lemma 3.11, p. 13). *)
Theorem ocomp_tm_eq Gamma A u v :
  ocomp Gamma A u -> tm_eq [] Gamma u v A -> has_ty [] Gamma v A ->
  ocomp Gamma A v.
Proof.
  revert Gamma u v; induction A as [[| B a0 a1] IH] using size_ind;
    intros Gamma u v Hu Huv Hv.
  - destruct Hu as [_ Hu]; split; [exact Hv |]; intros rho.
    destruct (Hu rho) as (w & Hw & Huw); exists w; split; [exact Hw |].
    apply E_trans with (tm_dsubst rho u); [| exact Huw].
    apply E_sym; exact (tm_eq_dsubst rho _ _ _ _ Huv).
  - rewrite ocomp_path in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho r.
    apply (IH (ty_dsubst (dscons r rho) B)) with (papp (tm_dsubst rho u) r).
    + rewrite ty_size_dsubst; simpl; lia.
    + apply Hu.
    + rewrite <- ty_dsubst1_dup; eapply E_papp; [exact (tm_eq_dsubst rho _ _ _ _ Huv) |].
      apply Entailment.E_refl.
    + rewrite <- ty_dsubst1_dup; eapply T_papp; exact (has_ty_dsubst rho _ _ _ Hv).
Qed.

(** Invariance under judgmental equality of types (Huber's Lemma 3.8
    (1), p. 10), by inversion of type equality (Injectivity.v). *)
Theorem ocomp_conv Gamma A B u :
  ocomp Gamma A u -> ty_eq [] Gamma A B -> ocomp Gamma B u.
Proof.
  revert Gamma B u; induction A as [[| A a0 a1] IH] using size_ind;
    intros Gamma B u Hu HAB;
    destruct (ty_eq_inv _ _ _ _ HAB) as [Hc | Hh];
    try (exfalso; exact (consistent Hc)).
  - now destruct B.
  - destruct B as [| B b0 b1]; [destruct Hh |]; destruct Hh as (HA & _).
    rewrite ocomp_path in *; destruct Hu as [Hu' Hu]; split;
      [exact (T_conv _ _ _ _ _ Hu' HAB) |].
    intros rho r; apply (IH (ty_dsubst (dscons r rho) A)).
    + rewrite ty_size_dsubst; simpl; lia.
    + apply Hu.
    + rewrite <- (dctx_dscons_dshift r rho Gamma); exact (ty_eq_dsubst _ _ _ _ HA).
Qed.

(** * Weakening by a term variable *)

Lemma tm_eq_weaken Gamma t u A B :
  tm_eq [] Gamma t u A -> wf_ctx [] (B :: Gamma) ->
  tm_eq [] (B :: Gamma) (tm_ren S t) (tm_ren S u) (ty_ren S A).
Proof.
  intros H HB.
  exact (proj2 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.

Theorem ocomp_weaken Gamma B A u :
  wf_ctx [] (B :: Gamma) -> ocomp Gamma A u ->
  ocomp (B :: Gamma) (ty_ren S A) (tm_ren S u).
Proof.
  revert Gamma B u; induction A as [[| A a0 a1] IH] using size_ind;
    intros Gamma B u HB Hu.
  - destruct Hu as [Hu' Hu]; split; [exact (has_ty_weaken _ _ _ _ _ Hu' HB) |].
    intros rho; destruct (Hu rho) as (w & Hw & Huw).
    exists (tm_ren S w); split; [now apply nf_ren |].
    rewrite tm_dsubst_ren; simpl map.
    exact (tm_eq_weaken _ _ _ _ _ Huw (wf_ctx_dsubst rho _ HB)).
  - cbn [ty_ren]; rewrite ocomp_path in *; destruct Hu as [Hu' Hu]; split;
      [exact (has_ty_weaken _ _ _ _ _ Hu' HB) |].
    intros rho r; rewrite ty_dsubst_ren, tm_dsubst_ren; simpl map.
    apply (IH (ty_dsubst (dscons r rho) A)) with (u := papp (tm_dsubst rho u) r).
    + rewrite ty_size_dsubst; simpl; lia.
    + exact (wf_ctx_dsubst rho _ HB).
    + apply Hu.
Qed.

Theorem ocompty_weaken Gamma B A :
  wf_ctx [] (B :: Gamma) -> ocompty Gamma A -> ocompty (B :: Gamma) (ty_ren S A).
Proof.
  revert Gamma B; induction A as [[| A a0 a1] IH] using size_ind;
    intros Gamma B HB HA.
  - exact HB.
  - cbn [ty_ren]; rewrite ocompty_path in *; destruct HA as (Hw & H & H0 & H1);
      repeat split.
    + exact (wf_ty_weaken _ _ _ _ Hw HB).
    + intros rho r; rewrite ty_dsubst_ren; simpl map.
      apply (IH (ty_dsubst (dscons r rho) A)).
      * rewrite ty_size_dsubst; simpl; lia.
      * exact (wf_ctx_dsubst rho _ HB).
      * apply H.
    + rewrite <- ty_ren_dsubst1; now apply ocomp_weaken.
    + rewrite <- ty_ren_dsubst1; now apply ocomp_weaken.
Qed.
