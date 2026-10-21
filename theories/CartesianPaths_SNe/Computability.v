(** Computability predicates for normalization of C1b-SNe, after
    Huber, extended from closed terms to open ones: a term is
    computable at [bool] when, after every substitution of dimensions,
    it is judgmentally equal to a normal form, and at a path type when
    each of its applications, at any dimension term and after any
    substitution of dimensions, is computable at the line's instance. A
    type is computable when, after every substitution of dimensions,
    its line is, and its endpoints are computable. The predicates are
    closed under substitution of dimensions, judgmental equality and
    weakening.

    Source: Written here, following CartesianPaths.Computability (C1b),
    which follows Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, §3 (pp. 5–13). Departures from C1b's predicates:
    - Terms are open, in a context of the fragment, and the predicate
      at [bool] asks for a normal form of NormalForms.v at every stage,
      where C1b's asks for [true] or [false]: a normal form is not
      stable under substitution of dimensions ([p x] is one, [p 0] is
      not), so each stage gets its own.
    - The predicates carry the typing of the term, since the fragment
      has no lemma that judgmental equality presupposes typing.
    - Computability of types is new: reflection of a variable of a
      path type needs its endpoints computable.

    System: CartesianPaths_SNe. Layer: semantic metatheory.
    Dependencies: CartesianPaths_SNe.Inversion, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianPaths_SNe Require Export Inversion.
Import ListNotations.

(** * The predicates *)

(** [compn n Γ A u], for [n] the size of [A]. *)
Fixpoint compn (n : nat) (Gamma : list ty) (A : ty) (u : tm) : Prop :=
  match n with
  | 0 => False
  | S n =>
      match A with
      | TBool =>
          has_ty Gamma u TBool /\
          forall rho, exists v,
            nf SBool v /\ tm_eq (dctx rho Gamma) (tm_dsubst rho u) v TBool
      | TPath B a0 a1 =>
          has_ty Gamma u (TPath B a0 a1) /\
          forall rho r,
            compn n (dctx rho Gamma) (ty_dsubst (dscons r rho) B)
              (papp (tm_dsubst rho u) r)
      end
  end.

Definition computable (Gamma : list ty) (A : ty) (u : tm) : Prop :=
  compn (ty_size A) Gamma A u.

(** [comptyn n Γ A], for [n] the size of [A]. *)
Fixpoint comptyn (n : nat) (Gamma : list ty) (A : ty) : Prop :=
  match n with
  | 0 => False
  | S n =>
      match A with
      | TBool => wf_ctx Gamma
      | TPath B a0 a1 =>
          wf_ty Gamma (TPath B a0 a1) /\
          (forall rho r, comptyn n (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
          computable Gamma (ty_dsubst1 d0 B) a0 /\
          computable Gamma (ty_dsubst1 d1 B) a1
      end
  end.

Definition compty (Gamma : list ty) (A : ty) : Prop := comptyn (ty_size A) Gamma A.

Lemma computable_bool Gamma u :
  computable Gamma TBool u <->
  has_ty Gamma u TBool /\
  forall rho, exists v, nf SBool v /\ tm_eq (dctx rho Gamma) (tm_dsubst rho u) v TBool.
Proof. reflexivity. Qed.

Lemma computable_path Gamma B a0 a1 u :
  computable Gamma (TPath B a0 a1) u <->
  has_ty Gamma u (TPath B a0 a1) /\
  forall rho r,
    computable (dctx rho Gamma) (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r).
Proof.
  unfold computable; cbn [ty_size compn].
  split; intros [Hu H]; split; auto; intros rho r; specialize (H rho r);
    now rewrite ty_size_dsubst in *.
Qed.

Lemma compty_bool Gamma : compty Gamma TBool <-> wf_ctx Gamma.
Proof. reflexivity. Qed.

Lemma compty_path Gamma B a0 a1 :
  compty Gamma (TPath B a0 a1) <->
  wf_ty Gamma (TPath B a0 a1) /\
  (forall rho r, compty (dctx rho Gamma) (ty_dsubst (dscons r rho) B)) /\
  computable Gamma (ty_dsubst1 d0 B) a0 /\ computable Gamma (ty_dsubst1 d1 B) a1.
Proof.
  unfold compty; cbn [ty_size comptyn].
  split; intros (Hw & H & H0 & H1); repeat split; auto; intros rho r;
    specialize (H rho r); now rewrite ty_size_dsubst in *.
Qed.

Lemma computable_typed Gamma A u : computable Gamma A u -> has_ty Gamma u A.
Proof. destruct A; [now intros [H _] | now rewrite computable_path; intros [H _]]. Qed.

Lemma compty_wf Gamma A : compty Gamma A -> wf_ty Gamma A.
Proof.
  destruct A; [intros H; now apply W_bool | now rewrite compty_path; intros [H _]].
Qed.

(** * Substitution of dimensions *)

Theorem computable_dsubst sigma Gamma A u :
  computable Gamma A u ->
  computable (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u).
Proof.
  destruct A as [| B a0 a1].
  - intros [Hu H]; split; [exact (has_ty_dsubst sigma _ _ _ Hu) |].
    intros rho; rewrite dctx_comp, tm_dsubst_comp; apply H.
  - cbn [ty_dsubst]; rewrite !computable_path; intros [Hu H]; split;
      [exact (has_ty_dsubst sigma _ _ _ Hu) |].
    intros rho r; rewrite dctx_comp, tm_dsubst_comp, ty_dsubst_dup_dscons; apply H.
Qed.

Theorem compty_dsubst sigma Gamma A :
  compty Gamma A -> compty (dctx sigma Gamma) (ty_dsubst sigma A).
Proof.
  destruct A as [| B a0 a1].
  - apply wf_ctx_dsubst.
  - cbn [ty_dsubst]; rewrite !compty_path; intros (Hw & H & H0 & H1);
      repeat split.
    + exact (wf_ty_dsubst sigma _ _ Hw).
    + intros rho r; rewrite dctx_comp, ty_dsubst_dup_dscons; apply H.
    + rewrite ty_dsubst1_dup; apply computable_dsubst with (sigma := sigma) in H0.
      unfold ty_dsubst1 in H0; rewrite ty_dsubst_dscons_comp in H0.
      exact H0.
    + rewrite ty_dsubst1_dup; apply computable_dsubst with (sigma := sigma) in H1.
      unfold ty_dsubst1 in H1; rewrite ty_dsubst_dscons_comp in H1.
      exact H1.
Qed.

(** * Judgmental equality *)

(** Closure under judgmental equality, which stands for Huber's
    Expansion Lemma (Lemma 3.11, p. 13). *)
Theorem computable_tm_eq Gamma A u v :
  computable Gamma A u -> tm_eq Gamma u v A -> has_ty Gamma v A ->
  computable Gamma A v.
Proof.
  revert Gamma u v; induction A as [[| B a0 a1] IH] using size_ind;
    intros Gamma u v Hu Huv Hv.
  - destruct Hu as [_ Hu]; split; [exact Hv |]; intros rho.
    destruct (Hu rho) as (w & Hw & Huw); exists w; split; [exact Hw |].
    apply E_trans with (tm_dsubst rho u); [| exact Huw].
    apply E_sym; exact (tm_eq_dsubst rho _ _ _ _ Huv).
  - rewrite computable_path in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho r.
    apply (IH (ty_dsubst (dscons r rho) B)) with (papp (tm_dsubst rho u) r).
    + rewrite ty_size_dsubst; simpl; lia.
    + apply Hu.
    + rewrite <- ty_dsubst1_dup; eapply E_papp; exact (tm_eq_dsubst rho _ _ _ _ Huv).
    + rewrite <- ty_dsubst1_dup; eapply T_papp; exact (has_ty_dsubst rho _ _ _ Hv).
Qed.

(** Invariance under judgmental equality of types (Huber's Lemma 3.8
    (1), p. 10). *)
Theorem computable_conv Gamma A B u :
  computable Gamma A u -> ty_eq Gamma A B -> computable Gamma B u.
Proof.
  revert Gamma B u; induction A as [[| A a0 a1] IH] using size_ind;
    intros Gamma B u Hu HAB.
  - now rewrite (ty_eq_bool_inv _ _ HAB).
  - destruct (ty_eq_path_inv _ _ _ _ _ HAB) as (B' & b0 & b1 & -> & HA & _).
    rewrite computable_path in *; destruct Hu as [Hu' Hu]; split;
      [exact (T_conv _ _ _ _ Hu' HAB) |].
    intros rho r; apply (IH (ty_dsubst (dscons r rho) A)).
    + rewrite ty_size_dsubst; simpl; lia.
    + apply Hu.
    + rewrite <- (dctx_dscons_dshift r rho Gamma); exact (ty_eq_dsubst _ _ _ _ HA).
Qed.

(** * Weakening by a term variable *)

Theorem computable_weaken Gamma B A u :
  wf_ctx (B :: Gamma) -> computable Gamma A u ->
  computable (B :: Gamma) (ty_ren S A) (tm_ren S u).
Proof.
  revert Gamma B u; induction A as [[| A a0 a1] IH] using size_ind;
    intros Gamma B u HB Hu.
  - destruct Hu as [Hu' Hu]; split; [exact (has_ty_weaken _ _ _ _ Hu' HB) |].
    intros rho; destruct (Hu rho) as (w & Hw & Huw).
    exists (tm_ren S w); split; [now apply nf_ren |].
    rewrite tm_dsubst_ren; simpl map.
    exact (tm_eq_weaken _ _ _ _ _ Huw (wf_ctx_dsubst rho _ HB)).
  - cbn [ty_ren]; rewrite computable_path in *; destruct Hu as [Hu' Hu]; split;
      [exact (has_ty_weaken _ _ _ _ Hu' HB) |].
    intros rho r; rewrite ty_dsubst_ren, tm_dsubst_ren; simpl map.
    apply (IH (ty_dsubst (dscons r rho) A)) with (u := papp (tm_dsubst rho u) r).
    + rewrite ty_size_dsubst; simpl; lia.
    + exact (wf_ctx_dsubst rho _ HB).
    + apply Hu.
Qed.

Theorem compty_weaken Gamma B A :
  wf_ctx (B :: Gamma) -> compty Gamma A -> compty (B :: Gamma) (ty_ren S A).
Proof.
  revert Gamma B; induction A as [[| A a0 a1] IH] using size_ind;
    intros Gamma B HB HA.
  - exact HB.
  - cbn [ty_ren]; rewrite compty_path in *; destruct HA as (Hw & H & H0 & H1);
      repeat split.
    + exact (wf_ty_weaken _ _ _ Hw HB).
    + intros rho r; rewrite ty_dsubst_ren; simpl map.
      apply (IH (ty_dsubst (dscons r rho) A)).
      * rewrite ty_size_dsubst; simpl; lia.
      * exact (wf_ctx_dsubst rho _ HB).
      * apply H.
    + rewrite <- ty_ren_dsubst1; now apply computable_weaken.
    + rewrite <- ty_ren_dsubst1; now apply computable_weaken.
Qed.
