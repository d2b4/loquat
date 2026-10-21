(** Closure of C1c's computability predicates for open terms
    (OpenComputability.v, OpenTypes.v) under judgmental equality of types and of
    terms: a computable term is computable at every type equal to its
    own, and a term judgmentally equal to a computable one, at a
    computable type, is computable.

    Source: Written here, following C1b's OpenComputability.v
    (CartesianPaths), whose [ocomp_conv] and [ocomp_tm_eq] these extend
    with Π and Σ, and through it Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3: invariance under judgmental
    equality of types (Lemma 3.8 (1), p. 10), and the Expansion Lemma
    (Lemma 3.11, p. 13), for which closure under judgmental equality
    stands. Departures:
    - Conversion is by induction on the sum of the sizes of the two
      types, since C1c's inversion of type equality (Injectivity.v)
      compares the families of Π and Σ types at typed arguments, which
      does not give that equal types have equal sizes.
    - Closure under judgmental equality asks the type to be computable:
      at Σ, the second projection of the new term has the family's
      instance at the new first projection, which the computability of
      the family makes equal to the old one.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.OpenStability,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianPiSigma Require Export OpenStability.
Import ListNotations.

(** * Conversion *)

Lemma ocomp_conv_n n Gamma A B u :
  ty_size A + ty_size B < n -> wf_ctx [] Gamma -> ty_eq [] Gamma A B ->
  ocomp Gamma A u -> ocomp Gamma B u.
Proof.
  revert Gamma A B u; induction n as [|n IH]; intros Gamma A B u Hn HG HAB Hu; [lia |].
  pose proof (T_conv _ _ _ _ _ (ocomp_typed _ _ _ Hu) HAB) as Hs.
  destruct (ty_eq_inv _ _ _ _ HAB) as [Hc | Hh]; [exfalso; exact (consistent Hc) |].
  destruct A as [| A1 A2 | A1 A2 | A a0 a1], B as [| B1 B2 | B1 B2 | B b0 b1];
    try (exfalso; exact Hh); cbn [ty_size] in Hn.
  - exact Hu.
  - rewrite ocomp_pi in *; destruct Hu as [_ H]; split; [exact Hs |].
    intros rho xi Delta Hxi HD a Ha.
    assert (E : ty_eq [] Delta
                  (TPi (ty_ren xi (ty_dsubst rho A1)) (ty_ren (up_ren xi) (ty_dsubst rho A2)))
                  (TPi (ty_ren xi (ty_dsubst rho B1)) (ty_ren (up_ren xi) (ty_dsubst rho B2))))
      by exact (ty_eq_ren _ _ _ _ _ _ Hxi HD (ty_eq_dsubst rho _ _ _ HAB)).
    destruct (pi_eq_inv _ _ _ _ _ _ consistent E) as [E1 E2].
    assert (Ha' : ocomp Delta (ty_ren xi (ty_dsubst rho A1)) a).
    { refine (IH _ _ _ _ _ HD (TE_sym _ _ _ _ E1) Ha);
        rewrite ?ty_size_ren, ?ty_size_dsubst; lia. }
    refine (IH _ _ _ _ _ HD (E2 a HD (ocomp_typed _ _ _ Ha')) (H _ _ _ Hxi HD a Ha'));
      rewrite ?ty_size_subst1, ?ty_size_ren, ?ty_size_dsubst; lia.
  - rewrite ocomp_sigma in *; destruct Hu as [_ H]; split; [exact Hs |].
    intros rho; destruct (H rho) as [H1 H2].
    pose proof (wf_ctx_dsubst rho _ HG) as HG'.
    destruct (sigma_eq_inv _ _ _ _ _ _ consistent (ty_eq_dsubst rho _ _ _ HAB)) as [E1 E2].
    split.
    + refine (IH _ _ _ _ _ HG' E1 H1); rewrite ?ty_size_dsubst; lia.
    + refine (IH _ _ _ _ _ HG' (E2 _ HG' (ocomp_typed _ _ _ H1)) H2);
        rewrite ?ty_size_subst1, ?ty_size_dsubst; lia.
  - rewrite ocomp_path in *; destruct Hu as [_ H]; split; [exact Hs |].
    intros rho r; destruct Hh as (HA & _).
    refine (IH _ _ _ _ _ (wf_ctx_dsubst rho _ HG) _ (H rho r));
      [rewrite ?ty_size_dsubst; lia |].
    rewrite <- (dctx_dscons_dshift r rho Gamma); exact (ty_eq_dsubst _ _ _ _ HA).
Qed.

(** Invariance under judgmental equality of types. *)
Theorem ocomp_conv Gamma A B u :
  wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u.
Proof. apply ocomp_conv_n with (n := S (ty_size A + ty_size B)); lia. Qed.

(** * Judgmental equality *)

(** A family at the stage of a substitution of dimensions alone. *)
Lemma ocompfam_stage Gamma A B rho :
  ocompfam Gamma A B -> wf_ctx [] (dctx rho Gamma) ->
  ocompty (dctx rho Gamma) (ty_dsubst rho A) /\
  (forall a, ocomp (dctx rho Gamma) (ty_dsubst rho A) a ->
     ocompty (dctx rho Gamma) (ty_subst1 a (ty_dsubst rho B))) /\
  (forall a a', ocomp (dctx rho Gamma) (ty_dsubst rho A) a ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) a' ->
     tm_eq [] (dctx rho Gamma) a a' (ty_dsubst rho A) ->
     ty_eq [] (dctx rho Gamma) (ty_subst1 a (ty_dsubst rho B))
       (ty_subst1 a' (ty_dsubst rho B))).
Proof.
  intros H HG; specialize (H rho _ _ (ren_ok_id _) HG).
  rewrite ty_ren_id, (ty_ren_ext _ _ (fun n => n)), ty_ren_id in H;
    [exact H | now intros [|n]].
Qed.

(** Closure under judgmental equality, which stands for Huber's
    Expansion Lemma. *)
Theorem ocomp_tm_eq Gamma A u v :
  ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A ->
  has_ty [] Gamma v A -> ocomp Gamma A v.
Proof.
  revert Gamma u v; induction A as [A IH] using ty_size_ind;
    intros Gamma u v HA Hu Huv Hv.
  destruct (ocompty_wf _ _ HA) as [HG _].
  destruct A as [| A B | A B | B a0 a1].
  - rewrite ocomp_bool in *; destruct Hu as [_ Hu]; split; [exact Hv |]; intros rho.
    destruct (Hu rho) as (w & Hw & Huw); exists w; split; [exact Hw |].
    apply E_trans with (tm_dsubst rho u); [| exact Huw].
    apply E_sym; exact (tm_eq_dsubst rho _ _ _ _ Huv).
  - rewrite ocompty_pi in HA; destruct HA as (_ & _ & HF).
    rewrite ocomp_pi in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho xi Delta Hxi HD a Ha.
    destruct (HF _ _ _ Hxi HD) as (_ & HF2 & _).
    pose proof (ocomp_typed _ _ _ Ha) as Ha'.
    apply (IH (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B))))
      with (app (tm_ren xi (tm_dsubst rho u)) a).
    + rewrite ty_size_subst1, ty_size_ren, ty_size_dsubst; cbn [ty_size]; lia.
    + exact (HF2 a Ha).
    + exact (Hu _ _ _ Hxi HD a Ha).
    + eapply E_app; [| exact (E_refl _ _ _ _ Ha')].
      exact (tm_eq_ren _ _ _ _ _ _ _ Hxi HD (tm_eq_dsubst rho _ _ _ _ Huv)).
    + eapply T_app; [| exact Ha'].
      exact (has_ty_ren _ _ _ _ _ _ Hxi HD (has_ty_dsubst rho _ _ _ Hv)).
  - rewrite ocompty_sigma in HA; destruct HA as (_ & _ & HF).
    rewrite ocomp_sigma in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho; destruct (Hu rho) as [H1 H2].
    pose proof (wf_ctx_dsubst rho _ HG) as HG'.
    destruct (ocompfam_stage _ _ _ rho HF HG') as (HF1 & HF2 & HF3).
    pose proof (tm_eq_dsubst rho _ _ _ _ Huv) as Huv'.
    pose proof (has_ty_dsubst rho _ _ _ Hv) as Hv'.
    assert (Hf : ocomp (dctx rho Gamma) (ty_dsubst rho A) (fst (tm_dsubst rho v))).
    { apply (IH (ty_dsubst rho A)) with (fst (tm_dsubst rho u));
        [rewrite ty_size_dsubst; cbn [ty_size]; lia | exact HF1 | exact H1
        | eapply E_fst; exact Huv' | eapply T_fst; exact Hv']. }
    split; [exact Hf |].
    assert (E : ty_eq [] (dctx rho Gamma)
                  (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
                  (ty_subst1 (fst (tm_dsubst rho v)) (ty_dsubst rho B))).
    { apply HF3; [exact H1 | exact Hf | eapply E_fst; exact Huv']. }
    apply (ocomp_conv _ _ _ _ HG' E).
    apply (IH (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B)))
      with (snd (tm_dsubst rho u)).
    + rewrite ty_size_subst1, ty_size_dsubst; cbn [ty_size]; lia.
    + exact (HF2 _ H1).
    + exact H2.
    + eapply E_snd; exact Huv'.
    + eapply T_conv; [eapply T_snd; exact Hv' | exact (TE_sym _ _ _ _ E)].
  - rewrite ocompty_path in HA; destruct HA as (_ & _ & HL & _).
    rewrite ocomp_path in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho r.
    apply (IH (ty_dsubst (dscons r rho) B)) with (papp (tm_dsubst rho u) r).
    + rewrite ty_size_dsubst; cbn [ty_size]; lia.
    + apply HL.
    + apply Hu.
    + rewrite <- ty_dsubst1_dup; eapply E_papp; [exact (tm_eq_dsubst rho _ _ _ _ Huv) |].
      apply Entailment.E_refl.
    + rewrite <- ty_dsubst1_dup; eapply T_papp; exact (has_ty_dsubst rho _ _ _ Hv).
Qed.
