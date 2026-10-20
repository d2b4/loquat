(** Reflection and reification for the computability predicates of
    open terms of C1b: a term that, at each stage, is computable or
    judgmentally equal to a neutral form is computable, a variable in
    particular; and a computable term or type is judgmentally equal to
    a normal one.

    Source: Written here, following CartesianPaths_SNe's Reflection.v
    (C1b-SNe), whose proofs these restate for C1b's judgments, and
    through it Sterling and Angiuli, Normalization for Cubical Type
    Theory, LICS 2021, arXiv 2101.11479v2: reflection of path types
    (Fig. 6, p. 9), where the application [p r] of a neutral [p] is
    [φ ∨ ∂r]-stabilized, and the reflection of a variable as a neutral
    with empty locus of instability (Construction 39, p. 12). As in
    C1b-SNe, the case split on [φ ∨ ∂r] is made at each stage, where it
    is decidable (CartesianInterval.Decision); the paper's form, a
    neutral off [φ] and computability on [φ], is
    [reflect_stabilized].

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.OpenComputability,
    CartesianInterval.Decision, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision.
From Loquat.CartesianPaths Require Export OpenComputability.
Import ListNotations.

(** [e] is judgmentally equal to a neutral form at the stage [Γ]. *)
Definition neutral_at (Gamma : list ty) (A : ty) (e : tm) : Prop :=
  exists n, ne n /\ tm_eq [] Gamma e n A.

Lemma ocomp_bool_nf Gamma u :
  ocomp Gamma TBool u -> exists v, nf_tm SBool v /\ tm_eq [] Gamma u v TBool.
Proof.
  intros [_ H]; destruct (H dvar) as (v & Hv & Huv).
  rewrite dctx_id, tm_dsubst_id in Huv; now exists v.
Qed.

(** * Reflection *)

(** At a stage where [e] is neutral, its application to a dimension
    term is computable at [0] and [1], by the endpoints, and neutral at
    a variable. *)
Lemma reflect_papp Gamma B a0 a1 e n s :
  ocomp Gamma (ty_dsubst1 d0 B) a0 -> ocomp Gamma (ty_dsubst1 d1 B) a1 ->
  has_ty [] Gamma e (TPath B a0 a1) -> ne n -> tm_eq [] Gamma e n (TPath B a0 a1) ->
  ocomp Gamma (ty_dsubst1 s B) (papp e s) \/
  neutral_at Gamma (ty_dsubst1 s B) (papp e s).
Proof.
  intros H0 H1 He Hn Hen; destruct s as [| | i].
  - left; apply ocomp_tm_eq with a0; [exact H0 | | exact (T_papp _ _ _ _ _ _ _ He)].
    apply E_sym, (E_papp0 _ _ _ _ _ _ He).
  - left; apply ocomp_tm_eq with a1; [exact H1 | | exact (T_papp _ _ _ _ _ _ _ He)].
    apply E_sym, (E_papp1 _ _ _ _ _ _ He).
  - right; exists (papp n (dvar i)); split; [now apply ne_papp |].
    eapply E_papp; [exact Hen | apply Entailment.E_refl].
Qed.

Theorem reflect Gamma A e :
  ocompty Gamma A -> has_ty [] Gamma e A ->
  (forall rho,
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e) \/
     neutral_at (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e)) ->
  ocomp Gamma A e.
Proof.
  revert Gamma e; induction A as [[| B a0 a1] IH] using size_ind;
    intros Gamma e HA He Hst.
  - split; [exact He |]; intros rho.
    destruct (Hst rho) as [Hc | (n & Hn & Hen)].
    + now apply ocomp_bool_nf.
    + exists n; split; [now apply nf_ne | exact Hen].
  - rewrite ocompty_path in HA; destruct HA as (_ & HB & H0 & H1).
    rewrite ocomp_path; split; [exact He |]; intros rho r.
    apply IH; [rewrite ty_size_dsubst; simpl; lia | apply HB |
      rewrite <- ty_dsubst1_dup; eapply T_papp; exact (has_ty_dsubst rho _ _ _ He) |].
    intros delta; cbn [tm_dsubst]; rewrite dctx_comp, tm_dsubst_comp,
      ty_dsubst_dscons_comp.
    set (sigma := fun m => dsubst delta (rho m)); set (s := dsubst delta r).
    assert (Hes : has_ty [] (dctx sigma Gamma) (tm_dsubst sigma e)
                    (TPath (ty_dsubst (dup sigma) B) (tm_dsubst sigma a0)
                       (tm_dsubst sigma a1)))
      by exact (has_ty_dsubst sigma _ _ _ He).
    rewrite <- ty_dsubst1_dup.
    destruct (Hst sigma) as [Hc | (n & Hn & Hen)].
    + left; cbn [ty_dsubst] in Hc; rewrite ocomp_path in Hc.
      destruct Hc as [_ Hc]; specialize (Hc dvar s).
      rewrite dctx_id, tm_dsubst_id in Hc.
      change (ty_dsubst (dscons s dvar) ?X) with (ty_dsubst1 s X) in Hc.
      exact Hc.
    + apply (reflect_papp _ _ (tm_dsubst sigma a0) (tm_dsubst sigma a1) _ n);
        [| | exact Hes | exact Hn | exact Hen];
        [pose proof (ocomp_dsubst sigma _ _ _ H0) as H' |
         pose proof (ocomp_dsubst sigma _ _ _ H1) as H'];
        rewrite ty_dsubst_dsubst1 in H'; exact H'.
Qed.

(** Sterling and Angiuli's form: a neutral form off the locus of
    instability [φ], with computability on it. *)
Corollary reflect_stabilized Gamma A e phi :
  ocompty Gamma A -> has_ty [] Gamma e A ->
  (forall rho, ~ entails [] (csubst rho phi) ->
     neutral_at (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e)) ->
  (forall rho, entails [] (csubst rho phi) ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e)) ->
  ocomp Gamma A e.
Proof.
  intros HA He Hne Hc; apply reflect; [exact HA | exact He |]; intros rho.
  destruct (entails_dec [] (csubst rho phi)) as [H | H]; auto.
Qed.

(** A variable is a neutral form whose locus of instability is
    empty. *)
Corollary reflect_var Gamma A n :
  ocompty Gamma A -> has_ty [] Gamma (var n) A -> ocomp Gamma A (var n).
Proof.
  intros HA Hn; apply (reflect_stabilized _ _ _ cbot HA Hn).
  - intros rho _; exists (var n); split; [constructor |].
    exact (E_refl _ _ _ _ (has_ty_dsubst rho _ _ _ Hn)).
  - intros rho H; exfalso; exact (consistent H).
Qed.

(** * Reification *)

(** η for a term of a path type, with its typing. *)
Lemma path_eta_typed Gamma B a0 a1 u :
  has_ty [] Gamma u (TPath B a0 a1) ->
  has_ty [] Gamma (plam (papp (tm_dshift u) (dvar 0))) (TPath B a0 a1).
Proof.
  intros Hu; apply T_plam.
  - pose proof (has_ty_dshift _ _ _ _ Hu) as Hs; cbn [ty_dshift ty_dsubst] in Hs.
    pose proof (T_papp _ _ _ _ _ _ (dvar 0) Hs) as Hp.
    rewrite ty_dsubst1_dup, ty_dsubst_dscons_shift in Hp; exact Hp.
  - cbn [tm_dsubst1 tm_dsubst dsubst dscons].
    fold (tm_dsubst1 d0 (tm_dshift u)); rewrite tm_dsubst1_shift.
    exact (E_papp0 _ _ _ _ _ _ Hu).
  - cbn [tm_dsubst1 tm_dsubst dsubst dscons].
    fold (tm_dsubst1 d1 (tm_dshift u)); rewrite tm_dsubst1_shift.
    exact (E_papp1 _ _ _ _ _ _ Hu).
Qed.

Theorem reify Gamma A u :
  ocomp Gamma A u -> exists v, nf_tm (shape_of A) v /\ tm_eq [] Gamma u v A.
Proof.
  revert Gamma u; induction A as [[| B a0 a1] IH] using size_ind;
    intros Gamma u Hu.
  - now apply ocomp_bool_nf.
  - rewrite ocomp_path in Hu; destruct Hu as [Hu Hp].
    specialize (Hp dshift (dvar 0)).
    rewrite ty_dsubst_dscons_shift, dctx_dshift in Hp.
    destruct (IH B ltac:(simpl; lia) _ _ Hp) as (v & Hv & Huv).
    exists (plam v); split; [now constructor |].
    apply E_trans with (plam (papp (tm_dshift u) (dvar 0))).
    + exact (E_path_eta _ _ _ _ _ _ Hu).
    + apply E_plam; [now apply path_eta_typed | exact Huv].
Qed.

(** Judgmentally equal types have one shape, by inversion of type
    equality (Injectivity.v). *)
Lemma ty_eq_shape_of Gamma A B : ty_eq [] Gamma A B -> shape_of A = shape_of B.
Proof.
  revert Gamma B; induction A as [| A IH a0 a1]; intros Gamma B HAB;
    destruct (ty_eq_inv _ _ _ _ HAB) as [Hc | Hh];
    try (exfalso; exact (consistent Hc)); destruct B as [| B b0 b1]; try easy.
  destruct Hh as (HA & _); cbn; f_equal; exact (IH _ _ HA).
Qed.

Theorem reify_ty Gamma A :
  ocompty Gamma A -> exists N, nfty N /\ ty_eq [] Gamma A N.
Proof.
  revert Gamma; induction A as [[| B a0 a1] IH] using size_ind; intros Gamma HA.
  - exists TBool; split; [constructor | now apply TE_refl, W_bool].
  - rewrite ocompty_path in HA; destruct HA as (_ & HB & H0 & H1).
    specialize (HB dshift (dvar 0)).
    rewrite ty_dsubst_dscons_shift, dctx_dshift in HB.
    destruct (IH B ltac:(simpl; lia) _ HB) as (N & HN & HBN).
    destruct (reify _ _ _ H0) as (v0 & Hv0 & Ha0).
    destruct (reify _ _ _ H1) as (v1 & Hv1 & Ha1).
    exists (TPath N v0 v1); split; [| now apply TE_path].
    unfold ty_dsubst1 in Hv0, Hv1; rewrite shape_of_dsubst in Hv0, Hv1.
    constructor; rewrite <- ?(ty_eq_shape_of _ _ _ HBN); assumption.
Qed.
