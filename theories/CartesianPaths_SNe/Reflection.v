(** Reflection and reification for C1b-SNe: a term that is, at every
    stage, computable or equal to a neutral form is computable; a
    computable term is equal to a normal form, and a computable type to
    a normal type. Sterling and Angiuli's reflection of stabilized
    neutrals follows, with their locus of instability deciding which
    side holds at each stage.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2: stabilized
    neutrals (§III.D, Definition 18, p. 8), and the reflection and
    reification of path types (Fig. 6, p. 9), where reflecting a
    [φ]-stabilized neutral [p] of type [path(A, a0, a1)] reflects
    [p i] at [A(i)] as a [φ ∨ ∂i]-stabilized neutral, computable under
    [φ] from [p] and under [∂i] from the endpoints. Departures:
    - Computability here is a predicate over terms quantified over all
      substitutions of dimensions, not a structure in a topos, so at
      each stage it is decidable whether the locus of instability holds
      (CartesianInterval.Decision); [reflect] asks, stage by stage,
      for computability or a neutral form, and [reflect_stabilized]
      states the paper's form, a neutral form off [φ] and computability
      on it, as a corollary.
    - The paper's Warning 17 says that restricting the argument of a
      neutral path application to a variable refutes the tininess of
      the interval or reflection. Here neutral forms do restrict it
      (NormalForms.v), at each stage separately; the tininess it
      would refute serves a universe of Kan types (§I.C.3, p. 3),
      and the fragment has none.

    System: CartesianPaths_SNe. Layer: semantic metatheory.
    Dependencies: CartesianPaths_SNe.Computability,
    CartesianInterval.Decision, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision.
From Loquat.CartesianPaths_SNe Require Export Computability.
Import ListNotations.

(** [e] is judgmentally equal to a neutral form at the stage [Γ]. *)
Definition neutral_at (Gamma : list ty) (A : ty) (e : tm) : Prop :=
  exists n, ne n /\ tm_eq Gamma e n A.

Lemma computable_bool_nf Gamma u :
  computable Gamma TBool u -> exists v, nf SBool v /\ tm_eq Gamma u v TBool.
Proof.
  intros [_ H]; destruct (H dvar) as (v & Hv & Huv).
  rewrite dctx_id, tm_dsubst_id in Huv; now exists v.
Qed.

(** * Reflection *)

Theorem reflect Gamma A e :
  compty Gamma A -> has_ty Gamma e A ->
  (forall rho,
     computable (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e) \/
     neutral_at (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e)) ->
  computable Gamma A e.
Proof.
  revert Gamma e; induction A as [[| B a0 a1] IH] using size_ind;
    intros Gamma e HA He Hst.
  - split; [exact He |]; intros rho.
    destruct (Hst rho) as [Hc | (n & Hn & Hen)].
    + now apply computable_bool_nf.
    + exists n; split; [now apply nf_ne | exact Hen].
  - rewrite compty_path in HA; destruct HA as (_ & HB & H0 & H1).
    rewrite computable_path; split; [exact He |]; intros rho r.
    apply IH; [rewrite ty_size_dsubst; simpl; lia | apply HB |
      rewrite <- ty_dsubst1_dup; eapply T_papp; exact (has_ty_dsubst rho _ _ _ He) |].
    intros delta; cbn [tm_dsubst]; rewrite dctx_comp, tm_dsubst_comp,
      ty_dsubst_dscons_comp.
    set (sigma := fun m => dsubst delta (rho m)); set (s := dsubst delta r).
    assert (Hes : has_ty (dctx sigma Gamma) (tm_dsubst sigma e)
                    (TPath (ty_dsubst (dup sigma) B) (tm_dsubst sigma a0)
                       (tm_dsubst sigma a1)))
      by exact (has_ty_dsubst sigma _ _ _ He).
    destruct (Hst sigma) as [Hc | (n & Hn & Hen)].
    + left; cbn [ty_dsubst] in Hc; rewrite computable_path in Hc.
      destruct Hc as [_ Hc]; specialize (Hc dvar s).
      rewrite dctx_id, tm_dsubst_id in Hc.
      change (ty_dsubst (dscons s dvar) ?X) with (ty_dsubst1 s X) in Hc.
      rewrite ty_dsubst1_dup in Hc; exact Hc.
    + assert (Hpapp : forall q, tm_eq (dctx sigma Gamma) (papp (tm_dsubst sigma e) q)
                         (papp n q) (ty_dsubst (dscons q sigma) B))
        by (intros q; rewrite <- ty_dsubst1_dup; eapply E_papp; exact Hen).
      destruct s as [| | i] eqn:Es.
      * left; apply computable_tm_eq with (tm_dsubst sigma a0).
        -- apply computable_dsubst with (sigma := sigma) in H0.
           unfold ty_dsubst1 in H0; rewrite ty_dsubst_dscons_comp in H0.
           exact H0.
        -- rewrite <- ty_dsubst1_dup; apply E_sym, (E_papp0 _ _ _ _ _ Hes).
        -- rewrite <- ty_dsubst1_dup; exact (T_papp _ _ _ _ _ _ Hes).
      * left; apply computable_tm_eq with (tm_dsubst sigma a1).
        -- apply computable_dsubst with (sigma := sigma) in H1.
           unfold ty_dsubst1 in H1; rewrite ty_dsubst_dscons_comp in H1.
           exact H1.
        -- rewrite <- ty_dsubst1_dup; apply E_sym, (E_papp1 _ _ _ _ _ Hes).
        -- rewrite <- ty_dsubst1_dup; exact (T_papp _ _ _ _ _ _ Hes).
      * right; exists (papp n (dvar i)); split; [now apply ne_papp | apply Hpapp].
Qed.

(** Sterling and Angiuli's form: a neutral form off the locus of
    instability [φ], with computability on it. *)
Corollary reflect_stabilized Gamma A e phi :
  compty Gamma A -> has_ty Gamma e A ->
  (forall rho, ~ entails [] (csubst rho phi) ->
     neutral_at (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e)) ->
  (forall rho, entails [] (csubst rho phi) ->
     computable (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e)) ->
  computable Gamma A e.
Proof.
  intros HA He Hne Hc; apply reflect; [exact HA | exact He |]; intros rho.
  destruct (entails_dec [] (csubst rho phi)) as [H | H]; auto.
Qed.

(** A variable is a neutral form whose locus of instability is
    empty. *)
Corollary reflect_var Gamma A n :
  compty Gamma A -> has_ty Gamma (var n) A -> computable Gamma A (var n).
Proof.
  intros HA Hn; apply (reflect_stabilized _ _ _ cbot HA Hn).
  - intros rho _; exists (var n); split; [constructor |].
    exact (E_refl _ _ _ (has_ty_dsubst rho _ _ _ Hn)).
  - intros rho H; exfalso; exact (consistent H).
Qed.

(** * Reification *)

Theorem reify Gamma A u :
  computable Gamma A u -> exists v, nf (shape_of A) v /\ tm_eq Gamma u v A.
Proof.
  revert Gamma u; induction A as [[| B a0 a1] IH] using size_ind;
    intros Gamma u Hu.
  - now apply computable_bool_nf.
  - rewrite computable_path in Hu; destruct Hu as [Hu Hp].
    specialize (Hp dshift (dvar 0)).
    rewrite ty_dsubst_dscons_shift, dctx_dshift in Hp.
    destruct (IH B ltac:(simpl; lia) _ _ Hp) as (v & Hv & Huv).
    exists (plam v); split; [now constructor |].
    apply E_trans with (plam (papp (tm_dshift u) (dvar 0))).
    + exact (E_path_eta _ _ _ _ _ Hu).
    + apply E_plam; [exact Huv | ..]; cbn [tm_dsubst1 tm_dsubst dsubst dscons];
        fold (tm_dsubst1 d0 (tm_dshift u)) (tm_dsubst1 d1 (tm_dshift u));
        rewrite tm_dsubst1_shift; [exact (E_papp0 _ _ _ _ _ Hu) | exact (E_papp1 _ _ _ _ _ Hu)].
Qed.

Theorem reify_ty Gamma A :
  compty Gamma A -> exists N, nfty N /\ ty_eq Gamma A N.
Proof.
  revert Gamma; induction A as [[| B a0 a1] IH] using size_ind; intros Gamma HA.
  - exists TBool; split; [constructor | now apply TE_refl, W_bool].
  - rewrite compty_path in HA; destruct HA as (_ & HB & H0 & H1).
    specialize (HB dshift (dvar 0)).
    rewrite ty_dsubst_dscons_shift, dctx_dshift in HB.
    destruct (IH B ltac:(simpl; lia) _ HB) as (N & HN & HBN).
    destruct (reify _ _ _ H0) as (v0 & Hv0 & Ha0).
    destruct (reify _ _ _ H1) as (v1 & Hv1 & Ha1).
    exists (TPath N v0 v1); split; [| now apply TE_path].
    unfold ty_dsubst1 in Hv0, Hv1; rewrite shape_of_dsubst in Hv0, Hv1.
    constructor; rewrite <- ?(ty_eq_shape_of _ _ _ HBN); assumption.
Qed.
