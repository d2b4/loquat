(** Laws of validity at every substitution of dimensions ([ckv],
    NbeKanLine.v) in C1c's completeness model, for the fundamental
    lemma: a pair valid under absurd hypotheses, and under a split ones
    when it is valid on each side; symmetry and transitivity, the
    families of Π and Σ moved by context conversion
    (NbeValidSubst.v); and the formation rules of [bool], Π, Σ and path
    types, and the instance of a line at a direction. Under absurd
    hypotheses two equal types may differ in shape, where [ckv] fails,
    so an equality of types yields [ckva]: its hypotheses are absurd or
    the pair is valid.

    Source: Written here, following C1c's NbeSemForm.v, whose rules of
    the semantic judgments under absurd and split hypotheses, of
    equivalence and of formation these lift to every substitution of
    dimensions, as DimStability.v's [judg_dsubst] lifts the rules of
    Typing.v.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeValidSubst, CartesianPiSigma.NbeSemForm,
    CartesianPiSigma.NbeSemPath, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.SyntaxLaws, CartesianInterval.Entailment,
    CartesianInterval.InstanceLaws, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianInterval Require Import Entailment InstanceLaws.
From Loquat.CartesianPiSigma Require Export NbeValidSubst.
From Loquat.CartesianPiSigma Require Import NbeSemForm NbeSemPath ContextLaws SyntaxLaws.
Import ListNotations.

(** * Absurd hypotheses *)

Lemma csem_ctx_absurd phi Gamma : entails phi cbot -> csem_ctx phi Gamma.
Proof. intros Hb delta Hs; exfalso; exact (sat_absurd _ _ Hs Hb). Qed.

Lemma entails_cshift_bot phi : entails (cshift_ctx phi) cbot -> entails phi cbot.
Proof.
  intros H; pose proof (Stability.entails_subst _ _ H (dscons d0 dvar)) as H'.
  rewrite Stability.cshift_ctx_dsubst1 in H'; exact H'.
Qed.

(** Every type is valid under absurd hypotheses. *)
Lemma ckv_absurd_self A : forall phi Gamma, entails phi cbot -> ckv phi Gamma A A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1]; intros phi Gamma Hb;
    (split; [intros zeta; apply csem_ty_absurd; [apply csem_ctx_absurd |];
      exact (Stability.entails_subst _ _ Hb zeta) |]); simpl; try exact I.
  1, 2: split; [apply IHA, Hb | apply IHB, Hb].
  exact (IHA _ _ (Stability.entails_subst _ _ Hb dshift)).
Qed.

(** A pair of the shape of a valid one is valid under absurd
    hypotheses. *)
Lemma ckv_absurd A : forall phi Gamma psi Delta A', entails phi cbot ->
  ckv psi Delta A A' -> ckv phi Gamma A A'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1]; intros phi Gamma psi Delta A' Hb (_ & K);
    (split; [intros zeta; apply csem_ty_absurd; [apply csem_ctx_absurd |];
      exact (Stability.entails_subst _ _ Hb zeta) |]);
    destruct A'; simpl in K |- *; try contradiction; try exact I.
  1, 2: split; [exact (IHA _ _ _ _ _ Hb (proj1 K)) | exact (IHB _ _ _ _ _ Hb (proj2 K))].
  exact (IHA _ _ _ _ _ (Stability.entails_subst _ _ Hb dshift) K).
Qed.

(** * Split hypotheses *)

Lemma csem_ctx_split phi Gamma a b : entails phi (cor a b) ->
  csem_ctx (a :: phi) Gamma -> csem_ctx (b :: phi) Gamma -> csem_ctx phi Gamma.
Proof.
  intros Hab Ha Hb delta Hs; destruct (split_stage _ _ _ _ Hs Hab) as [[_ H] | [_ H]];
    [exact (Ha _ H) | exact (Hb _ H)].
Qed.

Lemma ckv_split A : forall phi Gamma a b A', entails phi (cor a b) ->
  ckv (a :: phi) Gamma A A' -> ckv (b :: phi) Gamma A A' -> ckv phi Gamma A A'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1]; intros phi Gamma a b A' Hab HKa HKb;
    pose proof (ckv_dc _ _ _ _ HKa) as Ha; pose proof (ckv_dc _ _ _ _ HKb) as Hb;
    destruct HKa as (_ & Ka), HKb as (_ & Kb);
    (split; [intros zeta; pose proof (Stability.entails_subst _ _ Hab zeta) as Hz;
      exact (csem_ty_split _ _ _ _ _ _ (csem_ctx_split _ _ _ _ Hz (proj1 (Ha zeta)) (proj1 (Hb zeta)))
        Hz (Ha zeta) (Hb zeta)) |]);
    destruct A'; simpl in Ka, Kb |- *; try contradiction; try exact I.
  1, 2: split; [exact (IHA _ _ _ _ _ Hab (proj1 Ka) (proj1 Kb))
    | exact (IHB _ _ _ _ _ Hab (proj2 Ka) (proj2 Kb))].
  exact (IHA (cshift_ctx phi) _ (cshift a) (cshift b) _ (Stability.entails_subst _ _ Hab dshift) Ka Kb).
Qed.

(** * Symmetry and transitivity *)

Lemma ckv_sym A : forall phi Gamma A', ckv phi Gamma A A' -> ckv phi Gamma A' A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1]; intros phi Gamma A' HK;
    pose proof (ckv_dc _ _ _ _ HK) as H; destruct HK as (_ & K);
    destruct A'; simpl in K; try contradiction;
    (split; [intros zeta; exact (csem_ty_sym _ _ _ _ (H zeta)) |]); simpl; try exact I.
  1, 2: split; [exact (IHA _ _ _ (proj1 K)) |];
    exact (ckv_ctx_conv _ _ _ _ _ _ (ckv_dc _ _ _ _ (proj1 K)) (IHB _ _ _ (proj2 K))).
  exact (IHA _ _ _ K).
Qed.

Corollary ckv_r phi Gamma A A' : ckv phi Gamma A A' -> ckv phi Gamma A' A'.
Proof. intros K; exact (ckv_l _ _ _ _ (ckv_sym _ _ _ _ K)). Qed.

Lemma ckv_trans A : forall phi Gamma A' A'', ckv phi Gamma A A' -> ckv phi Gamma A' A'' ->
  ckv phi Gamma A A''.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1]; intros phi Gamma A' A'' HK HK';
    pose proof (ckv_dc _ _ _ _ HK) as H; pose proof (ckv_dc _ _ _ _ HK') as H';
    destruct HK as (_ & K); destruct A'; simpl in K; try contradiction;
    destruct HK' as (_ & K'); destruct A''; simpl in K'; try contradiction;
    (split; [intros zeta; exact (csem_ty_trans _ _ _ _ _ (H zeta) (H' zeta)) |]); simpl; try exact I.
  1, 2: split; [exact (IHA _ _ _ _ (proj1 K) (proj1 K')) |];
    refine (IHB _ _ _ _ (proj2 K) _);
    exact (ckv_ctx_conv _ _ _ _ _ _ (fun zeta => csem_ty_sym _ _ _ _ (ckv_dc _ _ _ _ (proj1 K) zeta))
      (proj2 K')).
  exact (IHA _ _ _ _ K K').
Qed.

(** * Valid or absurd *)

(** What an equality of types yields. *)
Definition ckva (phi : list cof) (Gamma : list ty) (A A' : ty) : Prop :=
  entails phi cbot \/ ckv phi Gamma A A'.

Lemma ckva_l phi Gamma A A' : ckva phi Gamma A A' -> ckv phi Gamma A A.
Proof. intros [H | H]; [exact (ckv_absurd_self _ _ _ H) | exact (ckv_l _ _ _ _ H)]. Qed.

Lemma ckva_r phi Gamma A A' : ckva phi Gamma A A' -> ckv phi Gamma A' A'.
Proof. intros [H | H]; [exact (ckv_absurd_self _ _ _ H) | exact (ckv_r _ _ _ _ H)]. Qed.

Lemma ckva_sym phi Gamma A A' : ckva phi Gamma A A' -> ckva phi Gamma A' A.
Proof. intros [H | H]; [left; exact H | right; exact (ckv_sym _ _ _ _ H)]. Qed.

Lemma ckva_trans phi Gamma A A' A'' : ckva phi Gamma A A' -> ckva phi Gamma A' A'' ->
  ckva phi Gamma A A''.
Proof.
  intros [H | H] [H' | H']; try (left; assumption).
  right; exact (ckv_trans _ _ _ _ _ H H').
Qed.

Lemma ckva_split phi Gamma a b A A' : entails phi (cor a b) ->
  ckva (a :: phi) Gamma A A' -> ckva (b :: phi) Gamma A A' -> ckva phi Gamma A A'.
Proof.
  intros Hab [Ha | Ha] [Hb | Hb].
  - left; exact (E_or_elim _ _ _ _ Ha Hb Hab).
  - right; exact (ckv_split _ _ _ _ _ _ Hab (ckv_absurd _ _ _ _ _ _ Ha Hb) Hb).
  - right; exact (ckv_split _ _ _ _ _ _ Hab Ha (ckv_absurd _ _ _ _ _ _ Hb Ha)).
  - right; exact (ckv_split _ _ _ _ _ _ Hab Ha Hb).
Qed.

(** * Formation *)

Lemma ckv_bool phi Gamma : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  ckv phi Gamma TBool TBool.
Proof. intros H; split; [intros zeta; exact (csem_bool _ _ (H zeta)) | exact I]. Qed.

Lemma ckv_pi phi Gamma A A' B B' : ckv phi Gamma A A' -> ckv phi (A :: Gamma) B B' ->
  ckv phi Gamma (TPi A B) (TPi A' B').
Proof.
  intros HA HB; split; [| split; assumption]; intros zeta.
  exact (csem_ty_pi _ _ _ _ _ _ (ckv_dc _ _ _ _ HA zeta) (ckv_dc _ _ _ _ HB zeta)).
Qed.

Lemma ckv_sigma phi Gamma A A' B B' : ckv phi Gamma A A' -> ckv phi (A :: Gamma) B B' ->
  ckv phi Gamma (TSigma A B) (TSigma A' B').
Proof.
  intros HA HB; split; [| split; assumption]; intros zeta.
  exact (csem_ty_sigma _ _ _ _ _ _ (ckv_dc _ _ _ _ HA zeta) (ckv_dc _ _ _ _ HB zeta)).
Qed.

Lemma ckv_path phi Gamma A A' a0 a0' a1 a1' : ckv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0)
     (tm_dsubst zeta a0') (ty_dsubst zeta (ty_dsubst1 d0 A))) ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1)
     (tm_dsubst zeta a1') (ty_dsubst zeta (ty_dsubst1 d1 A))) ->
  ckv phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros HA H0 H1; split; [| exact HA]; intros zeta.
  specialize (H0 zeta); specialize (H1 zeta); rewrite ty_dsubst_dsubst1 in H0, H1.
  pose proof (ckv_dc _ _ _ _ HA (dup zeta)) as H.
  rewrite <- Stability.cshift_ctx_dsubst, <- dshift_ctx_dsubst in H.
  exact (csem_ty_path _ _ _ _ _ _ _ _ H H0 H1).
Qed.

(** The instance of a valid line at a direction. *)
Lemma ckv_dsubst1 phi Gamma A A' r : ckv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  ckv phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r A').
Proof.
  intros K; pose proof (ckv_dsubst _ (dscons r dvar) _ _ _ K) as H.
  rewrite Stability.cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H; exact H.
Qed.
