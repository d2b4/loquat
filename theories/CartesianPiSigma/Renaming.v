(** Stability of the judgments of C1c under the renaming of term
    variables: a judgment made in [Γ] holds of its renaming in any
    well-formed [Δ] into which the renaming maps [Γ]. Weakening and
    exchange of term variables are instances. At the end, the type of a
    variable of a well-formed context is well formed, which the row of
    [RowCtxConv.v] takes, and a judgment holds of its image under an
    instance of dimensions that satisfies its cofibrations, which the
    row of [RowOpenSubst.v] takes, moved from [OpenSubst.v] on
    2026-11-13.

    Source: Written here, following the admissible weakening and
    exchange of term variables of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.6, p. 441; C1b's [Renaming.v], with the rules
    of Π and Σ, whose binders take a variable of any type, and, for the
    judgments at an instance of dimensions, C1b's [Fundamental.v].

    System: CartesianPiSigma. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export CofStability DimStability.
From Loquat.CartesianInterval Require Import Instances.
Import ListNotations.

Lemma ren_ok_up xi Gamma Delta B :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (B :: Gamma) (ty_ren xi B :: Delta).
Proof.
  assert (E : forall C, ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C))
    by (intros C; rewrite !ty_ren_comp; now apply ty_ren_ext).
  intros H n A Hn; inversion Hn; subst; simpl; rewrite E; constructor; auto.
Qed.

Lemma ren_ok_up_bool xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (TBool :: Gamma) (TBool :: Delta).
Proof. apply (ren_ok_up xi Gamma Delta TBool). Qed.

Lemma wf_ctx_cons_bool phi Delta : wf_ctx phi Delta -> wf_ctx phi (TBool :: Delta).
Proof. intros H; apply C_cons; [exact H | now apply W_bool]. Qed.

Lemma wf_ctx_cof_weaken phi a Delta : wf_ctx phi Delta -> wf_ctx (a :: phi) Delta.
Proof.
  intros H; apply (proj1 judg_cof_le _ _ H).
  apply cof_le_tl.
Qed.

(** A term weakened past a bound variable, then renamed under it. *)
Lemma tm_ren_up_shift xi t :
  tm_ren (up_ren xi) (tm_ren S t) = tm_ren S (tm_ren xi t).
Proof. rewrite !tm_ren_comp; now apply tm_ren_ext. Qed.

#[local] Hint Resolve ren_ok_in ren_ok_up ren_ok_up_bool ren_ok_dshift
  wf_ctx_cons_bool wf_ctx_cof_weaken wf_ctx_dshift C_cons : ren.

#[local] Hint Rewrite ty_ren_subst1 tm_ren_subst1 ty_ren_dsubst1 tm_ren_dsubst1
  ty_ren_dshift tm_ren_dshift tm_ren_up_shift tm_ren_com_pi tm_ren_com_sigma
  tm_ren_com_path : rnorm.

Ltac rnorm := repeat progress (cbn [ty_ren tm_ren] in *;
  autorewrite with rnorm in *).

(** A hypothesis kept whole beside its instances, for a binder of a
    term of any type, which [eauto] instantiates. *)
Definition kept (P : Prop) : Prop := P.

(** Instantiate every induction hypothesis at [ξ] and [Δ], under the
    binder of [bool] of [if] at [up_ren ξ], and under a binder of a
    dimension at the weakened [Δ]; keep it whole for the other binders
    of terms. *)
Ltac rprep xi Delta :=
  repeat match goal with
  | IH : forall (x : nat -> nat) (D : list ty), _ |- _ =>
      let T := type of IH in
      generalize (IH xi Delta) (IH (up_ren xi) (TBool :: Delta))
        (IH xi (dshift_ctx Delta)); change (kept T) in IH
  end; intros; unfold kept in *; rnorm.

Theorem judg_ren :
  (forall phi Gamma, wf_ctx phi Gamma -> True) /\
  (forall phi Gamma A, wf_ty phi Gamma A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     wf_ty phi Delta (ty_ren xi A)) /\
  (forall phi Gamma t A, has_ty phi Gamma t A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     has_ty phi Delta (tm_ren xi t) (ty_ren xi A)) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     ty_eq phi Delta (ty_ren xi A) (ty_ren xi B)) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
     tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A)).
Proof.
  apply judg_mut; intros; try exact I; rprep xi Delta; [> eapply W_bool | eapply W_pi | eapply W_sigma | eapply W_path
  | eapply T_var | eapply T_true | eapply T_false | eapply T_if
  | eapply T_lam | eapply T_app | eapply T_pair | eapply T_fst
  | eapply T_snd | eapply T_plam | eapply T_papp | eapply T_com
  | eapply T_abort | eapply T_split | eapply T_conv | eapply TE_refl
  | eapply TE_sym | eapply TE_trans | eapply TE_pi | eapply TE_sigma
  | eapply TE_path | eapply TE_absurd | eapply TE_split | eapply E_refl
  | eapply E_sym | eapply E_trans | eapply E_conv | eapply E_if
  | eapply E_lam | eapply E_app | eapply E_pair | eapply E_fst
  | eapply E_snd | eapply E_plam | eapply E_papp | eapply E_com
  | eapply E_split | eapply E_if_true | eapply E_if_false
  | eapply E_app_beta | eapply E_lam_eta | eapply E_fst_beta
  | eapply E_snd_beta | eapply E_pair_eta | eapply E_path_beta
  | eapply E_path_eta | eapply E_papp0 | eapply E_papp1
  | eapply E_com_refl | eapply E_com_tube | eapply E_com_true
  | eapply E_com_false | eapply E_com_pi | eapply E_com_sigma
  | eapply E_com_path | eapply E_absurd | eapply E_split_l
  | eapply E_split_r | eapply E_split_eta ]; rnorm; eauto with ren.
Qed.

(** * Weakening by a term variable *)

Corollary wf_ty_weaken phi Gamma A B :
  wf_ty phi Gamma A -> wf_ctx phi (B :: Gamma) ->
  wf_ty phi (B :: Gamma) (ty_ren S A).
Proof.
  intros H HB; exact (proj1 (proj2 judg_ren) _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.

Corollary has_ty_weaken phi Gamma t A B :
  has_ty phi Gamma t A -> wf_ctx phi (B :: Gamma) ->
  has_ty phi (B :: Gamma) (tm_ren S t) (ty_ren S A).
Proof.
  intros H HB.
  exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.

(** * Renaming, one judgment at a time *)

Corollary wf_ty_ren phi Gamma Delta xi A :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> wf_ty phi Gamma A ->
  wf_ty phi Delta (ty_ren xi A).
Proof. intros Hxi HD H; exact (proj1 (proj2 judg_ren) _ _ _ H _ _ Hxi HD). Qed.

Corollary has_ty_ren phi Gamma Delta xi t A :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> has_ty phi Gamma t A ->
  has_ty phi Delta (tm_ren xi t) (ty_ren xi A).
Proof. intros Hxi HD H; exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ H _ _ Hxi HD). Qed.

Corollary ty_eq_ren phi Gamma Delta xi A B :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> ty_eq phi Gamma A B ->
  ty_eq phi Delta (ty_ren xi A) (ty_ren xi B).
Proof.
  intros Hxi HD H; exact (proj1 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ H _ _ Hxi HD).
Qed.

Corollary tm_eq_ren phi Gamma Delta xi t u A :
  ren_ok xi Gamma Delta -> wf_ctx phi Delta -> tm_eq phi Gamma t u A ->
  tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A).
Proof.
  intros Hxi HD H; exact (proj2 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ _ H _ _ Hxi HD).
Qed.

(** * Contexts *)

Lemma in_ctx_wf phi Gamma n A : wf_ctx phi Gamma -> in_ctx Gamma n A -> wf_ty phi Gamma A.
Proof.
  intros HG Hn; induction Hn as [Gamma A | Gamma A B n Hn IH];
    inversion HG; subst; apply wf_ty_weaken; auto.
Qed.

(** * Judgments at an instance *)

Lemma wf_ty_inst phi Gamma A rho :
  wf_ty phi Gamma A -> sat rho phi -> wf_ty [] (dctx rho Gamma) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 judg_cof_le) _ _ _
    (proj1 (proj2 judg_dsubst) _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma has_ty_inst phi Gamma t A rho :
  has_ty phi Gamma t A -> sat rho phi ->
  has_ty [] (dctx rho Gamma) (tm_dsubst rho t) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _
    (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma ty_eq_inst phi Gamma A B rho :
  ty_eq phi Gamma A B -> sat rho phi ->
  ty_eq [] (dctx rho Gamma) (ty_dsubst rho A) (ty_dsubst rho B).
Proof.
  intros H Hs; exact (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _
    (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.

Lemma tm_eq_inst phi Gamma t u A rho :
  tm_eq phi Gamma t u A -> sat rho phi ->
  tm_eq [] (dctx rho Gamma) (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
Proof.
  intros H Hs; exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _
    (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H rho) _ (sat_le _ _ Hs)).
Qed.
