(** Stability of the judgments of C1b-SNe under substitution of
    dimension terms for dimension variables and under renaming of term
    variables.

    Source: Written here, following CartesianPaths.DimStability and
    CartesianPaths.Renaming (C1b), which follow Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, MSCS 31, 2021, §2.3 and §2.6; without
    cofibrations, and with no binder of term variables in the
    judgments.

    System: CartesianPaths_SNe. Layer: syntactic metatheory.
    Dependencies: CartesianPaths_SNe.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths_SNe Require Export Typing.
Import ListNotations.

(** * Contexts under a substitution of dimension terms *)

Lemma in_ctx_dsubst sigma Gamma n A :
  in_ctx Gamma n A -> in_ctx (map (ty_dsubst sigma) Gamma) n (ty_dsubst sigma A).
Proof. induction 1; simpl; rewrite ty_dsubst_ren; now constructor. Qed.

Lemma in_ctx_dshift_inv Gamma n B :
  in_ctx (dshift_ctx Gamma) n B ->
  exists A, in_ctx Gamma n A /\ B = ty_dshift A.
Proof.
  revert n B; induction Gamma as [|C Gamma IH]; intros n B H;
    inversion H; subst.
  - exists (ty_ren S C); split; [constructor | apply ty_ren_dshift].
  - destruct (IH _ _ H4) as [A' [HA ->]].
    exists (ty_ren S A'); split; [now constructor | apply ty_ren_dshift].
Qed.

Lemma dshift_ctx_dsubst sigma Gamma :
  dshift_ctx (map (ty_dsubst sigma) Gamma)
  = map (ty_dsubst (dup sigma)) (dshift_ctx Gamma).
Proof.
  unfold dshift_ctx; rewrite !map_map; apply map_ext; intros A.
  symmetry; apply ty_dsubst_up_shift.
Qed.

Lemma dup_0 sigma : dup sigma 0 = dvar 0.
Proof. reflexivity. Qed.

(** * Substitution of dimension terms *)

#[local] Hint Rewrite ty_dsubst_dsubst1 tm_dsubst_dsubst1 ty_dsubst_ren
  tm_dsubst_up_shift dshift_ctx_dsubst dup_0 : dnorm.

Ltac dnorm := repeat progress (cbn [map ty_dsubst tm_dsubst dsubst] in *;
  autorewrite with dnorm in *).

(** Instantiate every hypothesis at [σ], and those under a binder of a
    dimension at [dup σ]. *)
Ltac dprep sigma :=
  repeat match goal with
  | IH : forall s : nat -> dim, _ |- _ =>
      generalize (IH sigma) (IH (dup sigma)); clear IH
  end; intros; dnorm.

Theorem judg_dsubst :
  (forall Gamma, wf_ctx Gamma -> forall sigma,
     wf_ctx (map (ty_dsubst sigma) Gamma)) /\
  (forall Gamma A, wf_ty Gamma A -> forall sigma,
     wf_ty (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A)) /\
  (forall Gamma t A, has_ty Gamma t A -> forall sigma,
     has_ty (map (ty_dsubst sigma) Gamma) (tm_dsubst sigma t)
       (ty_dsubst sigma A)) /\
  (forall Gamma A B, ty_eq Gamma A B -> forall sigma,
     ty_eq (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A)
       (ty_dsubst sigma B)) /\
  (forall Gamma t u A, tm_eq Gamma t u A -> forall sigma,
     tm_eq (map (ty_dsubst sigma) Gamma) (tm_dsubst sigma t)
       (tm_dsubst sigma u) (ty_dsubst sigma A)).
Proof.
  apply judg_mut; intros; dprep sigma; [> eapply C_nil | eapply C_cons
  | eapply W_bool | eapply W_path | eapply T_var | eapply T_true
  | eapply T_false | eapply T_if | eapply T_plam | eapply T_papp
  | eapply T_conv | eapply TE_refl | eapply TE_sym | eapply TE_trans
  | eapply TE_path | eapply E_refl | eapply E_sym | eapply E_trans
  | eapply E_conv | eapply E_if | eapply E_plam | eapply E_papp
  | eapply E_if_true | eapply E_if_false | eapply E_path_beta
  | eapply E_path_eta | eapply E_papp0 | eapply E_papp1 ];
    dnorm; eauto using in_ctx_dsubst.
Qed.

Corollary wf_ctx_dsubst sigma Gamma :
  wf_ctx Gamma -> wf_ctx (map (ty_dsubst sigma) Gamma).
Proof. intros H; exact (proj1 judg_dsubst _ H sigma). Qed.

Corollary wf_ty_dsubst sigma Gamma A :
  wf_ty Gamma A -> wf_ty (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A).
Proof. intros H; exact (proj1 (proj2 judg_dsubst) _ _ H sigma). Qed.

Corollary has_ty_dsubst sigma Gamma t A :
  has_ty Gamma t A ->
  has_ty (map (ty_dsubst sigma) Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
Proof. intros H; exact (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ H sigma). Qed.

Corollary ty_eq_dsubst sigma Gamma A B :
  ty_eq Gamma A B ->
  ty_eq (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A) (ty_dsubst sigma B).
Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ H sigma). Qed.

Corollary tm_eq_dsubst sigma Gamma t u A :
  tm_eq Gamma t u A ->
  tm_eq (map (ty_dsubst sigma) Gamma) (tm_dsubst sigma t) (tm_dsubst sigma u)
    (ty_dsubst sigma A).
Proof. intros H; exact (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H sigma). Qed.

(** * Renaming of term variables *)

(** [ren_ok ξ Γ Δ]: [ξ] maps each variable of [Γ] to one of [Δ] of the
    renamed type. *)
Definition ren_ok (xi : nat -> nat) (Gamma Delta : list ty) : Prop :=
  forall n A, in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).

Lemma ren_ok_in xi Gamma Delta n A :
  ren_ok xi Gamma Delta -> in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).
Proof. intros H; apply H. Qed.

Lemma ren_ok_dshift xi Gamma Delta :
  ren_ok xi Gamma Delta -> ren_ok xi (dshift_ctx Gamma) (dshift_ctx Delta).
Proof.
  intros H n B Hn; apply in_ctx_dshift_inv in Hn; destruct Hn as [A [HA ->]].
  rewrite ty_ren_dshift; apply (in_ctx_dsubst dshift), H, HA.
Qed.

Lemma wf_ctx_dshift Delta : wf_ctx Delta -> wf_ctx (dshift_ctx Delta).
Proof. apply wf_ctx_dsubst. Qed.

(** The motive of [if] is weakened past its bound variable. *)
Lemma ty_ren_up_shift xi C :
  ty_ren (up_ren xi) (ty_ren S C) = ty_ren S (ty_ren xi C).
Proof. rewrite !ty_ren_comp; now apply ty_ren_ext. Qed.

#[local] Hint Resolve ren_ok_in ren_ok_dshift wf_ctx_dshift : ren.

#[local] Hint Rewrite ty_ren_dsubst1 tm_ren_dsubst1 ty_ren_dshift
  tm_ren_dshift ty_ren_up_shift : rnorm.

Ltac rnorm := repeat progress (cbn [ty_ren tm_ren] in *;
  autorewrite with rnorm in *).

(** Instantiate every induction hypothesis at [ξ] and [Δ], and under a
    binder of a dimension at the weakened [Δ]. *)
Ltac rprep xi Delta :=
  repeat match goal with
  | IH : forall (x : nat -> nat) (D : list ty), _ |- _ =>
      generalize (IH xi Delta) (IH xi (dshift_ctx Delta)); clear IH
  end; intros; rnorm.

Theorem judg_ren :
  (forall Gamma, wf_ctx Gamma -> True) /\
  (forall Gamma A, wf_ty Gamma A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx Delta -> wf_ty Delta (ty_ren xi A)) /\
  (forall Gamma t A, has_ty Gamma t A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx Delta ->
     has_ty Delta (tm_ren xi t) (ty_ren xi A)) /\
  (forall Gamma A B, ty_eq Gamma A B -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx Delta ->
     ty_eq Delta (ty_ren xi A) (ty_ren xi B)) /\
  (forall Gamma t u A, tm_eq Gamma t u A -> forall xi Delta,
     ren_ok xi Gamma Delta -> wf_ctx Delta ->
     tm_eq Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A)).
Proof.
  apply judg_mut; intros; try exact I; rprep xi Delta; [> eapply W_bool
  | eapply W_path | eapply T_var | eapply T_true | eapply T_false
  | eapply T_if | eapply T_plam | eapply T_papp | eapply T_conv
  | eapply TE_refl | eapply TE_sym | eapply TE_trans | eapply TE_path
  | eapply E_refl | eapply E_sym | eapply E_trans | eapply E_conv
  | eapply E_if | eapply E_plam | eapply E_papp | eapply E_if_true
  | eapply E_if_false | eapply E_path_beta | eapply E_path_eta
  | eapply E_papp0 | eapply E_papp1 ]; rnorm; eauto with ren.
Qed.

(** * Weakening by a term variable *)

Lemma ren_ok_shift Gamma B : ren_ok S Gamma (B :: Gamma).
Proof. intros n A H; now constructor. Qed.

Corollary wf_ty_weaken Gamma A B :
  wf_ty Gamma A -> wf_ctx (B :: Gamma) -> wf_ty (B :: Gamma) (ty_ren S A).
Proof.
  intros H HB; exact (proj1 (proj2 judg_ren) _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.

Corollary has_ty_weaken Gamma t A B :
  has_ty Gamma t A -> wf_ctx (B :: Gamma) ->
  has_ty (B :: Gamma) (tm_ren S t) (ty_ren S A).
Proof.
  intros H HB.
  exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.

Corollary ty_eq_weaken Gamma A A' B :
  ty_eq Gamma A A' -> wf_ctx (B :: Gamma) ->
  ty_eq (B :: Gamma) (ty_ren S A) (ty_ren S A').
Proof.
  intros H HB.
  exact (proj1 (proj2 (proj2 (proj2 judg_ren))) _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.

Corollary tm_eq_weaken Gamma t u A B :
  tm_eq Gamma t u A -> wf_ctx (B :: Gamma) ->
  tm_eq (B :: Gamma) (tm_ren S t) (tm_ren S u) (ty_ren S A).
Proof.
  intros H HB.
  exact (proj2 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ H _ _ (ren_ok_shift _ _) HB).
Qed.
