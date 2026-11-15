(** The lemmas of C5's uniqueness of the terms related to one normal
    form (NfOfUnique.v) on variables, families, Glue codes and identity
    types, and the closing steps of a case; equality from a system's
    clauses is NfOfClauses.v's. Part (n5c) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NfOfUnique.v and SysLaws.v
    (CartesianUniverses), with the lemmas of C5's identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NfOfClauses.
From Loquat.CartesianTarget Require Import NbeDistinct Presupposition.
Import ListNotations.

(** * Variables, families and Glue codes *)

Lemma in_ctx_fun Gamma n A B : in_ctx Gamma n A -> in_ctx Gamma n B -> A = B.
Proof.
  intros H; revert B; induction H as [| Gamma n A C H IH]; intros B' H'; inversion H'; subst;
    [reflexivity |]; now rewrite (IH _ ltac:(eassumption)).
Qed.

(** A variable's type, up to equality. *)
Lemma var_inv phi Gamma n B : has_ty phi Gamma (var n) B ->
  exists X, in_ctx Gamma n X /\ ty_eq phi Gamma X B.
Proof.
  intros H; remember (var n) as w eqn:E; induction H; inversion E; subst.
  - exists A; split; [assumption |].
    pose proof (T_var phi Gamma n A H H0) as Hv; exact (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hv)).
  - destruct (IHhas_ty eq_refl) as (X & Hn & EX).
    exists X; split; [exact Hn | now apply (TE_trans _ _ _ A)].
Qed.

(** An equality of instances of two equal families at equal terms. *)
Lemma ty_eq_subst1_both phi Gamma A B B' u u' :
  ty_eq phi (A :: Gamma) B B' -> tm_eq phi Gamma u u' A ->
  ty_eq phi Gamma (ty_subst1 u B) (ty_subst1 u' B').
Proof.
  intros EB Eu; pose proof (tm_eq_has_ty _ _ _ _ _ Eu) as [Hu Hu'].
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
  apply (TE_trans _ _ _ (ty_subst1 u' B)).
  - exact (ty_eq_subst1_arg _ _ _ _ _ _ HG (proj1 (ty_eq_wf_ty _ _ _ _ EB)) Hu Eu).
  - exact (ty_eq_subst1 _ _ _ _ _ _ HG EB Hu').
Qed.

(** A Glue code's parts at the level of its type. *)
Lemma cglue_inv_lvl Gamma c t f b l : has_ty [] Gamma (cglue c t f b) (TU l) ->
  has_ty [] Gamma b (TU l) /\ has_ty [c] Gamma t (TU l) /\
  has_ty [c] Gamma f (equiv (TEl t) (TEl b)).
Proof.
  assert (Hg : forall phi X, has_ty phi Gamma (cglue c t f b) X ->
    exists j, ty_eq phi Gamma (TU j) X /\ has_ty phi Gamma b (TU j) /\
      has_ty (c :: phi) Gamma t (TU j) /\ has_ty (c :: phi) Gamma f (equiv (TEl t) (TEl b))).
  { intros phi X HX; remember (cglue c t f b) as w eqn:E; induction HX; inversion E; subst.
    - destruct (IHHX eq_refl) as (j & Ej & R).
      exists j; split; [exact (TE_trans _ _ _ _ _ Ej H) | exact R].
    - exists l0; split; [apply TE_refl, W_U, (has_ty_wf_ctx _ _ _ _ HX1) | auto]. }
  intros H; destruct (Hg _ _ H) as (j & Ej & R); rewrite <- (ty_eq_U_level _ _ _ Ej); exact R.
Qed.

(** * Identity types *)

(** Singleton types at equal types and endpoints are equal. *)
Lemma ty_eq_singleton_both Gamma A A' a1 a1' :
  wf_ty [] Gamma A -> ty_eq [] Gamma A A' -> tm_eq [] Gamma a1 a1' A ->
  ty_eq [] Gamma (singleton A a1) (singleton A' a1').
Proof.
  intros HA E Ea; pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HD; unfold singleton.
  apply TE_sigma; [exact HA | exact E |]; apply TE_id.
  - now apply ty_eq_weaken.
  - apply Typing.E_refl, T_var; [exact HD | apply in_here].
  - exact (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_shift _ _) HD Ea).
Qed.

(** A point of a singleton type, from equal points and paths. *)
Lemma tm_eq_pair_id Gamma A a0 a0' a1 p p' :
  wf_ty [] Gamma A -> has_ty [] Gamma a1 A -> tm_eq [] Gamma a0 a0' A ->
  tm_eq [] Gamma p p' (TId A a0 a1) ->
  tm_eq [] Gamma (pair a0 p) (pair a0' p') (singleton A a1).
Proof.
  intros HA Ha1 E Ep; pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HA) HA) as HD.
  unfold singleton; apply E_pair; [exact HA | | exact E |].
  - apply W_id; [exact (wf_ty_weaken _ _ _ _ HA HD) | apply T_var; [exact HD | apply in_here] |].
    exact (has_ty_weaken _ _ _ _ _ Ha1 HD).
  - change (ty_subst1 a0 (TId (ty_ren S A) (var 0) (tm_ren S a1)))
      with (TId (ty_subst1 a0 (ty_ren S A)) a0 (tm_subst1 a0 (tm_ren S a1))).
    rewrite ty_subst1_shift, tm_subst1_shift; exact Ep.
Qed.

(** The centre of a singleton type at equal endpoints. *)
Lemma tm_eq_pair_refl Gamma A a1 a1' :
  wf_ty [] Gamma A -> tm_eq [] Gamma a1 a1' A ->
  tm_eq [] Gamma (pair a1 (trefl a1)) (pair a1' (trefl a1')) (singleton A a1).
Proof.
  intros HA Ea; pose proof (wf_ty_wf_ctx _ _ _ HA) as HG; pose proof (C_cons _ _ _ HG HA) as HD.
  destruct (tm_eq_has_ty _ _ _ _ _ Ea) as [Ha Ha'].
  unfold singleton; apply E_pair; [exact HA | | exact Ea |].
  - apply W_id; [exact (wf_ty_weaken _ _ _ _ HA HD) | apply T_var; [exact HD | apply in_here] |].
    exact (has_ty_weaken _ _ _ _ _ Ha HD).
  - change (ty_subst1 a1 (TId (ty_ren S A) (var 0) (tm_ren S a1)))
      with (TId (ty_subst1 a1 (ty_ren S A)) a1 (tm_subst1 a1 (tm_ren S a1))).
    rewrite ty_subst1_shift, tm_subst1_shift.
    assert (Hp : forall psi, incl [] psi ->
      has_ty psi Gamma (plam (tm_dshift a1)) (TPath (ty_dshift A) a1 a1)).
    { intros psi Hi; pose proof (has_ty_incl _ _ _ _ _ Ha Hi) as Hu.
      apply T_plam; [apply wf_ty_dshift, (wf_ty_incl _ _ _ _ HA Hi) | now apply has_ty_dshift | |];
        rewrite ty_dsubst1_shift, tm_dsubst1_shift; now apply Typing.E_refl. }
    unfold trefl; apply E_idpair; [exact (has_ty_trefl _ _ _ _ HA Ha) | split; apply entails_head | |].
    + apply E_plam; [apply Hp; intros x [] |].
      exact (tm_eq_dshift _ _ _ _ _ Ea).
    + apply Typing.E_refl, Hp; intros x [].
Qed.

(** * The closing steps of a case *)

(** The second term's equality with its root, and its type's. *)
Lemma ne_close Gamma u1 w0 u2 A1 A0 A2 :
  tm_eq [] Gamma u1 w0 A1 -> ty_eq [] Gamma A1 A0 -> tm_eq [] Gamma w0 u2 A0 ->
  ty_eq [] Gamma A0 A2 -> tm_eq [] Gamma u1 u2 A1 /\ ty_eq [] Gamma A1 A2.
Proof.
  intros E1 EA E2 EA'; split; [| exact (TE_trans _ _ _ _ _ EA EA')].
  exact (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E2 (TE_sym _ _ _ _ EA))).
Qed.

(** A term's equality with its second, through a root and a
    congruence. *)
Lemma nf_close Gamma u1 c1 c2 w0 u2 A :
  tm_eq [] Gamma u1 c1 A -> tm_eq [] Gamma c1 c2 A -> tm_eq [] Gamma w0 c2 A ->
  tm_eq [] Gamma w0 u2 A -> tm_eq [] Gamma u1 u2 A.
Proof.
  intros E1 E2 E3 E4; apply (E_trans _ _ _ _ _ _ E1), (E_trans _ _ _ _ _ _ E2).
  exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ E3) E4).
Qed.

(** A related term at the type its derivation converts to. *)
Lemma nf_of_conv_ty Gamma A A' u t : nf_of Gamma A u t -> ty_eq [] Gamma A A' -> nf_of Gamma A' u t.
Proof.
  intros H E; exact (nf_conv _ _ _ _ _ _ H (Typing.E_refl _ _ _ _ (nf_of_typed _ _ _ _ H)) E).
Qed.

(** * Examples *)

(** The type of a context's variable is its entry. *)
Example var_inv_bool : exists X, in_ctx [TBool] 0 X /\ ty_eq [] [TBool] X TBool.
Proof.
  apply (var_inv [] [TBool] 0 TBool), (T_var _ _ _ TBool); [| apply in_here].
  apply C_cons; [apply C_nil | apply W_bool, C_nil].
Qed.
