(** The rules of C1b's judgments for path types, in the semantic
    judgments of NbeSemantic.v: formation and its congruence,
    abstraction and application with their congruences, β, η and the
    endpoints of an application.

    Source: Written here, following CartesianPaths_SNe's Completeness.v
    (C1b-SNe), whose source is Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4
    (Theorem 6.7, p. 29). Departure from C1b-SNe: the congruence of
    formation compares the shapes of the two lines only at a stage that
    satisfies the hypotheses (NbeSemantic.v), so it is read one stage
    at a time.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeSemantic, CartesianPaths.NbeCom,
    CartesianPaths.Fundamental, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export NbeSemantic.
From Loquat.CartesianPaths Require Import NbeCom Fundamental.
Import ListNotations.

(** * Under a binder of a dimension *)

Lemma nbe_env_dshift phi Gamma rho delta sigma r :
  nbe_env phi Gamma rho delta ->
  nbe_env (cshift_ctx phi) (dshift_ctx Gamma) (venv sigma rho)
    (dscons r (dcomp sigma delta)).
Proof.
  intros [Hg Hn]; split; [apply nbe_good_dshift, Hg | apply nbe_natural_dshift; [apply Hg | exact Hn]].
Qed.

Lemma sat_line phi sigma delta r :
  Fundamental.sat (dcomp sigma delta) phi ->
  Fundamental.sat (dcomp dvar (dscons r (dcomp sigma delta))) (cshift_ctx phi).
Proof. intros H; eapply sat_seq; [apply seq_sym, dcomp_id_l | apply sat_shift, H]. Qed.

(** The line of a type, read at the stage of its binder. *)
Lemma sem_line phi Gamma A rho delta sigma r :
  sem_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> nbe_env phi Gamma rho delta ->
  Fundamental.sat (dcomp sigma delta) phi ->
  rwf (shape_of A) (evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar) /\
  forall tau, tnat (shape_of A) tau
    (evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
    (evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) tau).
Proof.
  intros HA Hg Hs; pose proof (sat_line _ _ _ r Hs) as Hl.
  destruct (HA _ _ (nbe_env_dshift _ _ _ _ sigma r Hg)) as [W N].
  split; [exact (W _ Hl) | intros tau].
  eapply tnat_rteq; [apply (N _ tau Hl) | apply rteq_refl |].
  apply evalty_ext; [apply erel_venv; [apply Hg | apply seq_refl] | apply seq_refl
    | apply dcomp_id_r].
Qed.

(** The body of an abstraction, read at the stage of its binder. *)
Lemma sem_body phi Gamma t A rho delta sigma r :
  sem_has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A -> nbe_env phi Gamma rho delta ->
  Fundamental.sat (dcomp sigma delta) phi ->
  rtyped (shape_of A) (evalty A (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
    (eval t (venv sigma rho) (dscons r (dcomp sigma delta)) dvar) /\
  forall tau, rnat (shape_of A) tau
    (eval t (venv sigma rho) (dscons r (dcomp sigma delta)) dvar)
    (eval t (venv sigma rho) (dscons r (dcomp sigma delta)) tau).
Proof.
  intros Ht Hg Hs; pose proof (sat_line _ _ _ r Hs) as Hl.
  destruct (Ht _ _ (nbe_env_dshift _ _ _ _ sigma r Hg)) as [T N].
  split; [exact (T _ Hl) | intros tau].
  eapply rnat_req; [apply (N _ tau Hl) | apply req_refl |].
  apply eval_ext; [apply erel_venv; [apply Hg | apply seq_refl] | apply seq_refl
    | apply dcomp_id_r].
Qed.

(** A type may be read well formed and natural one stage that
    satisfies [φ] at a time. *)
Lemma sem_ty_pointwise phi delta A rho :
  (forall sigma, Fundamental.sat (dcomp sigma delta) phi -> sem_ty phi delta A rho) ->
  sem_ty phi delta A rho.
Proof.
  intros H; split; [intros sigma Hs | intros sigma tau Hs]; apply (H _ Hs); exact Hs.
Qed.

(** * Formation *)

Lemma sem_ty_path phi Gamma A a0 a1 rho delta :
  sem_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A -> nbe_env phi Gamma rho delta ->
  sem_tm phi delta a0 (ty_dsubst1 d0 A) rho -> sem_tm phi delta a1 (ty_dsubst1 d1 A) rho ->
  sem_ty phi delta (TPath A a0 a1) rho.
Proof.
  intros HA Hg [T0 N0] [T1 N1].
  unfold ty_dsubst1 in T0, T1, N0, N1; rewrite shape_of_dsubst in T0, T1, N0, N1.
  split.
  - apply sem_wf_path; [apply Hg | | exact T0 | exact T1].
    intros sigma r Hs; exact (proj1 (sem_line _ _ _ _ _ _ r HA Hg Hs)).
  - apply tnat_path; [apply Hg | | exact N0 | exact N1].
    intros sigma r tau Hs; exact (proj2 (sem_line _ _ _ _ _ _ r HA Hg Hs) tau).
Qed.

Lemma fund_W_path phi Gamma A a0 a1 :
  sem_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  sem_has_ty phi Gamma a0 (ty_dsubst1 d0 A) -> sem_has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
  sem_wf_ty phi Gamma (TPath A a0 a1).
Proof.
  intros HA H0 H1 rho delta Hg; apply (sem_ty_path _ Gamma); [exact HA | exact Hg | apply H0, Hg
    | apply H1, Hg].
Qed.

Lemma fund_TE_path phi Gamma A A' a0 a0' a1 a1' :
  sem_ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  sem_tm_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) ->
  sem_tm_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
  sem_ty_eq phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros HA H0 H1 rho delta Hg.
  destruct (H0 _ _ Hg) as (T0 & T0' & E0), (H1 _ _ Hg) as (T1 & T1' & E1).
  assert (HL : sem_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A)
    by (intros ? ? H; apply (HA _ _ H)).
  assert (HL' : sem_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A')
    by (intros ? ? H; apply (HA _ _ H)).
  (* The endpoints' types, at the lines of [A] and [A']. *)
  assert (EL : forall r sigma, Fundamental.sat (dcomp sigma delta) phi ->
    rteq (evalty (ty_dsubst1 r A) rho delta sigma) (evalty (ty_dsubst1 r A') rho delta sigma)).
  { intros r sigma Hs; eapply rteq_trans; [apply evalty_dsubst1, Hg |].
    eapply rteq_trans; [| apply rteq_sym, evalty_dsubst1, Hg].
    apply (HA _ _ (nbe_env_dshift _ _ _ _ sigma _ Hg)), sat_line, Hs. }
  split; [| split]; [apply (sem_ty_path _ Gamma); auto | |].
  - (* The second type, one satisfying stage at a time, where the
       lines of [A] and [A'] have one shape. *)
    apply sem_ty_pointwise; intros sigma Hs.
    destruct (HA _ _ (nbe_env_dshift _ _ _ _ sigma d0 Hg)) as (WA & WA' & E).
    pose proof (sat_line _ _ _ d0 Hs) as Hl.
    pose proof (sem_ty_shape _ _ _ _ _ _ WA WA' Hl (E _ Hl)) as SA.
    assert (Hend : forall r a, sem_tm phi delta a (ty_dsubst1 r A) rho ->
      sem_tm phi delta a (ty_dsubst1 r A') rho).
    { intros r a [Ta Na]; unfold sem_tm, ty_dsubst1 in *; rewrite shape_of_dsubst in *.
      rewrite <- SA; split; [eapply typed_conv; [exact Ta | apply EL] | exact Na]. }
    apply (sem_ty_path _ Gamma); [exact HL' | exact Hg | apply Hend, T0' | apply Hend, T1'].
  - intros sigma Hs; simpl; split; [| split; [apply E0, Hs | apply E1, Hs]].
    intros r; apply (HA _ _ (nbe_env_dshift _ _ _ _ sigma r Hg)), sat_line, Hs.
Qed.

(** * Abstraction and application *)

Lemma fund_T_plam phi Gamma A t a0 a1 :
  sem_has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  sem_tm_eq phi Gamma (tm_dsubst1 d0 t) a0 (ty_dsubst1 d0 A) ->
  sem_tm_eq phi Gamma (tm_dsubst1 d1 t) a1 (ty_dsubst1 d1 A) ->
  sem_has_ty phi Gamma (plam t) (TPath A a0 a1).
Proof.
  intros Ht H0 H1 rho delta Hg; split.
  - apply sem_plam; [apply Hg | | apply (H0 _ _ Hg) | apply (H1 _ _ Hg)].
    intros sigma r Hs; exact (proj1 (sem_body _ _ _ _ _ _ _ r Ht Hg Hs)).
  - apply nat_plam; [apply Hg |].
    intros sigma r tau Hs; exact (proj2 (sem_body _ _ _ _ _ _ _ r Ht Hg Hs) tau).
Qed.

Lemma sem_tm_papp phi delta A a0 a1 t r rho :
  erel rho rho -> sem_tm phi delta t (TPath A a0 a1) rho ->
  sem_tm phi delta (papp t r) (ty_dsubst1 r A) rho.
Proof.
  intros He [Tt Nt]; split; [exact (sem_papp _ _ _ _ _ r _ _ He Tt) |].
  unfold ty_dsubst1; rewrite shape_of_dsubst; exact (nat_papp _ _ _ _ _ r _ Tt Nt).
Qed.

Lemma fund_T_papp phi Gamma A a0 a1 t r :
  sem_has_ty phi Gamma t (TPath A a0 a1) -> sem_has_ty phi Gamma (papp t r) (ty_dsubst1 r A).
Proof. intros Ht rho delta Hg; apply (sem_tm_papp _ _ _ a0 a1); [apply Hg | apply Ht, Hg]. Qed.

Lemma fund_E_plam phi Gamma A t t' a0 a1 :
  sem_has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  sem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
  sem_tm_eq phi Gamma (plam t) (plam t') (TPath A a0 a1).
Proof.
  intros Hp Ht; apply sem_tm_eq_intro; [exact Hp |].
  intros rho delta Hg sigma Hs; simpl; intros r.
  apply (Ht _ _ (nbe_env_dshift _ _ _ _ sigma r Hg)), sat_line, Hs.
Qed.

Lemma fund_E_papp phi Gamma A a0 a1 t t' r r' :
  sem_tm_eq phi Gamma t t' (TPath A a0 a1) -> entails phi (ceq r r') ->
  sem_tm_eq phi Gamma (papp t r) (papp t' r') (ty_dsubst1 r A).
Proof.
  intros Ht Hr; apply sem_tm_eq_intro; [apply (fund_T_papp _ _ _ a0 a1); intros ? ? Hg; apply (Ht _ _ Hg) |].
  intros rho delta Hg sigma Hs; simpl; rewrite (stage_dim_eq _ _ _ _ _ Hs Hr).
  apply rapp_req, (Ht _ _ Hg), Hs.
Qed.

(** * Equations *)

Lemma fund_E_path_beta phi Gamma A a0 a1 t r :
  sem_has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  sem_tm_eq phi Gamma (papp (plam t) r) (tm_dsubst1 r t) (ty_dsubst1 r A).
Proof.
  intros Hp; apply sem_tm_eq_intro; [apply (fund_T_papp _ _ _ a0 a1), Hp |].
  intros rho delta Hg sigma _; apply req_sym, eval_dsubst1, Hg.
Qed.

Lemma fund_E_path_eta phi Gamma A a0 a1 t :
  sem_has_ty phi Gamma t (TPath A a0 a1) ->
  sem_tm_eq phi Gamma t (plam (papp (tm_dshift t) (dvar 0))) (TPath A a0 a1).
Proof.
  intros Ht; apply sem_tm_eq_intro; [exact Ht |].
  intros rho delta Hg sigma Hs; apply (sem_eta phi A a0 a1); [apply Hg | exact Hs | apply Ht, Hg].
Qed.

Lemma fund_E_papp0 phi Gamma A a0 a1 t :
  sem_has_ty phi Gamma t (TPath A a0 a1) ->
  sem_tm_eq phi Gamma (papp t d0) a0 (ty_dsubst1 d0 A).
Proof.
  intros Ht; apply sem_tm_eq_intro; [apply (fund_T_papp _ _ _ a0 a1), Ht |].
  intros rho delta Hg sigma Hs; pose proof (proj1 (Ht _ _ Hg) _ Hs) as T; simpl in T |- *.
  destruct (eval t rho delta sigma) as [| f]; [contradiction | apply T].
Qed.

Lemma fund_E_papp1 phi Gamma A a0 a1 t :
  sem_has_ty phi Gamma t (TPath A a0 a1) ->
  sem_tm_eq phi Gamma (papp t d1) a1 (ty_dsubst1 d1 A).
Proof.
  intros Ht; apply sem_tm_eq_intro; [apply (fund_T_papp _ _ _ a0 a1), Ht |].
  intros rho delta Hg sigma Hs; pose proof (proj1 (Ht _ _ Hg) _ Hs) as T; simpl in T |- *.
  destruct (eval t rho delta sigma) as [| f]; [contradiction | apply T].
Qed.
