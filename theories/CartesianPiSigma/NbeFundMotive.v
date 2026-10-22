(** The motives of the fundamental lemma of C1c's completeness model
    (NbeFundamental.v), and their laws. A context is valid entry by
    entry ([cvctx]); an equality of terms, and a typing, holds in the
    semantic judgments at every substitution of dimensions, with its
    type valid there and in its components ([cv_eq], [ckv] of
    NbeKanLine.v); an equality of types gives [ckva] (NbeValid.v). A
    typing also carries the premises of a split ([csplit_coh]) and of a
    composition ([ccom_coh]), which the rules reading a split or a
    composition ask and their typing premise does not give. The
    tactics at the end instantiate the motives of a rule's premises at
    a substitution of dimensions, as DimStability.v's [dprep] does.

    Source: Written here, following C1b's NbeFundamental.v
    (CartesianPaths), whose typing yields [split_coh] and [com_coh], and
    Hu, Jang and Pientka, Normalization by evaluation for modal
    dependent type theory, JFP 33, 2023, §6.4, Theorem 6.7
    (fundamental), p. 29, as C1b's file cites it.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeValid, CartesianPiSigma.NbeSemForm,
    CartesianPiSigma.ContextLaws, CartesianPiSigma.SyntaxLaws,
    CartesianPiSigma.Induction, CartesianInterval.Entailment,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianInterval Require Import Entailment.
From Loquat.CartesianPiSigma Require Export NbeValid.
From Loquat.CartesianPiSigma Require Import NbeSemForm ContextLaws SyntaxLaws Induction.
Import ListNotations.

(** * The motives *)

Fixpoint cvctx (phi : list cof) (Gamma : list ty) : Prop :=
  match Gamma with
  | [] => True
  | A :: Gamma => cvctx phi Gamma /\ ckv phi Gamma A A
  end.

Definition cv_eq (phi : list cof) (Gamma : list ty) (t u : tm) (A : ty) : Prop :=
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t)
     (tm_dsubst zeta u) (ty_dsubst zeta A)) /\
  ckv phi Gamma A A.

Notation cv_has phi Gamma t A := (cv_eq phi Gamma t t A).

(** The premises of [T_split] that [E_split] and [E_split_r] read. *)
Definition csplit_coh (phi : list cof) (Gamma : list ty) (e : tm) (A : ty) : Prop :=
  forall a t b u, e = tsplit a t b u ->
  entails phi (cor a b) /\ cv_has (b :: phi) Gamma u A /\ cv_eq (b :: a :: phi) Gamma t u A.

(** The premises of [T_com] that the rules of composition read. *)
Definition ccom_coh (phi : list cof) (Gamma : list ty) (e : tm) : Prop :=
  forall A r r' a t b, e = com A r r' a t b ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) A A /\
  cv_has (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A /\
  cv_has phi Gamma b (ty_dsubst1 r A) /\ cv_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A).

Definition cv_typing (phi : list cof) (Gamma : list ty) (t : tm) (A : ty) : Prop :=
  cv_has phi Gamma t A /\ csplit_coh phi Gamma t A /\ ccom_coh phi Gamma t.

(** A typing of a term that is neither a split nor a composition. *)
Lemma cv_typing_intro phi Gamma t A : cv_has phi Gamma t A ->
  (forall a t1 b u, t <> tsplit a t1 b u) -> (forall B r r' a t1 b, t <> com B r r' a t1 b) ->
  cv_typing phi Gamma t A.
Proof.
  intros H Hs Hc; split; [exact H | split].
  - intros a t1 b u E; destruct (Hs _ _ _ _ E).
  - intros B r r' a t1 b E; destruct (Hc _ _ _ _ _ _ E).
Qed.

(** * The components of a valid pair *)

Lemma ckv_pi_inv phi Gamma A A' B B' : ckv phi Gamma (TPi A B) (TPi A' B') ->
  ckv phi Gamma A A' /\ ckv phi (A :: Gamma) B B'.
Proof. intros (_ & K); exact K. Qed.

Lemma ckv_sigma_inv phi Gamma A A' B B' : ckv phi Gamma (TSigma A B) (TSigma A' B') ->
  ckv phi Gamma A A' /\ ckv phi (A :: Gamma) B B'.
Proof. intros (_ & K); exact K. Qed.

Lemma ckv_path_inv phi Gamma A A' a0 a0' a1 a1' : ckv phi Gamma (TPath A a0 a1) (TPath A' a0' a1') ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) A A'.
Proof. intros (_ & K); exact K. Qed.

(** * Contexts *)

Lemma cvctx_csem phi Gamma : cvctx phi Gamma ->
  forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma).
Proof.
  induction Gamma as [| A Gamma IH]; intros H zeta; [apply csem_ctx_nil |].
  destruct H as (HG & HA).
  exact (csem_ctx_cons _ _ _ (IH HG zeta) (csem_ty_wf_l _ _ _ _ (ckv_dc _ _ _ _ HA zeta))).
Qed.

Lemma cvctx_var phi Gamma n A : cvctx phi Gamma -> in_ctx Gamma n A -> ckv phi Gamma A A.
Proof.
  intros H Hin; revert H; induction Hin as [Gamma B | Gamma A B n Hin IH]; intros (HG & HB);
    refine (ckv_wk _ _ _ _ _ (fun zeta => csem_ty_wf_l _ _ _ _ (ckv_dc _ _ _ _ HB zeta)) _);
    [exact HB | exact (IH HG)].
Qed.

(** * Weakening of hypotheses *)

Lemma cof_le_csubst psi phi zeta : Stability.cof_le psi phi ->
  Stability.cof_le (map (csubst zeta) psi) (map (csubst zeta) phi).
Proof.
  intros H c Hc; apply in_map_iff in Hc; destruct Hc as (c0 & <- & Hc).
  exact (Stability.entails_subst _ _ (H _ Hc) zeta).
Qed.

Lemma ckv_le A : forall psi phi Gamma A', Stability.cof_le psi phi ->
  ckv phi Gamma A A' -> ckv psi Gamma A A'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1]; intros psi phi Gamma A' Hle HK;
    pose proof (ckv_dc _ _ _ _ HK) as H; destruct HK as (_ & K);
    (split; [intros zeta; exact (csem_ty_le _ _ _ _ _ (cof_le_csubst _ _ zeta Hle) (H zeta)) |]);
    destruct A'; simpl in K |- *; try contradiction; try exact I.
  1, 2: split; [exact (IHA _ _ _ _ Hle (proj1 K)) | exact (IHB _ _ _ _ Hle (proj2 K))].
  exact (IHA _ _ _ _ (Stability.cof_le_shift _ _ Hle) K).
Qed.

Lemma ckva_le psi phi Gamma A A' : Stability.cof_le psi phi ->
  ckva phi Gamma A A' -> ckva psi Gamma A A'.
Proof.
  intros Hle [H | H]; [left; exact (Stability.entails_le _ _ _ H Hle) |].
  right; exact (ckv_le _ _ _ _ _ Hle H).
Qed.

(** * Equalities of terms *)

(** Anything holds under absurd hypotheses. *)
Lemma cv_eq_absurd phi Gamma t u A : entails phi cbot -> cv_eq phi Gamma t u A.
Proof.
  intros Hb; split; [| exact (ckv_absurd_self _ _ _ Hb)]; intros zeta.
  pose proof (Stability.entails_subst _ _ Hb zeta) as Hz.
  exact (csem_tm_absurd _ _ _ _ _ (csem_ctx_absurd _ _ Hz) Hz).
Qed.

Lemma csem_tm_l phi Gamma t u A : csem_tm_eq phi Gamma t u A -> csem_has_ty phi Gamma t A.
Proof. intros H; exact (csem_tm_trans _ _ _ _ _ _ H (csem_tm_sym _ _ _ _ _ H)). Qed.

Lemma cv_eq_l phi Gamma t u A : cv_eq phi Gamma t u A -> cv_has phi Gamma t A.
Proof. intros (H & K); split; [intros zeta; exact (csem_tm_l _ _ _ _ _ (H zeta)) | exact K]. Qed.

Lemma cv_eq_sym phi Gamma t u A : cv_eq phi Gamma t u A -> cv_eq phi Gamma u t A.
Proof. intros (H & K); split; [intros zeta; exact (csem_tm_sym _ _ _ _ _ (H zeta)) | exact K]. Qed.

Lemma cv_eq_trans phi Gamma t u v A : cv_eq phi Gamma t u A -> cv_eq phi Gamma u v A ->
  cv_eq phi Gamma t v A.
Proof.
  intros (H & K) (H' & _); split; [intros zeta; exact (csem_tm_trans _ _ _ _ _ _ (H zeta) (H' zeta)) |].
  exact K.
Qed.

(** Conversion, under stronger hypotheses. *)
Lemma cv_eq_conv psi phi Gamma t u A B : Stability.cof_le psi phi -> ckva phi Gamma A B ->
  cv_eq psi Gamma t u A -> cv_eq psi Gamma t u B.
Proof.
  intros Hle HAB H; pose proof (ckva_le _ _ _ _ _ Hle HAB) as [Hb | K];
    [exact (cv_eq_absurd _ _ _ _ _ Hb) |].
  destruct H as (H & _); split; [| exact (ckv_r _ _ _ _ K)]; intros zeta.
  exact (csem_tm_conv _ _ _ _ _ _ (H zeta) (ckv_dc _ _ _ _ K zeta)).
Qed.

Lemma csplit_coh_conv phi Gamma t A B : ckva phi Gamma A B ->
  csplit_coh phi Gamma t A -> csplit_coh phi Gamma t B.
Proof.
  intros HAB H a t1 b u E; destruct (H _ _ _ _ E) as (Hab & Hu & Htu).
  split; [exact Hab | split].
  - exact (cv_eq_conv _ _ _ _ _ _ _ (Stability.cof_le_tl _ _) HAB Hu).
  - exact (cv_eq_conv _ _ _ _ _ _ _ (Stability.cof_le_tl2 _ _ _) HAB Htu).
Qed.

Lemma cv_typing_conv phi Gamma t A B : ckva phi Gamma A B ->
  cv_typing phi Gamma t A -> cv_typing phi Gamma t B.
Proof.
  intros HAB (H & Hs & Hc); split; [| split; [exact (csplit_coh_conv _ _ _ _ _ HAB Hs) | exact Hc]].
  exact (cv_eq_conv _ _ _ _ _ _ _ (Stability.cof_le_refl _) HAB H).
Qed.

(** * Instances at a substitution of dimensions *)

(** The normal forms of DimStability.v, as a database of their own. *)
#[export] Hint Rewrite ty_dsubst_dsubst1 tm_dsubst_dsubst1 ty_dsubst_subst1
  tm_dsubst_subst1 ty_dsubst_ren tm_dsubst_ren tm_dsubst_up_shift
  tm_dsubst_com_pi tm_dsubst_com_sigma tm_dsubst_com_path csubst_up_shift dsubst_up_shift
  cshift_ctx_dsubst dshift_ctx_dsubst dup_0 : cdnorm.

Ltac cdnorm := repeat progress (cbn [map ty_dsubst tm_dsubst csubst dsubst] in *;
  autorewrite with cdnorm in *).

(** Keep the semantic part of each motive, read a valid pair as its
    equality at every substitution of dimensions, then instantiate
    every hypothesis at [σ], and those under a binder of a dimension at
    [dup σ]. *)
Ltac cprep sigma :=
  repeat match goal with
  | H : cv_typing _ _ _ _ |- _ => destruct H as (H & _ & _)
  | H : cv_eq _ _ _ _ _ |- _ => destruct H as (H & _)
  | K : ckv _ _ _ _ |- _ => pose proof (ckv_dc _ _ _ _ K); clear K
  | H : cvctx _ _ |- _ => pose proof (cvctx_csem _ _ H); clear H
  end;
  repeat match goal with
  | IH : forall s : nat -> dim, _ |- _ =>
      generalize (IH sigma) (IH (dup sigma)); clear IH
  | H : entails _ _ |- _ => generalize (Stability.entails_subst _ _ H sigma); clear H
  end; intros; cdnorm.

(** The semantic part of a case: instantiate, apply the rule. *)
Ltac csem rule := let zeta := fresh "zeta" in
  intros zeta; cprep zeta; eapply rule; cdnorm; eauto.

Ltac ctyping := apply cv_typing_intro; [| intros * E; discriminate E ..].

(** The composition's line, valid at every substitution of
    dimensions. *)
Lemma ckv_dc_line phi Gamma A A' : ckv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  forall zeta, ckv (map (csubst (dup zeta)) (cshift_ctx phi)) (dctx (dup zeta) (dshift_ctx Gamma))
    (ty_dsubst (dup zeta) A) (ty_dsubst (dup zeta) A').
Proof. intros K zeta; exact (ckv_dsubst _ _ _ _ _ K). Qed.
