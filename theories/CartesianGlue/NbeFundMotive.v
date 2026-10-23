(** The motives of the fundamental lemma of C2's completeness model,
    and their laws. A context is valid entry by entry ([cvctx]); an
    equality of terms, and a typing, holds in the semantic judgments at
    every substitution of dimensions, with its type valid there and in
    its components ([cv_eq], [ckv] of NbeKanValid.v); a typing also
    carries the premises of a split ([csplit_coh]) and of a composition
    ([ccom_coh]), as in C1c. A well-formed type is valid, and a Glue
    type also carries its parts ([cglue_coh]): [ckv] drops them where
    the cofibration holds under [φ], and the equation of composition
    at a Glue line (NbeSemComGlue.v) reads them, so the motive of the
    composition's line keeps them. An equality of types is semantic at
    every substitution of dimensions with the Kan predicate of the pair
    there ([csv], [ckanv] of NbeKanLineEq.v), and both sides valid
    ([cv_tyeq]): the motive chosen on 2026-10-23 (backlog), since
    [ckv] of a pair is not closed under [TE_split]. The tactics at the
    end instantiate the motives of a rule's premises at a substitution
    of dimensions, ending with DimStability.v's [dprep].

    Source: Written here, following C1c's NbeFundMotive.v
    (CartesianPiSigma), which follows C1b's NbeFundamental.v
    (CartesianPaths) and Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4,
    Theorem 6.7 (fundamental), p. 29, published version.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeValidForm, CartesianGlue.NbeKanLineEq,
    CartesianGlue.NbeValidSubst, CartesianGlue.DimStability,
    CartesianInterval.Entailment, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianInterval Require Import Entailment.
From Loquat.CartesianGlue Require Export NbeValidForm NbeKanLineEq.
From Loquat.CartesianGlue Require Import NbeValidSubst DimStability.
Import ListNotations.

(** * The motives *)

Fixpoint cvctx (phi : list cof) (Gamma : list ty) : Prop :=
  match Gamma with
  | [] => True
  | A :: Gamma => cvctx phi Gamma /\ ckv phi Gamma A A
  end.

(** The parts of a Glue type, valid at every substitution of
    dimensions. *)
Definition cglue_coh (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  forall a T f B, A = TGlue a T f B ->
  ckv (a :: phi) Gamma T T /\ ckv phi Gamma B B /\
  (forall zeta, csem_tm_eq (map (csubst zeta) (a :: phi)) (dctx zeta Gamma)
     (tm_dsubst zeta f) (tm_dsubst zeta f) (ty_dsubst zeta (equiv T B))).

Definition cv_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  ckv phi Gamma A A /\ cglue_coh phi Gamma A.

Definition cv_tyeq (phi : list cof) (Gamma : list ty) (A A' : ty) : Prop :=
  csv phi Gamma A A' /\ ckanv phi Gamma A A' /\ ckv phi Gamma A A /\ ckv phi Gamma A' A'.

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
  cv_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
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

(** A type that is no Glue type has no parts to carry. *)
Lemma cv_ty_intro phi Gamma A : ckv phi Gamma A A ->
  (forall a T f B, A <> TGlue a T f B) -> cv_ty phi Gamma A.
Proof. intros K H; split; [exact K |]; intros a T f B E; destruct (H _ _ _ _ E). Qed.

(** A Glue type from its parts. *)
Lemma cv_ty_glue phi Gamma a T f B : ckv (a :: phi) Gamma T T -> ckv phi Gamma B B ->
  (forall zeta, csem_tm_eq (map (csubst zeta) (a :: phi)) (dctx zeta Gamma)
     (tm_dsubst zeta f) (tm_dsubst zeta f) (ty_dsubst zeta (equiv T B))) ->
  cv_ty phi Gamma (TGlue a T f B).
Proof.
  intros HT HB Hf; split.
  - exact (ckv_glue _ _ _ _ _ _ _ _ _ _ (entails_head _ _) (entails_head _ _) HT HB Hf).
  - intros a1 T1 f1 B1 E; injection E as <- <- <- <-; exact (conj HT (conj HB Hf)).
Qed.

(** * Contexts *)

Lemma cvctx_csem phi Gamma : cvctx phi Gamma ->
  forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma).
Proof.
  induction Gamma as [| A Gamma IH]; intros H zeta; [apply csem_ctx_nil |].
  destruct H as (HG & HA).
  exact (csem_ctx_cons _ _ _ (IH HG zeta) (csem_ty_wf_l _ _ _ _ (ckv_csv _ _ _ _ HA zeta))).
Qed.

Lemma cvctx_var phi Gamma n A : cvctx phi Gamma -> in_ctx Gamma n A -> ckv phi Gamma A A.
Proof.
  intros H Hin; revert H; induction Hin as [Gamma B | Gamma A B n Hin IH]; intros (HG & HB);
    refine (ckv_wk _ _ _ _ _ (fun zeta => csem_ty_wf_l _ _ _ _ (ckv_csv _ _ _ _ HB zeta)) _);
    [exact HB | exact (IH HG)].
Qed.

(** * Equalities of types *)

Lemma cv_tyeq_refl phi Gamma A : ckv phi Gamma A A -> cv_tyeq phi Gamma A A.
Proof. intros K; exact (conj (ckv_csv _ _ _ _ K) (conj (ckanv_ckv _ _ _ _ K) (conj K K))). Qed.

Lemma cv_tyeq_sym phi Gamma A A' : cv_tyeq phi Gamma A A' -> cv_tyeq phi Gamma A' A.
Proof.
  intros (H & K & KA & KA'); exact (conj (csv_sym _ _ _ _ H) (conj (ckanv_sym _ _ _ _ H K) (conj KA' KA))).
Qed.

Lemma cv_tyeq_trans phi Gamma A A' A'' : cv_tyeq phi Gamma A A' -> cv_tyeq phi Gamma A' A'' ->
  cv_tyeq phi Gamma A A''.
Proof.
  intros (H & K & KA & _) (H' & K' & _ & KA''); split; [exact (csv_trans _ _ _ _ _ H H') |].
  exact (conj (ckanv_trans _ _ _ _ _ H K K') (conj KA KA'')).
Qed.

(** Splits and absurd hypotheses, given both sides valid. *)
Lemma cv_tyeq_split phi Gamma A A' a b : entails phi (cor a b) ->
  ckv phi Gamma A A -> ckv phi Gamma A' A' ->
  cv_tyeq (a :: phi) Gamma A A' -> cv_tyeq (b :: phi) Gamma A A' -> cv_tyeq phi Gamma A A'.
Proof.
  intros Hab KA KA' (Ha & Ka & _) (Hb & Kb & _); split; [| exact (conj (ckanv_split _ _ _ _ _ _ Hab Ka Kb) (conj KA KA'))].
  intros zeta; exact (csem_ty_split _ _ _ _ _ _ (proj1 (ckv_csv _ _ _ _ KA zeta))
    (Stability.entails_subst _ _ Hab zeta) (Ha zeta) (Hb zeta)).
Qed.

Lemma cv_tyeq_absurd phi Gamma A A' : entails phi cbot ->
  ckv phi Gamma A A -> ckv phi Gamma A' A' -> cv_tyeq phi Gamma A A'.
Proof.
  intros Hb KA KA'; split; [| exact (conj (ckanv_absurd _ _ _ _ Hb) (conj KA KA'))].
  intros zeta; exact (csem_ty_absurd _ _ _ _ (proj1 (ckv_csv _ _ _ _ KA zeta))
    (Stability.entails_subst _ _ Hb zeta)).
Qed.

Lemma cv_tyeq_le psi phi Gamma A A' : Stability.cof_le psi phi ->
  cv_tyeq phi Gamma A A' -> cv_tyeq psi Gamma A A'.
Proof.
  intros Hle (H & K & KA & KA'); split; [exact (csv_le _ _ _ _ _ Hle H) |].
  exact (conj (ckanv_le _ _ _ _ _ Hle K) (conj (ckv_le _ _ _ _ _ Hle KA) (ckv_le _ _ _ _ _ Hle KA'))).
Qed.

(** * Equalities of terms *)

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
Lemma cv_eq_conv psi phi Gamma t u A B : Stability.cof_le psi phi -> cv_tyeq phi Gamma A B ->
  cv_eq psi Gamma t u A -> cv_eq psi Gamma t u B.
Proof.
  intros Hle HAB (H & _); destruct (cv_tyeq_le _ _ _ _ _ Hle HAB) as (HS & _ & _ & KB).
  split; [| exact KB]; intros zeta; exact (csem_tm_conv _ _ _ _ _ _ (H zeta) (HS zeta)).
Qed.

Lemma csplit_coh_conv phi Gamma t A B : cv_tyeq phi Gamma A B ->
  csplit_coh phi Gamma t A -> csplit_coh phi Gamma t B.
Proof.
  intros HAB H a t1 b u E; destruct (H _ _ _ _ E) as (Hab & Hu & Htu).
  split; [exact Hab | split].
  - exact (cv_eq_conv _ _ _ _ _ _ _ (Stability.cof_le_tl _ _) HAB Hu).
  - exact (cv_eq_conv _ _ _ _ _ _ _ (Stability.cof_le_tl2 _ _ _) HAB Htu).
Qed.

Lemma cv_typing_conv phi Gamma t A B : cv_tyeq phi Gamma A B ->
  cv_typing phi Gamma t A -> cv_typing phi Gamma t B.
Proof.
  intros HAB (H & Hs & Hc); split; [| split; [exact (csplit_coh_conv _ _ _ _ _ HAB Hs) | exact Hc]].
  exact (cv_eq_conv _ _ _ _ _ _ _ (Stability.cof_le_refl _) HAB H).
Qed.

(** * Instances at a substitution of dimensions *)

(** Keep the semantic part of each motive, read a valid pair as its
    equality at every substitution of dimensions, then instantiate
    every hypothesis at [σ], and those under a binder of a dimension at
    [dup σ]. *)
Ltac cprep sigma :=
  repeat match goal with
  | H : cv_typing _ _ _ _ |- _ => destruct H as (H & _ & _)
  | H : cv_eq _ _ _ _ _ |- _ => destruct H as (H & _)
  | H : cv_ty _ _ _ |- _ => destruct H as (H & _)
  | H : cv_tyeq _ _ _ _ |- _ => destruct H as (H & _ & _ & _); unfold csv in H
  | K : ckv _ _ _ _ |- _ => let H := fresh "H" in
      pose proof (ckv_csv _ _ _ _ K) as H; unfold csv in H; clear K
  | H : cvctx _ _ |- _ => pose proof (cvctx_csem _ _ H); clear H
  end;
  dprep sigma.

(** The semantic part of a case: instantiate, apply the rule. *)
Ltac csem rule := let zeta := fresh "zeta" in
  intros zeta; cprep zeta; eapply rule; dnorm; eauto.

Ltac ctyping := apply cv_typing_intro; [| intros * E; discriminate E ..].

(** The composition's line, valid at every substitution of
    dimensions. *)
Lemma ckv_dc_line phi Gamma A A' : ckv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  forall zeta, ckv (map (csubst (dup zeta)) (cshift_ctx phi)) (dctx (dup zeta) (dshift_ctx Gamma))
    (ty_dsubst (dup zeta) A) (ty_dsubst (dup zeta) A').
Proof. intros K zeta; exact (ckv_dsubst _ _ _ _ _ K). Qed.
