(** The validity of a type at every depth in C2-Plain's completeness
    model, the motive of a well-formed type in the fundamental lemma:
    semantic validity ([csem_wf_ty]) together with [cvt], which asks
    every Glue type in the type, at every depth, for its parts: its [T]
    valid under its cofibration, its base valid, and its equivalence a
    pair [qeqv f g] whose [f] is semantically typed from [T] to the
    base. A Glue type whose cofibration holds under [φ] relates as its
    [T], so its semantic validity drops its base and [f]; [unglue] at
    such a type has the base for type, and reads [f] by substitution
    ([E_unglue_face]). The laws: semantic substitutions of terms
    between contexts, which transport the judgments and lift under a
    binder, and [cvt]'s monotonicity in the hypotheses and closure
    under such substitutions (weakening, a single substitution and
    context conversion among them).

    Source: Written here, following C2's NbeValidSubst.v and
    NbeValidDeep.v (CartesianGlue) for the fragment, without
    substitutions of dimensions: C2-Plain has no dimension binders,
    and its judgments at a later stage are their instances at the
    composed stage. C2's [cvt] asks the equivalence's function an
    equivalence; here it asks [f] semantically typed, as the readback
    of Evaluation.v reads [f] under the binder of its argument. C2's
    files follow the validity of LogRel-Coq's logical relation
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), closed under substitution.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeSemGlue, CartesianGlue_Plain.Typing,
    CartesianGlue.SubstLaws, CartesianInterval.Instances,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianGlue Require Import SubstLaws.
From Loquat.CartesianGlue_Plain Require Import Typing.
From Loquat.CartesianGlue_Plain Require Export NbeSemGlue.
Import ListNotations.

(** * Semantic substitutions *)

(** [σ] sends related substitutions at [Δ] to related ones at [Γ]. *)
Definition csem_subst (phi : list cof) (Delta : list ty) (sigma : nat -> tm) (Gamma : list ty)
  : Prop :=
  csem_ctx phi Delta /\
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Delta delta tau rho tau' rho' ->
    csub_per Gamma delta (fun n => tm_subst tau (sigma n)) rho (fun n => tm_subst tau' (sigma n)) rho'.

Lemma csem_ty_subst phi Gamma sigma Delta A B : csem_subst phi Delta sigma Gamma ->
  csem_ty_eq phi Gamma A B -> csem_ty_eq phi Delta (ty_subst sigma A) (ty_subst sigma B).
Proof.
  intros (HD & Hs) (_ & H); split; [exact HD |]; intros delta tau rho tau' rho' Hd G G' E.
  rewrite !ty_subst_comp; apply H; [exact Hd | exact G | exact G' | apply Hs; assumption].
Qed.

Lemma csem_tm_subst phi Gamma sigma Delta t u A : csem_subst phi Delta sigma Gamma ->
  csem_tm_eq phi Gamma t u A ->
  csem_tm_eq phi Delta (tm_subst sigma t) (tm_subst sigma u) (ty_subst sigma A).
Proof.
  intros Hs (HA & H); split; [exact (csem_ty_subst _ _ _ _ _ _ Hs HA) |].
  intros delta tau rho tau' rho' Hd G G' E.
  rewrite ty_subst_comp, !tm_subst_comp; apply H; [exact Hd | exact G | exact G' |].
  apply (proj2 Hs); assumption.
Qed.

Lemma csem_subst_le psi phi Delta sigma Gamma : cof_le psi phi ->
  csem_subst phi Delta sigma Gamma -> csem_subst psi Delta sigma Gamma.
Proof.
  intros Hle (HD & H); split; [exact (csem_ctx_le _ _ _ Hle HD) |].
  intros delta tau rho tau' rho' Hs; apply H, (InstanceLaws.sat_cof_le _ _ _ Hle Hs).
Qed.

(** The lifted substitution, under a binder of a valid type. *)
Lemma csem_subst_up phi Delta sigma Gamma T : csem_subst phi Delta sigma Gamma ->
  csem_wf_ty phi Gamma T -> csem_subst phi (ty_subst sigma T :: Delta) (up sigma) (T :: Gamma).
Proof.
  intros Hs HT; split; [exact (csem_ctx_cons _ _ _ (proj1 Hs) (csem_ty_subst _ _ _ _ _ _ Hs HT)) |].
  intros delta tau rho tau' rho' Hd G G' (E1 & E2).
  assert (X : forall t, forall n, tm_subst t (up sigma (S n)) = tm_subst (stl t) (sigma n))
    by (intros t n; unfold up, scons; rewrite tm_subst_ren; reflexivity).
  split.
  - exact (csub_per_sext _ _ _ _ _ _ _ _ (fun n => eq_sym (X tau n)) (fun n => eq_sym (X tau' n))
             (proj2 Hs _ _ _ _ _ Hd G G' E1)).
  - change (stl (fun n => tm_subst tau (up sigma n))) with (fun n => tm_subst tau (up sigma (S n))).
    rewrite (ty_subst_ext T _ _ (X tau)), <- ty_subst_comp; exact E2.
Qed.

(** Weakening past a type. *)
Lemma csem_subst_wk phi Gamma T : csem_ctx phi (T :: Gamma) ->
  csem_subst phi (T :: Gamma) (fun n => var (S n)) Gamma.
Proof.
  intros HG; split; [exact HG |]; intros delta tau rho tau' rho' _ _ _ (E1 & _); exact E1.
Qed.

(** A single substitution of a term of the binder's type. *)
Lemma csem_subst_one phi Gamma A u : csem_has_ty phi Gamma u A ->
  csem_subst phi Gamma (scons u var) (A :: Gamma).
Proof.
  intros (HA & Hu); split; [exact (proj1 HA) |]; intros delta tau rho tau' rho' Hs G G' E.
  split; [| exact (Hu _ _ _ _ _ Hs G G' E)].
  exact (csub_per_sext _ _ _ _ _ _ _ _ (fun n => eq_refl) (fun n => eq_refl) E).
Qed.

(** Context conversion along equal types. *)
Lemma csem_subst_conv phi Gamma T T' : csem_ty_eq phi Gamma T T' ->
  csem_subst phi (T' :: Gamma) var (T :: Gamma).
Proof.
  intros HT; pose proof (csem_ty_wf_r _ _ _ _ HT) as HT'.
  split; [exact (csem_ctx_cons _ _ _ (proj1 HT) HT') |].
  intros delta tau rho tau' rho' Hs G G' (E1 & E2); split; [exact E1 |].
  cbn; refine (proj2 (cper_teq _ _ _ _ _ _ _ _ (proj2 HT _ _ _ _ _ Hs G G _)) E2).
  exact (csub_per_refl_l _ _ _ _ _ _ (proj1 HT _ Hs) G G' E1).
Qed.

(** * Validity at every depth *)

Fixpoint cvt (phi : list cof) (Gamma : list ty) (A : ty) {struct A} : Prop :=
  match A with
  | TBool => True
  | TGlue a T e B =>
      (csem_wf_ty (a :: phi) Gamma T /\ cvt (a :: phi) Gamma T) /\
      (csem_wf_ty phi Gamma B /\ cvt phi Gamma B) /\
      exists f g, e = qeqv f g /\ csem_has_ty (a :: phi) (T :: Gamma) f (ty_ren S B)
  | _ => False
  end.

Definition cv_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  csem_wf_ty phi Gamma A /\ cvt phi Gamma A.

Lemma cvt_le A : forall psi phi Gamma, cof_le psi phi -> cvt phi Gamma A -> cvt psi Gamma A.
Proof.
  induction A as [| | | | a T IHT e B IHB]; intros psi phi Gamma Hle H; try exact H.
  destruct H as ((HT & KT) & (HB & KB) & f & g & -> & Hf).
  pose proof (cof_le_cons _ _ a Hle) as Hle'.
  split; [exact (conj (csem_ty_le _ _ _ _ _ Hle' HT) (IHT _ _ _ Hle' KT)) |].
  split; [exact (conj (csem_ty_le _ _ _ _ _ Hle HB) (IHB _ _ _ Hle KB)) |].
  exists f, g; split; [reflexivity | exact (csem_tm_le _ _ _ _ _ _ Hle' Hf)].
Qed.

Lemma cv_ty_le psi phi Gamma A : cof_le psi phi -> cv_ty phi Gamma A -> cv_ty psi Gamma A.
Proof. intros Hle (H & K); exact (conj (csem_ty_le _ _ _ _ _ Hle H) (cvt_le _ _ _ _ Hle K)). Qed.

Lemma cvt_subst A : forall phi Gamma sigma Delta, csem_subst phi Delta sigma Gamma ->
  cvt phi Gamma A -> cvt phi Delta (ty_subst sigma A).
Proof.
  induction A as [| | | | a T IHT e B IHB]; intros phi Gamma sigma Delta Hs H; try exact H.
  destruct H as ((HT & KT) & (HB & KB) & f & g & -> & Hf).
  pose proof (csem_subst_le _ _ _ _ _ (cof_le_tl phi a) Hs) as Hsa.
  split; [exact (conj (csem_ty_subst _ _ _ _ _ _ Hsa HT) (IHT _ _ _ _ Hsa KT)) |].
  split; [exact (conj (csem_ty_subst _ _ _ _ _ _ Hs HB) (IHB _ _ _ _ Hs KB)) |].
  exists (tm_subst (up sigma) f), (tm_subst (up sigma) g); split; [reflexivity |].
  pose proof (csem_tm_subst _ _ _ _ _ _ _ (csem_subst_up _ _ _ _ _ Hsa HT) Hf) as P.
  rewrite ty_subst_up_shift in P; exact P.
Qed.

Lemma cv_ty_subst phi Gamma sigma Delta A : csem_subst phi Delta sigma Gamma ->
  cv_ty phi Gamma A -> cv_ty phi Delta (ty_subst sigma A).
Proof.
  intros Hs (H & K); exact (conj (csem_ty_subst _ _ _ _ _ _ Hs H) (cvt_subst _ _ _ _ _ Hs K)).
Qed.

Corollary cv_ty_wk phi Gamma A B : csem_wf_ty phi Gamma A -> cv_ty phi Gamma B ->
  cv_ty phi (A :: Gamma) (ty_ren S B).
Proof.
  intros HA HB; rewrite <- ty_subst_var_ren.
  apply (cv_ty_subst _ Gamma); [| exact HB].
  exact (csem_subst_wk _ _ _ (csem_ctx_cons _ _ _ (proj1 HA) HA)).
Qed.

Corollary cv_ty_subst1 phi Gamma A C u : csem_has_ty phi Gamma u A ->
  cv_ty phi (A :: Gamma) C -> cv_ty phi Gamma (ty_subst1 u C).
Proof. intros Hu HC; exact (cv_ty_subst _ _ _ _ _ (csem_subst_one _ _ _ _ Hu) HC). Qed.

(** A semantically typed open term of the context extended by [T] is
    typed in the context extended by a type equal to [T], at the
    weakened instance of a type equal to its own. *)
Lemma csem_open_conv phi Gamma T T' f B B' :
  csem_ty_eq phi Gamma T T' -> csem_ty_eq phi Gamma B B' ->
  csem_has_ty phi (T :: Gamma) f (ty_ren S B) -> csem_has_ty phi (T' :: Gamma) f (ty_ren S B').
Proof.
  intros HT HB Hf.
  pose proof (csem_subst_wk _ _ _ (proj1 (proj1 Hf))) as Hw.
  pose proof (csem_ty_subst _ _ _ _ _ _ Hw HB) as HB1; rewrite !ty_subst_var_ren in HB1.
  pose proof (csem_tm_conv _ _ _ _ _ _ Hf HB1) as Hf1.
  pose proof (csem_tm_subst _ _ _ _ _ _ _ (csem_subst_conv _ _ _ _ HT) Hf1) as Hf2.
  rewrite tm_subst_id, ty_subst_id in Hf2; exact Hf2.
Qed.
