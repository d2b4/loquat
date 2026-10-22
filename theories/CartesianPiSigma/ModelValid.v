(** The semantic judgments of the model of [Model.v]: environments of
    substitutions related at the types of a context, closed as in
    [ModelClosing.v], and the validity of each judgment.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Definition 4.1 (p. 16), whose
    semantic judgments [Γ ⊨ J] quantify over related substitutions
    [I ⊩ σ = τ : Γ] (p. 16); here at the points 0 and 1 only, so that a
    stage is a valuation, with C1a's [Valuations.v] for the valuations
    and the satisfaction of cofibrations.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ModelComAll, CartesianPiSigma.ModelClosing,
    CartesianPiSigma.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ModelComAll ModelClosing.
From Loquat.CartesianPiSigma Require Import ContextLaws.
Import ListNotations.

(** * Environments *)

(** [genv Γ ρ σ σ']: the substitutions [σ] and [σ'] are related at the
    types of [Γ], closed by [ρ] and the substitution itself. *)
Fixpoint genv (Gamma : list ty) (rho : nat -> bool) (sigma sigma' : nat -> tm) :
  Prop :=
  match Gamma with
  | [] => True
  | A :: Gamma =>
      genv Gamma rho (fun n => sigma (S n)) (fun n => sigma' (S n)) /\
      sty (ty_cl rho (fun n => sigma (S n)) A) (sigma 0) (sigma' 0)
  end.

Lemma genv_ext Gamma rho sigma tau sigma' tau' :
  (forall n, sigma n = tau n) -> (forall n, sigma' n = tau' n) ->
  genv Gamma rho sigma sigma' -> genv Gamma rho tau tau'.
Proof.
  revert sigma tau sigma' tau'; induction Gamma as [| A Gamma IH];
    intros sigma tau sigma' tau' E E' H; [exact I |].
  destruct H as [H1 H2]; split; [exact (IH _ _ _ _ (fun n => E (S n)) (fun n => E' (S n)) H1) |].
  rewrite <- E, <- E'; unfold ty_cl; rewrite <- (ty_subst_ext _ _ _ (fun n => E (S n))).
  exact H2.
Qed.

Lemma genv_cons Gamma rho A sigma sigma' u u' :
  genv Gamma rho sigma sigma' -> sty (ty_cl rho sigma A) u u' ->
  genv (A :: Gamma) rho (scons u sigma) (scons u' sigma').
Proof. intros H Hu; split; [exact H | exact Hu]. Qed.

Lemma genv_dshift Gamma z rho sigma sigma' :
  genv (dshift_ctx Gamma) (bcons z rho) sigma sigma' <-> genv Gamma rho sigma sigma'.
Proof.
  revert sigma sigma'; induction Gamma as [| A Gamma IH]; intros sigma sigma'; [tauto |].
  cbn [dshift_ctx map genv]; fold (dshift_ctx Gamma); rewrite IH, ty_cl_dshift; tauto.
Qed.

(** * The semantic judgments *)

Definition vty (phi : list cof) (Gamma : list ty) (A B : ty) : Prop :=
  forall rho sigma sigma', scof phi rho -> genv Gamma rho sigma sigma' ->
    teq (ty_cl rho sigma A) (ty_cl rho sigma' B).

Definition vtm (phi : list cof) (Gamma : list ty) (t u : tm) (A : ty) : Prop :=
  forall rho sigma sigma', scof phi rho -> genv Gamma rho sigma sigma' ->
    sty (ty_cl rho sigma A) (tm_cl rho sigma t) (tm_cl rho sigma' u).

Fixpoint vctx (phi : list cof) (Gamma : list ty) : Prop :=
  match Gamma with
  | [] => True
  | A :: Gamma => vctx phi Gamma /\ vty phi Gamma A A
  end.

Lemma genv_per phi Gamma rho : vctx phi Gamma -> scof phi rho ->
  (forall s s', genv Gamma rho s s' -> genv Gamma rho s' s) /\
  (forall s s' s'', genv Gamma rho s s' -> genv Gamma rho s' s'' ->
     genv Gamma rho s s'').
Proof.
  intros HG Hs; induction Gamma as [| A Gamma IH]; [split; auto |].
  destruct HG as [HG HA]; destruct (IH HG) as [Sy Tr]; split.
  - intros s s' [H1 H2]; split; [now apply Sy |].
    assert (E := HA _ _ _ Hs H1).
    apply (teq_sty _ _ _ _ E), (sty_sym _ _ _ _ E), H2.
  - intros s s' s'' [H1 H2] [H1' H2']; split; [exact (Tr _ _ _ H1 H1') |].
    assert (E := HA _ _ _ Hs H1).
    apply (sty_trans _ _ _ _ _ E H2), (teq_sty _ _ _ _ E), H2'.
Qed.

Lemma genv_sym phi Gamma rho s s' :
  vctx phi Gamma -> scof phi rho -> genv Gamma rho s s' -> genv Gamma rho s' s.
Proof. intros HG Hs; apply (genv_per _ _ _ HG Hs). Qed.

Lemma genv_refl_l phi Gamma rho s s' :
  vctx phi Gamma -> scof phi rho -> genv Gamma rho s s' -> genv Gamma rho s s.
Proof.
  intros HG Hs H; destruct (genv_per _ _ _ HG Hs) as [Sy Tr]; exact (Tr _ _ _ H (Sy _ _ H)).
Qed.

Lemma genv_refl_r phi Gamma rho s s' :
  vctx phi Gamma -> scof phi rho -> genv Gamma rho s s' -> genv Gamma rho s' s'.
Proof.
  intros HG Hs H; destruct (genv_per _ _ _ HG Hs) as [Sy Tr]; exact (Tr _ _ _ (Sy _ _ H) H).
Qed.

Lemma genv_var Gamma n A rho s s' :
  in_ctx Gamma n A -> genv Gamma rho s s' -> sty (ty_cl rho s A) (s n) (s' n).
Proof.
  intros H; revert s s'; induction H as [Gamma A | Gamma A B n H IH];
    intros s s' [H1 H2]; rewrite ty_cl_ren_S; [exact H2 | exact (IH _ _ H1)].
Qed.

Lemma vctx_in phi Gamma n A : vctx phi Gamma -> in_ctx Gamma n A -> vty phi Gamma A A.
Proof.
  intros HG H; induction H as [Gamma A | Gamma A B n H IH];
    destruct HG as [HG HA]; intros rho s s' Hs [H1 _]; rewrite !ty_cl_ren_S.
  - exact (HA _ _ _ Hs H1).
  - exact (IH HG _ _ _ Hs H1).
Qed.

(** * Symmetry, transitivity and conversion *)

Lemma vty_sym phi Gamma A B : vctx phi Gamma -> vty phi Gamma A B -> vty phi Gamma B A.
Proof.
  intros HG H rho s s' Hs He; apply teq_sym, (H _ _ _ Hs (genv_sym _ _ _ _ _ HG Hs He)).
Qed.

Lemma vty_trans phi Gamma A B C :
  vctx phi Gamma -> vty phi Gamma A B -> vty phi Gamma B C -> vty phi Gamma A C.
Proof.
  intros HG H H' rho s s' Hs He.
  exact (teq_trans _ _ _ (H _ _ _ Hs He) (H' _ _ _ Hs (genv_refl_r _ _ _ _ _ HG Hs He))).
Qed.

Lemma vty_refl_l phi Gamma A B : vctx phi Gamma -> vty phi Gamma A B -> vty phi Gamma A A.
Proof. intros HG H; exact (vty_trans _ _ _ _ _ HG H (vty_sym _ _ _ _ HG H)). Qed.

Lemma vty_refl_r phi Gamma A B : vctx phi Gamma -> vty phi Gamma A B -> vty phi Gamma B B.
Proof. intros HG H; exact (vty_trans _ _ _ _ _ HG (vty_sym _ _ _ _ HG H) H). Qed.

Lemma vtm_conv phi Gamma t u A B :
  vctx phi Gamma -> vty phi Gamma A B -> vtm phi Gamma t u A -> vtm phi Gamma t u B.
Proof.
  intros HG HAB H rho s s' Hs He.
  apply (teq_sty _ _ _ _ (HAB _ _ _ Hs (genv_refl_l _ _ _ _ _ HG Hs He))), H; assumption.
Qed.

Lemma vtm_sym phi Gamma t u A :
  vctx phi Gamma -> vty phi Gamma A A -> vtm phi Gamma t u A -> vtm phi Gamma u t A.
Proof.
  intros HG HA H rho s s' Hs He.
  assert (He' := genv_sym _ _ _ _ _ HG Hs He).
  assert (E := HA _ _ _ Hs He'); apply (sty_sym _ _ _ _ (teq_sym _ _ E)).
  apply (teq_sty _ _ _ _ E), H; assumption.
Qed.

Lemma vtm_trans phi Gamma t u v A :
  vctx phi Gamma -> vty phi Gamma A A -> vtm phi Gamma t u A ->
  vtm phi Gamma u v A -> vtm phi Gamma t v A.
Proof.
  intros HG HA H H' rho s s' Hs He.
  assert (E := HA _ _ _ Hs He).
  apply (sty_trans _ _ _ _ _ E (H _ _ _ Hs He)), (teq_sty _ _ _ _ E), H'; [exact Hs |].
  exact (genv_refl_r _ _ _ _ _ HG Hs He).
Qed.

Lemma vtm_refl_l phi Gamma t u A :
  vctx phi Gamma -> vty phi Gamma A A -> vtm phi Gamma t u A -> vtm phi Gamma t t A.
Proof. intros HG HA H; exact (vtm_trans _ _ _ _ _ _ HG HA H (vtm_sym _ _ _ _ _ HG HA H)). Qed.

Lemma vtm_refl_r phi Gamma t u A :
  vctx phi Gamma -> vty phi Gamma A A -> vtm phi Gamma t u A -> vtm phi Gamma u u A.
Proof. intros HG HA H; exact (vtm_trans _ _ _ _ _ _ HG HA (vtm_sym _ _ _ _ _ HG HA H) H). Qed.

(** * Examples *)

(** In the empty context, [bool] is a valid type and [true] a valid
    term of it. *)
Example vty_bool_empty : vty [] [] TBool TBool.
Proof. intros rho s s' _ _; exact teq_bool. Qed.

Example vtm_true_empty : vtm [] [] ttrue ttrue TBool.
Proof. intros rho s s' _ _; exact sty_true. Qed.
