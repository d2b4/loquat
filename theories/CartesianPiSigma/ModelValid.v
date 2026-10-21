(** The semantic judgments of the model of [Model.v]: closing a type or
    a term by a valuation of its dimension variables in [{0, 1}] and a
    substitution of terms for its term variables, environments of
    related substitutions, and the validity of each judgment, with the
    laws of closing that the fundamental lemma uses.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, Definition 4.1 (p. 16), whose
    semantic judgments [Γ ⊨ J] quantify over related substitutions
    [I ⊩ σ = τ : Γ] (p. 16); here at the points 0 and 1 only, so that a
    stage is a valuation, with C1b's [Model.v] for the valuations and
    the satisfaction of cofibrations.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.ModelCom, CartesianPiSigma.ContextLaws,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ModelCom.
From Loquat.CartesianPiSigma Require Import ContextLaws.
Import ListNotations.

(** * Valuations *)

Definition dval (rho : nat -> bool) (n : nat) : dim := bdim (rho n).

Definition deval (rho : nat -> bool) (r : dim) : bool :=
  match r with
  | d0 => false
  | d1 => true
  | dvar n => rho n
  end.

Definition bcons (z : bool) (rho : nat -> bool) (n : nat) : bool :=
  match n with
  | 0 => z
  | S m => rho m
  end.

Lemma dsubst_dval rho r : dsubst (dval rho) r = bdim (deval rho r).
Proof. now destruct r. Qed.

Lemma dval_bcons z rho n :
  dsubst (dscons (bdim z) dvar) (dup (dval rho) n) = dval (bcons z rho) n.
Proof. destruct n as [|n]; [reflexivity | unfold dval; cbn; now destruct (rho n)]. Qed.

Lemma dval_shift z rho n : dsubst (dval (bcons z rho)) (dshift n) = dval rho n.
Proof. reflexivity. Qed.

(** [ρ] satisfies the cofibrations [φ]. *)
Definition scof (phi : list cof) (rho : nat -> bool) : Prop :=
  forall c, In c phi -> sat (dval rho) c.

Lemma sat_dval_closed rho a : sat dvar (csubst (dval rho) a) <-> sat (dval rho) a.
Proof.
  rewrite sat_csubst; apply sat_ext; intros n; apply dsubst_id.
Qed.

Lemma scof_entails phi a rho : entails phi a -> scof phi rho -> sat (dval rho) a.
Proof. intros H Hs; exact (entails_sound _ _ H _ Hs). Qed.

Lemma scof_cbot phi rho : entails phi cbot -> scof phi rho -> False.
Proof. intros H Hs; discriminate (scof_entails _ _ _ H Hs). Qed.

Lemma scof_cons phi a rho : sat (dval rho) a -> scof phi rho -> scof (a :: phi) rho.
Proof. intros Ha Hs c [<- | Hc]; auto. Qed.

Lemma sat_shift_bcons z rho a :
  sat (dval (bcons z rho)) (cshift a) <-> sat (dval rho) a.
Proof. unfold cshift; rewrite sat_csubst; apply sat_ext; reflexivity. Qed.

Lemma scof_shift phi z rho : scof phi rho -> scof (cshift_ctx phi) (bcons z rho).
Proof.
  intros Hs c Hc; unfold cshift_ctx in Hc; apply in_map_iff in Hc as (c' & <- & Hc).
  apply sat_shift_bcons, Hs, Hc.
Qed.

(** * Closing *)

Definition ty_cl (rho : nat -> bool) (sigma : nat -> tm) (A : ty) : ty :=
  ty_subst sigma (ty_dsubst (dval rho) A).

Definition tm_cl (rho : nat -> bool) (sigma : nat -> tm) (t : tm) : tm :=
  tm_subst sigma (tm_dsubst (dval rho) t).

(** Closing under a binder of a dimension: a line. *)
Definition ln_cl (rho : nat -> bool) (sigma : nat -> tm) (A : ty) : ty :=
  ty_subst (dlift sigma) (ty_dsubst (dup (dval rho)) A).

Definition lt_cl (rho : nat -> bool) (sigma : nat -> tm) (t : tm) : tm :=
  tm_subst (dlift sigma) (tm_dsubst (dup (dval rho)) t).

Lemma ln_cl_inst z rho sigma A :
  ty_dsubst1 (bdim z) (ln_cl rho sigma A) = ty_cl (bcons z rho) sigma A.
Proof.
  unfold ln_cl, ty_cl; rewrite <- ty_subst_dsubst1; f_equal.
  unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext, dval_bcons.
Qed.

Lemma lt_cl_inst z rho sigma t :
  tm_dsubst1 (bdim z) (lt_cl rho sigma t) = tm_cl (bcons z rho) sigma t.
Proof.
  unfold lt_cl, tm_cl; rewrite <- tm_subst_dsubst1; f_equal.
  unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext, dval_bcons.
Qed.

Lemma ty_cl_dsubst1 rho sigma r A :
  ty_cl rho sigma (ty_dsubst1 r A) = ty_cl (bcons (deval rho r) rho) sigma A.
Proof.
  unfold ty_cl; rewrite ty_dsubst_dsubst1, ty_subst_dsubst1, dsubst_dval.
  apply ln_cl_inst.
Qed.

Lemma tm_cl_dsubst1 rho sigma r t :
  tm_cl rho sigma (tm_dsubst1 r t) = tm_cl (bcons (deval rho r) rho) sigma t.
Proof.
  unfold tm_cl; rewrite tm_dsubst_dsubst1, tm_subst_dsubst1, dsubst_dval.
  apply lt_cl_inst.
Qed.

Lemma ty_cl_dshift z rho sigma A :
  ty_cl (bcons z rho) sigma (ty_dshift A) = ty_cl rho sigma A.
Proof. unfold ty_cl, ty_dshift; now rewrite ty_dsubst_comp. Qed.

Lemma ty_cl_subst1 rho sigma u B :
  ty_cl rho sigma (ty_subst1 u B)
  = ty_cl rho (scons (tm_cl rho sigma u) sigma) B.
Proof.
  unfold ty_cl, tm_cl; rewrite ty_dsubst_subst1; unfold ty_subst1.
  rewrite ty_subst_comp; apply ty_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma ty_subst1_up v sigma X :
  ty_subst1 v (ty_subst (up sigma) X) = ty_subst (scons v sigma) X.
Proof.
  unfold ty_subst1; rewrite ty_subst_comp; apply ty_subst_ext; intros [|n]; [reflexivity |].
  unfold up; cbn; rewrite tm_subst_ren; apply tm_subst_id.
Qed.

Lemma tm_subst1_up v sigma t :
  tm_subst1 v (tm_subst (up sigma) t) = tm_subst (scons v sigma) t.
Proof.
  unfold tm_subst1; rewrite tm_subst_comp; apply tm_subst_ext; intros [|n]; [reflexivity |].
  unfold up; cbn; rewrite tm_subst_ren; apply tm_subst_id.
Qed.

Lemma tm_cl_subst1 rho sigma u t :
  tm_cl rho sigma (tm_subst1 u t)
  = tm_cl rho (scons (tm_cl rho sigma u) sigma) t.
Proof.
  unfold tm_cl; rewrite tm_dsubst_subst1; unfold tm_subst1.
  rewrite tm_subst_comp; apply tm_subst_ext; intros [|n]; reflexivity.
Qed.

Lemma tm_cl_ren_S rho sigma t :
  tm_cl rho sigma (tm_ren S t) = tm_cl rho (fun n => sigma (S n)) t.
Proof. unfold tm_cl; rewrite tm_dsubst_ren, tm_subst_ren; reflexivity. Qed.

Lemma ty_cl_ren_S rho sigma A :
  ty_cl rho sigma (ty_ren S A) = ty_cl rho (fun n => sigma (S n)) A.
Proof.
  unfold ty_cl; rewrite ty_dsubst_ren, ty_subst_ren; reflexivity.
Qed.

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
