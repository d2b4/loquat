(** Guarded gluing judgments of C5: the semantic judgments of
    GluingSemantic.v at a context [P :: Γ], over glued substitutions
    whose head equals the term [k] where the cofibration [a] holds
    ([ggenv]): in the terms, the instance of that equation holds under
    [a]'s instance, as [T_idpair]'s premise asks; in the model, the
    environment is guarded as in NbeSemGuard.v ([cguard]). [idJ] at a
    pair evaluates [idJ_pair] with the pair's path as the head of such a
    context, and [idJ_pair] is typed only where that path is constant
    under the pair's cofibration (decisions.md, 2026-11-18). Here: the
    definitions; guarded glued substitutions at later stages and
    renamings, under a dimension binder and under a further
    cofibration; the guarded completeness substitutions they give
    ([ggenv_cgsub]); and the judgments' introduction at the identity
    stage. GluingGuardCons.v has the guarded glued substitutions that
    cons a term equal to [k] where [a] holds. Part (n5d5e4c2) of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSemantic.v and
    GluingEnv.v for the judgments and their substitutions, and
    NbeSemGuard.v for the guard.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingSemantic NbeSemGuard.
From Loquat.CartesianTarget Require Import GluingGlueAt.
Import ListNotations.

(** * Guarded glued substitutions *)

(** The instance at a glued substitution of the head's equation with
    [k], under the instance of [a]. *)
Definition ghead P a k Delta tau delta : Prop :=
  tm_eq [csubst delta a] Delta (tm_subst tau (tm_dsubst delta (var 0)))
    (tm_subst tau (tm_dsubst delta (tm_ren S k))) (ty_subst tau (ty_dsubst delta (ty_ren S P))).

(** A glued substitution at [P :: Γ], its head equal to [k] where [a]
    holds, in the terms and in the model. *)
Definition ggenv phi Gamma P a k Delta tau rho delta : Prop :=
  genv phi (P :: Gamma) Delta tau rho delta /\ cguard Gamma P a k delta var rho /\
  ghead P a k Delta tau delta.

(** * Guarded judgments *)

Definition ggsem_ty phi Gamma P a k (A : ty) : Prop :=
  exists l, forall Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
    gty l A rho delta Delta (ty_subst tau (ty_dsubst delta A)).

Definition ggsem_tm phi Gamma P a k (t : tm) (A : ty) : Prop :=
  forall Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
    exists l T, gl l A rho delta Delta T (tm_subst tau (tm_dsubst delta t)) (ceval t rho delta).

(** * Later stages and renamings *)

Lemma cguard_later phi Gamma P a k delta tau rho xi sigma : csem_ctx phi (P :: Gamma) ->
  csat delta phi -> cereg rho -> cguard Gamma P a k delta tau rho ->
  cguard Gamma P a k (dcomp sigma delta) tau (cenv_ren xi (cenv_shift sigma rho)).
Proof.
  intros HG Hs G K s Ha.
  assert (Q : seq (dcomp (dcomp s sigma) delta) (dcomp s (dcomp sigma delta))) by apply dcomp_assoc.
  pose proof (K _ (csat_seq _ _ _ (seq_sym _ _ Q) Ha)) as H.
  assert (G1 : cereg (cenv_shift (dcomp s sigma) rho)) by (apply cereg_shift, G).
  destruct (csem_kripke _ _ _ _ _ _ _ xi dvar HG (csat_comp _ _ _ Hs) G1 G1 H) as (_ & G2 & _ & H2).
  assert (G3 : cereg (cenv_shift s (cenv_ren xi (cenv_shift sigma rho))))
    by (apply cereg_shift, cereg_ren, cereg_shift, G).
  pose proof (NbeKanPiLaws.ceenv_kripke_shift xi sigma s rho G) as E.
  assert (Q2 : seq (dcomp dvar (dcomp (dcomp s sigma) delta)) (dcomp s (dcomp sigma delta)))
    by (eapply seq_trans; [apply dcomp_id_l | exact Q]).
  exact (csub_per_ext _ _ _ _ _ _ _ _ _ G2 G3 G2 G3 E E Q2 H2).
Qed.

Lemma ghead_later sigma xi Theta P a k Delta tau delta :
  ghead P a k Delta tau delta -> ren_ok xi (dctx sigma Delta) Theta -> wf_ctx [] Theta ->
  ghead P a k Theta (fun n => tm_ren xi (tm_dsubst sigma (tau n))) (dcomp sigma delta).
Proof.
  intros H Hxi HT.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H sigma) as H1.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ _ H1 xi Theta Hxi
    (wf_ctx_cof_weaken _ _ _ HT)) as H2.
  unfold ghead; rewrite <- !tm_later, <- ty_later.
  cbn [map] in H2; rewrite csubst_comp in H2; exact H2.
Qed.

Theorem ggenv_later sigma xi Theta phi Gamma P a k Delta tau rho delta :
  ggenv phi Gamma P a k Delta tau rho delta -> ren_ok xi (dctx sigma Delta) Theta -> wf_ctx [] Theta ->
  ggenv phi Gamma P a k Theta (fun n => tm_ren xi (tm_dsubst sigma (tau n)))
    (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta).
Proof.
  intros (Hg & K & Hh) Hxi HT; pose proof Hg as (Hs & HG & _ & Gr & _).
  split; [exact (genv_later _ _ _ _ _ _ _ _ _ Hg Hxi HT) |].
  split; [exact (cguard_later _ _ _ _ _ _ _ _ _ _ (csem_ctx_of _ _ HG) Hs Gr K) |].
  exact (ghead_later _ _ _ _ _ _ _ _ _ Hh Hxi HT).
Qed.

Corollary ggenv_stage sigma phi Gamma P a k Delta tau rho delta : ggenv phi Gamma P a k Delta tau rho delta ->
  ggenv phi Gamma P a k (dctx sigma Delta) (fun n => tm_ren (fun m => m) (tm_dsubst sigma (tau n)))
    (cenv_ren (fun m => m) (cenv_shift sigma rho)) (dcomp sigma delta).
Proof.
  intros Hg; exact (ggenv_later sigma (fun m => m) _ _ _ _ _ _ _ _ _ _ Hg (ren_ok_id _)
    (wf_ctx_dsubst sigma _ (proj1 (proj2 (proj2 (proj1 Hg)))))).
Qed.

(** * The guarded substitutions of the completeness model *)

Lemma ggenv_cgsub phi Gamma P a k Delta tau rho delta : ggenv phi Gamma P a k Delta tau rho delta ->
  cgsub Gamma P a k delta var rho var rho.
Proof. intros ((_ & _ & _ & _ & Hp & _) & K & _); exact (Logic.conj Hp (Logic.conj K K)). Qed.

(** * Under a dimension binder and a further cofibration *)

Theorem ggenv_line r phi Gamma P a k Delta tau rho delta : ggenv phi Gamma P a k Delta tau rho delta ->
  ggenv (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift P) (cshift a) (tm_dshift k) Delta tau rho
    (dscons r delta).
Proof.
  intros (Hg & K & Hh); pose proof Hg as (_ & _ & _ & Gr & _).
  split; [exact (genv_line r _ _ _ _ _ _ Hg) |]; split.
  - intros s Hs; pose proof (cguard_dlift _ _ _ _ _ _ _ r Gr K s Hs) as H.
    refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ H); intros [| n]; reflexivity.
  - unfold ghead in *.
    assert (Ec : csubst (dscons r delta) (cshift a) = csubst delta a)
      by (unfold cshift; rewrite csubst_comp; apply csubst_ext; intros n; reflexivity).
    rewrite Ec, ty_ren_dshift, tm_ren_dshift.
    unfold ty_dshift, tm_dshift; rewrite ty_dsubst_dscons_dshift, tm_dsubst_dscons_dshift; exact Hh.
Qed.

Lemma ggenv_cof b phi Gamma P a k Delta tau rho delta : ggenv phi Gamma P a k Delta tau rho delta ->
  decide [] (csubst delta b) = true -> ggenv (b :: phi) Gamma P a k Delta tau rho delta.
Proof. intros (Hg & K & Hh) Hd; exact (Logic.conj (genv_cof _ _ _ _ _ _ _ Hg Hd) (Logic.conj K Hh)). Qed.

Lemma ggenv_cof_inv b phi Gamma P a k Delta tau rho delta : wf_ctx phi (P :: Gamma) ->
  ggenv (b :: phi) Gamma P a k Delta tau rho delta -> ggenv phi Gamma P a k Delta tau rho delta.
Proof.
  intros HG ((Hs & _ & H) & K & Hh); split; [| exact (Logic.conj K Hh)].
  exact (Logic.conj (fun c Hc => Hs c (or_intror Hc)) (Logic.conj HG H)).
Qed.

(** * The judgments *)

(** Every glued substitution's judgment holds at the guarded ones. *)
Lemma ggsem_ty_of phi Gamma P a k A : gsem_ty phi (P :: Gamma) A -> ggsem_ty phi Gamma P a k A.
Proof. intros (l & H); exists l; intros Delta tau rho delta Hg; exact (H _ _ _ _ (proj1 Hg)). Qed.

Lemma ggsem_tm_of phi Gamma P a k t A : gsem_tm phi (P :: Gamma) t A -> ggsem_tm phi Gamma P a k t A.
Proof. intros H Delta tau rho delta Hg; exact (H _ _ _ _ (proj1 Hg)). Qed.

(** Each judgment need only be shown at the identity stage, a term's at
    its instance type, since guarded glued substitutions are closed
    under later stages. *)
Lemma ggsem_ty_intro phi Gamma P a k A l :
  (forall Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
     exists PA E, glu l A rho delta PA E /\ PA Delta (ty_subst tau (ty_dsubst delta A))) ->
  ggsem_ty phi Gamma P a k A.
Proof.
  intros H; exists l; intros Delta tau rho delta Hg sigma.
  pose proof (ggenv_stage sigma _ _ _ _ _ _ _ _ _ Hg) as Hg'.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj1 Hg))))) as Gr.
  destruct (H _ _ _ _ Hg') as (PA & E & D & Hp).
  pose proof (cereg_shift sigma _ Gr) as Gs.
  exists PA, E; split; [exact (glu_ext _ _ _ _ _ _ _ _ (cereg_ren _ _ Gs) Gs (ceenv_ren_id _) (seq_refl _) D) |].
  rewrite <- ty_later, ty_ren_id in Hp; exact Hp.
Qed.

Lemma ggsem_tm_intro phi Gamma P a k t A l :
  (forall Delta tau rho delta, ggenv phi Gamma P a k Delta tau rho delta ->
     exists PA E, glu l A rho delta PA E /\
       E Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta t)) (ceval t rho delta)) ->
  ggsem_tm phi Gamma P a k t A.
Proof.
  intros H Delta tau rho delta Hg; exists l, (ty_subst tau (ty_dsubst delta A)); intros sigma.
  pose proof (ggenv_stage sigma _ _ _ _ _ _ _ _ _ Hg) as Hg'.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj1 Hg))))) as Gr.
  destruct (H _ _ _ _ Hg') as (PA & E & D & He).
  pose proof (cereg_shift sigma _ Gr) as Gs.
  pose proof (cereg_ren (fun n => n) _ Gs) as Gi.
  assert (D1 := glu_ext _ _ _ _ _ _ _ _ Gi Gs (ceenv_ren_id _) (seq_refl _) D).
  exists PA, E; split; [exact D1 |].
  rewrite <- ty_later, <- tm_later, ty_ren_id, tm_ren_id in He.
  refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D Gi (creg_shift _ _ (creg_eval _ _ _ Gr)) _ He).
  refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ Gr) _)).
  exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (ceenv_ren_id _)) (seq_refl _)).
Qed.

Lemma ggsem_ty_cof b phi Gamma P a k A : wf_ctx phi (P :: Gamma) -> ggsem_ty phi Gamma P a k A ->
  ggsem_ty (b :: phi) Gamma P a k A.
Proof.
  intros HG (l & I); exists l; intros Delta tau rho delta Hg.
  exact (I _ _ _ _ (ggenv_cof_inv _ _ _ _ _ _ _ _ _ _ HG Hg)).
Qed.

Lemma ggsem_tm_cof b phi Gamma P a k t A : wf_ctx phi (P :: Gamma) -> ggsem_tm phi Gamma P a k t A ->
  ggsem_tm (b :: phi) Gamma P a k t A.
Proof. intros HG I Delta tau rho delta Hg; exact (I _ _ _ _ (ggenv_cof_inv _ _ _ _ _ _ _ _ _ _ HG Hg)). Qed.

(** * Examples *)

(** At [bool] guarded by [true] where [⊤] holds, [true] is judged, as at
    every glued substitution. *)
Example ggsem_true : ggsem_tm [] [] TBool ctop ttrue ttrue TBool.
Proof. exact (ggsem_tm_of _ _ _ _ _ _ _ (gsem_T_true _ _)). Qed.
