(** Glued substitutions of C4's gluing family (Gluing.v), toward the semantic
    judgments of GluingSemantic.v. A substitution of terms is glued to an
    environment at a stage that satisfies the cofibration hypotheses when the
    environment reads the context in the completeness model and each variable's
    term is glued to its computation, and related to it there ([gtie]). Those
    relations give a substitution related from the context's environment to the
    closure's ([csub_per]), at every later stage and renaming, and so an
    instance of a type related to its closure ([gty_rel]) and an instance of a
    term to its evaluation ([gtie]): how gluing supplies a type's reading.
    GluingEnvExtend.v extends such a substitution. Part (n4d3) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingEnv.v (CartesianCircle).
    Departures: an entry holds [gtie] beside its gluing, by the decision of
    2026-11-05 in docs/process/decisions.md on how gluing supplies a type's
    reading; and the environment reads the context in the model, since a family
    is asked only at arguments of the model.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingEnvModel,
    CartesianUniverses.GluingFamilyRen,
    CartesianUniverses.GluingTieLaws, CartesianUniverses.NbeElPrem,
    CartesianUniverses.NbeSimClo, CartesianUniverses.NbeRenLaws,
    CartesianUniverses.NbeSemComplete, CartesianInterval.Instances,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export GluingEnvModel GluingFamilyRen GluingTieLaws.
From Loquat.CartesianUniverses Require Import NbeElPrem NbeSimClo NbeRenLaws NbeSemComplete.
Import ListNotations.

(** * Glued substitutions *)

(** [genv φ Γ Δ τ ρ δ]: the stage [δ] satisfies [φ], [ρ] reads [Γ] at [δ] in the
    model, and [τ] sends each variable of [Γ] at [δ] to a term of [Δ] glued and
    related to its computation. *)
Definition genv (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage) : Prop :=
  Instances.sat delta phi /\ wf_ctx phi Gamma /\ wf_ctx [] Delta /\ cereg rho /\
  csub_per Gamma delta var rho var rho /\
  forall n A, in_ctx Gamma n A ->
    gtie Delta (ty_subst tau (ty_dsubst delta A)) (tau n) (rho n) /\
    exists l, gl l A rho delta Delta (ty_subst tau (ty_dsubst delta A)) (tau n) (rho n).

(** An instance, at a later stage and renaming. *)
Lemma ty_later sigma xi tau delta A :
  ty_ren xi (ty_dsubst sigma (ty_subst tau (ty_dsubst delta A))) =
  ty_subst (fun n => tm_ren xi (tm_dsubst sigma (tau n))) (ty_dsubst (dcomp sigma delta) A).
Proof. rewrite ty_dsubst_subst, ty_ren_subst, ty_dsubst_comp; reflexivity. Qed.

Lemma tm_later sigma xi tau delta t :
  tm_ren xi (tm_dsubst sigma (tm_subst tau (tm_dsubst delta t))) =
  tm_subst (fun n => tm_ren xi (tm_dsubst sigma (tau n))) (tm_dsubst (dcomp sigma delta) t).
Proof. rewrite tm_dsubst_subst, tm_ren_subst, tm_dsubst_comp; reflexivity. Qed.

(** ** Closure *)

Theorem genv_later sigma xi Theta phi Gamma Delta tau rho delta :
  genv phi Gamma Delta tau rho delta -> ren_ok xi (dctx sigma Delta) Theta -> wf_ctx [] Theta ->
  genv phi Gamma Theta (fun n => tm_ren xi (tm_dsubst sigma (tau n))) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta).
Proof.
  intros (Hs & HG & _ & Gr & Hp & H) Hxi HT.
  destruct (csem_kripke _ _ _ _ _ _ _ xi sigma (csem_ctx_of _ _ HG) Hs Gr Gr Hp) as (Hs' & Gr' & _ & Hp').
  split; [exact Hs' | split; [exact HG | split; [exact HT | split; [exact Gr' | split; [exact Hp' |]]]]].
  intros n A Hn; destruct (H n A Hn) as (Hy & l & Hl).
  rewrite <- ty_later; split.
  - exact (gtie_later _ _ _ _ _ _ _ Hxi (Gr n) Hy).
  - exists l; pose proof (gl_ren _ _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ Gr) Hxi HT
      (gl_dsubst _ sigma _ _ _ _ _ _ _ Gr (Gr n) Hl)) as P; exact P.
Qed.

(** At a later stage, with no renaming. *)
Corollary genv_stage sigma phi Gamma Delta tau rho delta : genv phi Gamma Delta tau rho delta ->
  genv phi Gamma (dctx sigma Delta) (fun n => tm_ren (fun k => k) (tm_dsubst sigma (tau n)))
    (cenv_ren (fun k => k) (cenv_shift sigma rho)) (dcomp sigma delta).
Proof.
  intros Hg; exact (genv_later sigma (fun k => k) _ _ _ _ _ _ _ Hg (ren_ok_id _)
    (wf_ctx_dsubst sigma _ (proj1 (proj2 (proj2 Hg))))).
Qed.

(** ** The model at the environment *)

(** What a glued substitution's environment gives by the model's fundamental
    lemma: equal types are equal closures, and a variable's computation is
    related to itself. *)
Lemma genv_cteq_lvl phi Gamma A B : ty_eq phi Gamma A B ->
  exists l, forall Delta tau rho delta, genv phi Gamma Delta tau rho delta -> cteq l A rho delta B rho delta.
Proof.
  intros H; destruct (csem_ty_eq_of _ _ _ _ H) as (_ & l & Hl); exists l.
  intros Delta tau rho delta (Hs & _ & _ & Gr & Hp & _).
  pose proof (Hl _ _ _ _ _ Hs Gr Gr Hp) as C; rewrite !ty_subst_id in C; exact C.
Qed.

Lemma genv_cteq phi Gamma Delta tau rho delta A B : ty_eq phi Gamma A B -> genv phi Gamma Delta tau rho delta ->
  exists l, cteq l A rho delta B rho delta.
Proof.
  intros H Hg; destruct (genv_cteq_lvl _ _ _ _ H) as (l & Hl); exists l; exact (Hl _ _ _ _ Hg).
Qed.

Lemma genv_tm_eq_cper phi Gamma Delta tau rho delta t u A : tm_eq phi Gamma t u A -> genv phi Gamma Delta tau rho delta ->
  cper A rho delta (ceval t rho delta) (ceval u rho delta).
Proof.
  intros H (Hs & _ & _ & Gr & Hp & _).
  pose proof (proj2 (csem_tm_eq_of _ _ _ _ _ H) _ _ _ _ _ Hs Gr Gr Hp) as P.
  rewrite ty_subst_id, !tm_subst_id in P; exact P.
Qed.

Lemma genv_tm_cper phi Gamma Delta tau rho delta t A : has_ty phi Gamma t A -> genv phi Gamma Delta tau rho delta ->
  cper A rho delta (ceval t rho delta) (ceval t rho delta).
Proof. intros H; exact (genv_tm_eq_cper _ _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ H)). Qed.

Lemma genv_cper phi Gamma Delta tau rho delta n A : in_ctx Gamma n A -> genv phi Gamma Delta tau rho delta ->
  cper A rho delta (rho n) (rho n).
Proof.
  intros Hn (Hs & HG & _ & Gr & Hp & _).
  pose proof (csem_var phi Gamma n A (csem_ctx_of _ _ HG) Hn) as Sv.
  pose proof (proj2 Sv _ _ _ _ _ Hs Gr Gr Hp) as P; rewrite ty_subst_id in P; cbn [tm_subst] in P.
  pose proof (ccof_var n rho delta Gr) as C.
  exact (cper_l_ccof _ _ _ _ _ _ Gr (Gr n) C (cper_r_ccof _ _ _ _ _ _ Gr (Gr n) C P)).
Qed.

(** A family at a computation related to an argument's evaluation is the
    instance at the argument, by the model alone, at one level for every glued
    substitution. *)
Lemma genv_family_lvl phi Gamma A B : wf_ty phi (A :: Gamma) B ->
  exists l, forall Delta tau rho delta u x, genv phi Gamma Delta tau rho delta ->
    cper A rho delta x (ceval u rho delta) -> cteq l B (ccons x rho) delta (ty_subst1 u B) rho delta.
Proof.
  intros HB.
  destruct (csem_motive _ _ _ _ _ (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ HB))) as (l & H).
  exists l; intros Delta tau rho delta u x (Hs & _ & _ & Gr & Hp & _) Hx.
  rewrite <- (ty_subst_id A) in Hx.
  pose proof (H _ _ _ _ _ _ _ Hs Gr Gr Hp Hx) as C.
  assert (Eu : ty_subst (up var) B = B).
  { rewrite <- (ty_subst_id B) at 2; apply ty_subst_ext; intros [| n]; reflexivity. }
  rewrite Eu in C; exact C.
Qed.

Lemma genv_family_cper phi Gamma Delta tau rho delta A B u x : wf_ty phi (A :: Gamma) B ->
  genv phi Gamma Delta tau rho delta -> cper A rho delta x (ceval u rho delta) ->
  exists l, cteq l B (ccons x rho) delta (ty_subst1 u B) rho delta.
Proof.
  intros HB Hg Hx; destruct (genv_family_lvl _ _ _ _ HB) as (l & H).
  exists l; exact (H _ _ _ _ _ _ Hg Hx).
Qed.

Lemma genv_family_at phi Gamma Delta tau rho delta A B u : wf_ty phi (A :: Gamma) B -> has_ty phi Gamma u A ->
  genv phi Gamma Delta tau rho delta ->
  exists l, cteq l B (ccons (ceval u rho delta) rho) delta (ty_subst1 u B) rho delta.
Proof.
  intros HB Hu Hg; exact (genv_family_cper _ _ _ _ _ _ _ _ _ _ HB Hg (genv_tm_cper _ _ _ _ _ _ _ _ Hu Hg)).
Qed.

(** ** What the relations give *)

(** The relations of a substitution's terms to an environment are a related
    substitution from the context's environment. *)
Lemma csub_per_of_tie Delta rho : cereg rho -> wf_ctx [] Delta -> forall Gamma tau w,
  (forall n A, in_ctx Gamma n A -> gtie Delta (ty_subst tau A) (tau n) (rho (w n))) ->
  csub_per Gamma dvar tau (cenv_id Delta) (fun k => var (w k)) rho.
Proof.
  intros Gr HD Gamma; induction Gamma as [| A Gamma IH]; intros tau w H; [exact I |]; split.
  - apply (IH (stl tau) (fun k => w (S k))); intros n B Hn.
    pose proof (H _ _ (in_there _ _ _ _ Hn)) as P; rewrite ty_subst_ren in P; exact P.
  - pose proof (H _ _ (in_here _ _)) as P; rewrite ty_subst_ren in P.
    exact (cper_r_ccof _ _ _ _ _ _ (cereg_cenv_ctx Delta (fun k => k)) (creg_eval _ _ _ Gr)
      (ccof_sym _ _ (ccof_var _ _ _ Gr)) (gtie_id _ _ _ _ HD (Gr _) P)).
Qed.

Lemma genv_csub phi Gamma Delta tau rho delta : genv phi Gamma Delta tau rho delta ->
  csub_per (dctx delta Gamma) dvar tau (cenv_id Delta) var rho.
Proof.
  intros (_ & _ & HD & Gr & _ & H).
  apply (csub_per_of_tie _ _ Gr HD _ tau (fun k => k)); intros n B Hn.
  apply in_ctx_dsubst_inv in Hn as (A & HA & ->); exact (proj1 (H _ _ HA)).
Qed.

(** An instance of a type is related to its closure. *)
Theorem genv_ty_rel phi Gamma Delta tau rho delta A : wf_ty phi Gamma A -> genv phi Gamma Delta tau rho delta ->
  gty_rel Delta (ty_subst tau (ty_dsubst delta A)) A rho delta.
Proof.
  intros HA Hg sg xi Theta Hxi HT.
  pose proof (genv_later _ _ _ _ _ _ _ _ _ Hg Hxi HT) as Hg'.
  pose proof (genv_csub _ _ _ _ _ _ Hg') as E.
  destruct Hg' as (Hs & _ & _ & Gr' & _).
  destruct (csem_of_wf _ _ (wf_ty_inst _ _ _ _ HA Hs)) as (_ & l & Hl).
  pose proof (cereg_cenv_ctx Theta (fun k => k)) as GE.
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil dvar) GE Gr' E) as C; rewrite ty_subst_id, <- ty_later in C.
  exists l; rewrite <- (ty_dsubst_id (ty_ren xi _)) in C.
  pose proof (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ GE Gr') C) as C1.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE Gr' GE Gr' (ceenv_refl _) (dcomp_id_l _) (ceenv_refl _) (dcomp_id_l _) C1).
Qed.

(** An instance of a term is related to its evaluation. *)
Theorem genv_tm_tie phi Gamma Delta tau rho delta t A : has_ty phi Gamma t A -> genv phi Gamma Delta tau rho delta ->
  gtie Delta (ty_subst tau (ty_dsubst delta A)) (tm_subst tau (tm_dsubst delta t)) (ceval t rho delta).
Proof.
  intros Ht Hg sg xi Theta Hxi HT.
  pose proof (genv_later _ _ _ _ _ _ _ _ _ Hg Hxi HT) as Hg'.
  pose proof (genv_csub _ _ _ _ _ _ Hg') as E.
  destruct Hg' as (Hs & _ & _ & Gr' & _).
  pose proof (cereg_cenv_ctx Theta (fun k => k)) as GE.
  pose proof (proj2 (csem_of_has _ _ _ (has_ty_inst _ _ _ _ _ Ht Hs)) _ _ _ _ _ (Instances.sat_nil dvar) GE Gr' E) as P.
  rewrite tm_subst_id, <- ty_later, <- tm_later in P.
  destruct Hg as (_ & _ & _ & Gr & _).
  pose proof (creg_eval t _ delta Gr) as Rc.
  refine (cper_r_eq _ _ _ _ _ _ GE (creg_ren _ _ (creg_shift _ _ Rc)) _
    (cper_csim_r _ _ _ _ _ _ (ceval t (cenv_ren xi (cenv_shift sg rho)) (dcomp sg delta)) GE (proj1 (cper_reg _ _ _ _ _ P))
      (creg_eval _ _ _ Gr') (csim_refl _) (csim_dsubst _ _ _) P)).
  refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_eval _ _ _ _ Gr)) (comp_eq_ren_eval _ _ _ _))).
Qed.

(** * Examples *)

(** The empty substitution is glued at the identity stage. *)
Example genv_nil rho : cereg rho -> genv [] [] [] var rho dvar.
Proof.
  intros Gr; split; [apply Instances.sat_nil | split; [apply C_nil | split; [apply C_nil | split; [exact Gr | split; [exact I |]]]]].
  intros n A Hn; inversion Hn.
Qed.
