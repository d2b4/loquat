(** The parts of C4's Π and Σ types at a glued substitution (GluingEnv.v), for
    their semantic rules. The type's derivation in the gluing family (Gluing.v)
    comes from its closure in the completeness model, at the total relations of
    its parts (GluingTotal.v), so the semantic judgments of the parts say that
    an instance lies in them, at every renaming and later stage; the type's
    reading then comes from its relation to the closure ([genv_ty_rel]), as the
    decision of 2026-11-05 in docs/process/decisions.md proposes. Part (n4d4a)
    of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingPiSigma.v (CartesianCircle).
    Departures: levels stand where C3 has shapes, and a clause's parts are at
    every renaming, not only those that type, so the model supplies the
    derivations.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingSemantic.
From Loquat.CartesianUniverses Require Import GluingReflect NbeSemComplete.
Import ListNotations.

(** * Readings and derivations *)

(** A term's computation, renamed, is its evaluation at the renamed environment. *)
Lemma comp_eq_eval_ren t xi rho delta : cereg rho ->
  comp_eq (cren xi (ceval t rho delta)) (ceval t (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta)).
Proof.
  intros G.
  exact (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ (creg_eval _ _ _ G))))
    (comp_eq_eval_kripke _ _ _ _ _ G)).
Qed.

Lemma nbety_of_cteq k Gamma T C rho delta N : cereg rho ->
  cteq k T (cenv_id Gamma) dvar C rho delta -> crbty C rho delta N -> nbety Gamma T N.
Proof.
  intros Gr D HN.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as GE.
  destruct (cteq_crbty _ _ _ _ _ _ _ GE Gr D) as (N' & (m & H1) & H2).
  rewrite <- (crbty_unique _ _ _ _ _ Gr H2 HN); exists m; exact H1.
Qed.

Lemma gty_rel_id Gamma T C rho delta : cereg rho -> wf_ctx [] Gamma -> gty_rel Gamma T C rho delta ->
  exists k, cteq k T (cenv_id Gamma) dvar C rho delta.
Proof.
  intros Gr Wd Rel.
  destruct (Rel dvar (fun n => n) Gamma ltac:(rewrite dctx_id; apply ren_ok_id) Wd) as (k & C0); exists k.
  rewrite ty_ren_id, ty_dsubst_id in C0.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as GE.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)) as Gs.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE Gs GE Gr (ceenv_refl _) (seq_refl _) (ceenv_ren_id_shift _ Gr) (dcomp_id_l _) C0).
Qed.

(** A type related to a closure reads as the closure does. *)
Lemma gty_rel_nbety Gamma T C rho delta N : cereg rho -> wf_ctx [] Gamma ->
  gty_rel Gamma T C rho delta -> crbty C rho delta N -> nbety Gamma T N.
Proof.
  intros Gr HG H HN; destruct (gty_rel_id _ _ _ _ _ Gr HG H) as (k & D).
  exact (nbety_of_cteq _ _ _ _ _ _ _ Gr D HN).
Qed.

(** A type's instance at a glued substitution reads as its closure does. *)
Lemma genv_nbety phi Gamma Delta tau rho delta A N : wf_ty phi Gamma A ->
  genv phi Gamma Delta tau rho delta -> crbty A rho delta N ->
  nbety Delta (ty_subst tau (ty_dsubst delta A)) N.
Proof.
  intros HA Hg HN; pose proof Hg as (_ & _ & HD & Gr & _).
  exact (gty_rel_nbety _ _ _ _ _ _ Gr HD (genv_ty_rel _ _ _ _ _ _ _ HA Hg) HN).
Qed.

(** An instance of a family under a binder, at a later stage and renaming. *)
Lemma ty_later_up sigma xi tau delta B b :
  ty_subst1 b (ty_ren (up_ren xi) (ty_dsubst sigma (ty_subst (up tau) (ty_dsubst delta B)))) =
  ty_subst (scons b (fun n => tm_ren xi (tm_dsubst sigma (tau n)))) (ty_dsubst (dcomp sigma delta) B).
Proof.
  pose proof (ty_later sigma xi tau delta (TPi TBool B)) as E.
  cbn [ty_ren ty_dsubst ty_subst] in E; injection E as E.
  rewrite E, ty_subst1_up; reflexivity.
Qed.

(** * A Π or Σ type's parts *)

(** The total relations of the parts at a level. *)
Definition gpa l A rho delta : (nat -> nat) -> stage -> gtype :=
  fun xi s => gtot l (gels l) A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta).
Definition gea l A rho delta : (nat -> nat) -> stage -> gterm :=
  fun xi s => etot l (gels l) A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta).
Definition gpb l B rho delta : (nat -> nat) -> stage -> comp -> gtype :=
  fun xi s x => gtot l (gels l) B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta).
Definition geb l B rho delta : (nat -> nat) -> stage -> comp -> gterm :=
  fun xi s x => etot l (gels l) B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta).

Section Parts.
  Variables (phi : list cof) (Gamma : list ty) (A B : ty) (l : nat).
  Hypothesis WA : wf_ty phi Gamma A.
  Hypothesis IA : forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
    gty l A rho delta Delta (ty_subst tau (ty_dsubst delta A)).
  Hypothesis IB : forall Delta tau rho delta, genv phi (A :: Gamma) Delta tau rho delta ->
    gty l B rho delta Delta (ty_subst tau (ty_dsubst delta B)).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.
  Hypothesis HA : forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)
    (gpa l A rho delta xi s) (gea l A rho delta xi s).

  (** The instances of the parts lie in their total relations. *)
  Lemma genv_gfam : gfam A rho delta (gpa l A rho delta) (gea l A rho delta) (gpb l B rho delta) Delta
    (ty_subst tau (ty_dsubst delta A)) (ty_subst (up tau) (ty_dsubst delta B)).
  Proof.
    pose proof Hg as (_ & _ & _ & Gr & _).
    split; [exact (genv_ty_rel _ _ _ _ _ _ _ WA Hg) |].
    intros sigma xi Theta Hxi HT.
    pose proof (genv_later sigma xi _ _ _ _ _ _ _ Hg Hxi HT) as Hg'.
    pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gr'.
    split.
    - rewrite ty_later; exact (gty_at _ _ _ _ _ _ Gr' (IA _ _ _ _ Hg')).
    - intros b x Hx Hb Ht; rewrite ty_later in Hb, Ht.
      pose proof (genv_cons _ _ _ _ _ _ A b x l Hg' WA Hx Ht (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gr HA Hb)) as Hc.
      rewrite ty_later_up.
      exact (gty_at _ _ _ _ _ _ (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) Gr') (IB _ _ _ _ Hc)).
  Qed.

  (** Given the variable related at the domain, the parts' normal types. *)
  Lemma genv_bind_parts : forall (HB : forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
      glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (gpb l B rho delta xi s x) (geb l B rho delta xi s x)),
    cper A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta)
      (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) ->
    exists NA NB, crbty A rho delta NA /\
      crbty B (ccons (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0))
                 (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) NB /\
      nfty_of Delta (ty_subst tau (ty_dsubst delta A)) NA /\
      nfty_of (ty_subst tau (ty_dsubst delta A) :: Delta) (ty_subst (up tau) (ty_dsubst delta B)) NB.
  Proof.
    intros HB Px.
    pose proof Hg as (_ & _ & HD & Gr & _).
    pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ WA) as W1.
    pose proof (C_cons _ _ _ HD W1) as Wc.
    pose proof (fun xi s => proj1 (glu_grr _ _ _ _ _ _ (HA xi s) (cereg_ren xi _ (cereg_shift s _ Gr)))) as RA.
    pose proof (gout_var _ _ _ _ _ _ _ _ _ Gr RA Px Wc genv_gfam) as Hv.
    exact (gfam_parts_id _ _ A B rho delta _ _ _ _ Delta _ _ Gr HD HA HB Px Hv genv_gfam).
  Qed.
End Parts.
