(** The bound variable for reflection and reification at C4's gluing family
    (GluingReflectBase.v): reflected at a Π or Σ type's domain, it is in the
    completeness model and, given reflection at the domain's closures, glued
    to its reflection at every later stage ([gout_var]), as the parts'
    normal types ask (GluingParts.v). Part (n4c5b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following the [Hx] of C3's GluingReflection.v
    (CartesianCircle). Departure: the variable's reflection is related in the
    model through the derivation at the Π or Σ type, which [gfam] does not
    hold.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingReflectEl,
    CartesianUniverses.GluingLevels, CartesianUniverses.GluingParts,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeKanElLeft,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbePerLeft,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSubst, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.Presupposition, CartesianUniverses.ReadingLaws,
    CartesianUniverses.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingReflectEl GluingLevels GluingParts.
From Loquat.CartesianUniverses Require Import ContextLaws NbeCperStat NbeKanElLeft NbeNeApp NbePerExt NbePerLeft
  NbeSemDsubst NbeSubst NbeSubstWk Presupposition ReadingLaws.
Import ListNotations.

(** * The variable *)

Lemma cper_creflect l A rho delta e : cereg rho -> nterm e -> cteq l A rho delta A rho delta ->
  cper A rho delta (creflect A rho delta e) (creflect A rho delta e).
Proof.
  intros Gr He (R & D); apply (cper_iff _ _ _ _ _ _ _ _ _ _ Gr Gr D).
  exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ Gr Gr He D).
Qed.

Lemma nterm_var k : nterm (var k).
Proof. split; [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate]. Qed.

Lemma cvar0_pi A B rho delta c : cereg rho -> cper (TPi A B) rho delta c c ->
  cper A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta)
    (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)).
Proof.
  intros Gr (l & R & D & _).
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D Gr Gr dvar) as (R' & D' & _).
  pose proof (cereg_shift dvar _ Gr) as Gs.
  destruct (teq_pi_id l (uels l) (fun j _ => uels_creg l j) (fun j Hj => proj2 (uels_laws l j Hj))
    _ _ _ _ _ _ _ _ _ S Gs Gs D') as (RA & DA & _).
  exact (cper_creflect l _ _ _ _ (cereg_ren S _ Gs) (nterm_var 0) (ex_intro _ RA DA)).
Qed.

(** The variable, reflected at the domain, is glued to it at every later
    stage, given reflection at the domain's closures. *)
Lemma gout_var A rho delta PA EA PB Gamma T1 T2 : cereg rho ->
  (forall xi s, grefl A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  cper A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta)
    (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) ->
  wf_ctx [] (T1 :: Gamma) -> gfam A rho delta PA EA PB Gamma T1 T2 ->
  gout EA S dvar (T1 :: Gamma) (ty_ren S T1) (var 0) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)).
Proof.
  intros Gr RA Px Wc Hf tau.
  pose proof (wf_ctx_dsubst tau _ Wc) as Wt.
  assert (Hxi : ren_ok S (dctx tau Gamma) (dctx tau (T1 :: Gamma))) by exact (ren_ok_shift _ _).
  destruct (Hf tau S _ Hxi Wt) as [H1 _].
  assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by exact (cereg_ren _ _ (cereg_shift _ _ Gr)).
  assert (G2 : cereg (cenv_ren S (cenv_shift tau rho))) by exact (cereg_ren _ _ (cereg_shift _ _ Gr)).
  assert (Ee : ceenv (cenv_shift tau (cenv_ren S (cenv_shift dvar rho))) (cenv_ren S (cenv_shift tau rho)))
    by exact (ceenv_sym _ _ (ceenv_ren_shift S tau dvar rho Gr)).
  assert (Sd : seq (dcomp tau (dcomp dvar delta)) (dcomp tau delta)) by (exact (seq_sym _ _ (dcomp_assoc _ _ _))).
  rewrite ty_dsubst_ren; cbn [tm_dsubst].
  refine (RA S tau _ _ _ (var 0) _ H1 _ _ _).
  - exact (no_var _ _ _ (T_var _ _ _ _ Wt (in_here _ _))).
  - exact (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G1) G2 Ee Sd (cper_shift _ _ _ _ _ tau G1 Px)).
  - refine (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id _ tau (creg_reflect _ _ _ _ G1))) _).
    apply rcof_req; intros m.
    apply req_reflect; [intros k s; exact (Ee k m s) | exact Sd].
Qed.

(** [gout] at the identity stage. *)
Lemma gout_self l A rho delta PA EA xi Delta T b x : cereg rho -> creg x ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  gout EA xi dvar Delta T b x -> EA xi dvar Delta T b x.
Proof.
  intros Gr Rx HA H; pose proof (H dvar) as H0.
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in H0.
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ (HA xi dvar) (cereg_ren _ _ (cereg_shift _ _ Gr)) Rx (comp_eq_shift_dvar _ Rx) H0).
Qed.

(** * Examples *)

(** A variable is a neutral term of the model. *)
Example nterm_var0 : nterm (var 0).
Proof. exact (nterm_var 0). Qed.
