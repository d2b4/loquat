(** The parts of a Glue closure related to a Glue type, for C4's
    checker. Two Glue closures whose cofibrations do not hold are equal
    in the model only by its Glue clause, which relates their bases and
    makes their cofibrations agree at every stage ([cteq_glue_base], by
    NbeKanGlueClauses.v's [teq_glue_glue_inv]).
    A closure related to a type equal to a Glue type whose cofibration
    does not hold, once unfolded to a Glue closure, is related to that
    Glue type ([crel_glue_clo], by CheckerParts.v's [crel_cwhd]); when
    the closure's cofibration does not hold at its stage, as
    CheckerGlueHead.v's [read_glue] finds it, its base is related to
    the type's base, and its cofibration is equivalent to the type's,
    the two having one canonical form (FacesCanon.v's [ccanon_agree])
    ([crel_glue_base]). Under hypotheses that entail the type's
    cofibration, the closure's fiber is related to the type's, face by
    face, at each face's unifier, where both cofibrations hold and the
    model relates Glue types by their fibers (NbeKanIcomAlign.v's
    [cteq_glue_on]) ([crel_glue_fiber]). Part (e3d3d3d1) of C4's Dec
    (docs/plans/c4-dec.md).

    Source: Written here, for C4's model, after CheckerPathHead.v's
    [crel_path_at] and [crel_path_line].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws FacesCanon.
From Loquat.CartesianUniverses Require Import NbeSemComplete NbeSemDsubst NbeKanIcomAlign NbeKanGlueClauses
  Presupposition CheckerCtx CheckerHead CheckerParts CheckerConvFaces CheckerPointed.
Import ListNotations.

(** * Glue closures equal in the model *)

(** Two Glue closures whose cofibrations do not hold at their stages
    are equal by the model's Glue clause: their cofibrations agree at
    every stage, and their bases are equal (NbeKanGlueClauses.v's
    [teq_glue_glue_inv], whose bases are at the identity shift). *)
Lemma cteq_glue_base l a T f B rho delta a' T' f' B' rho' delta' : cereg rho -> cereg rho' ->
  decide [] (csubst delta a) = false -> decide [] (csubst delta' a') = false ->
  cteq l (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  (forall sigma, decide [] (csubst (dcomp sigma delta) a) = decide [] (csubst (dcomp sigma delta') a')) /\
  cteq l B rho delta B' rho' delta'.
Proof.
  intros G G' Ha Ha' (R & H); destruct (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Ha' H) as (Ag & HB & _).
  split; [exact Ag |].
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') G G' (ceenv_shift_dvar _ G)
    (dcomp_id_l _) (ceenv_shift_dvar _ G') (dcomp_id_l _) (HB dvar)).
Qed.

(** * A closure related to a Glue type *)

(** A closure related to a type equal to a Glue type whose cofibration
    does not hold, unfolded at a fuel to a Glue closure, is related to
    the Glue type. *)
Theorem crel_glue_clo Gamma T c X f B A rho delta m a' T' f' B' rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  crel_ty Gamma (TGlue c X f B) (TGlue a' T' f' B', rho', delta').
Proof.
  intros HC E Nc Ew.
  assert (Hl : forall rho0, lhead (TGlue c X f B) rho0 dvar)
    by (intros rho0; unfold lhead; rewrite csubst_id; exact (decide_not_entails _ _ Nc)).
  pose proof (crel_cwhd _ _ _ _ _ _ m HC E Hl) as H; rewrite Ew in H; exact H.
Qed.

(** When the Glue closure's cofibration does not hold at its stage, its
    base is related to the type's, and its cofibration is equivalent to
    the type's. *)
Theorem crel_glue_base Gamma T c X f B A rho delta m a' T' f' B' rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false ->
  crel_ty Gamma B (B', rho', delta') /\ entails [c] (csubst delta' a') /\ entails [csubst delta' a'] c.
Proof.
  intros HC E Nc Ew Hd; destruct (crel_glue_clo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew) as (Gr & l & H).
  pose proof (decide_not_entails _ _ Nc) as Hc; rewrite <- (csubst_id c) in Hc.
  pose proof (fun xi => cteq_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ xi) (cereg_ren xi _ Gr) Hc Hd (H xi))
    as P.
  pose proof (ccanon_agree _ _ _ _ (proj1 (P (fun k => k)))) as Ec; rewrite csubst_id in Ec, Hc.
  split; [split; [exact Gr | exists l; intros xi; exact (proj2 (P xi))] |].
  exact (conj (ccanon_cut _ _ Hc Hd Ec) (ccanon_cut _ _ Hd Hc (eq_sym Ec))).
Qed.

(** Under hypotheses that entail the type's cofibration, the Glue
    closure's fiber is related to the type's, face by face. *)
Theorem crel_glue_fiber psi Gamma T c X f B A rho delta m a' T' f' B' rho' delta' : crel_ty Gamma T (A, rho, delta) ->
  ty_eq [] Gamma (TGlue c X f B) T -> ~ entails [] c -> cwhd m A rho delta = (TGlue a' T' f' B', rho', delta') ->
  decide [] (csubst delta' a') = false -> entails psi c -> crel_ty_cof psi Gamma X (T', rho', delta').
Proof.
  intros HC E Nc Ew Hd Hpc; pose proof (crel_glue_clo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HC E Nc Ew) as HG.
  pose proof (decide_not_entails _ _ Nc) as Hc; rewrite <- (csubst_id c) in Hc.
  assert (Ag : forall sigma, decide [] (csubst (dcomp sigma dvar) c) = decide [] (csubst (dcomp sigma delta') a'))
    by (destruct HG as (_ & l0 & H0); destruct (H0 (fun k => k)) as (R0 & D0);
        exact (proj1 (teq_glue_glue_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Hd D0))).
  split; [exact (proj1 HG) |]; apply Forall_forall; intros F HF; unfold crel_face.
  destruct (solve dvar F) as [theta |] eqn:Hs; [| exact I].
  pose proof (pointed_sat _ _ _ HF Hs) as Hsat.
  destruct (crel_ty_at theta _ _ _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ E)) HG) as (Gr' & l & H'); cbn [ty_dsubst] in H'.
  split; [exact Gr' |]; exists l; intros xi.
  assert (Hsc : Semantics.sat theta c) by exact (entails_sound _ _ Hpc theta (proj1 (instances_sat_iff theta psi) Hsat)).
  assert (H1 : decide [] (csubst dvar (csubst theta c)) = true)
    by (rewrite csubst_id; exact (decide_complete _ _ (sat_entails_nil _ _ Hsc))).
  assert (H2 : decide [] (csubst (dcomp theta delta') a') = true)
    by (rewrite <- Ag; apply (proj2 (decide_stage_sat _ _ _)); rewrite csubst_id; exact Hsc).
  exact (cteq_glue_on _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_cenv_ctx _ _) (cereg_ren _ _ Gr') H1 H2 (H' xi)).
Qed.

(** * Examples *)

(** Glue closures at [i = 0] and at [j = 0] are not equal in the model:
    their cofibrations disagree at the stage that sends [i] to [0] and
    [j] to [1]. *)
Example cteq_glue_disagree l T f B rho T' f' B' rho' :
  ~ cteq l (TGlue (ceq (dvar 0) d0) T f B) rho dvar (TGlue (ceq (dvar 1) d0) T' f' B') rho' dvar.
Proof.
  intros (R & D); pose proof (proj1 (teq_glue_glue_inv l (ceq (dvar 0) d0) T f B (ceq (dvar 1) d0) T' f' B' rho dvar
    rho' dvar R eq_refl eq_refl D) (dscons d0 (dscons d1 dvar))) as H.
  vm_compute in H; discriminate H.
Qed.
