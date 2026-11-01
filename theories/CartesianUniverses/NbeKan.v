(** A Kan predicate of C4's completeness model, on computations (C4's
    Norm, part (n3d8g2), docs/plans/c4-norm.md): a line of types is Kan
    at a level when two compositions in it, along equal directions and
    under equivalent cofibrations, with lines equal at that level and
    related bases and tubes, and with the left side's tube agreeing
    with its base at the source, are related at the target; when a
    composition is related to its tube at the target where its
    cofibration holds; and when it is related to its base along a
    trivial direction. This file unfolds [com] at Π, Σ and path types
    into the right sides of their equations, from which the cases at
    those types start, and at a Glue type whose cofibration holds along
    the line into [com] at its [T], so that such a right side is Kan as
    its [T] is, while one whose cofibration fails somewhere along the
    line is related to no other type former. The case at [bool] is in
    NbeKanBool.v.

    Source: Written here, following C3's NbeKan.v (CartesianCircle),
    unchanged but for its imports and C4's relations. Departures: C4's
    [cteq] has a level, so [ckan_at] takes one, at which the lines are
    equal, and [ckan] asks it at every level (the decision of
    2026-11-01 on the Kan predicate's level and right sides); C3's
    [cteq] reads the right side at its head, where C4's derivations
    unfold it only against a left side at its head, so a right side
    that is a Glue type on its cofibration is reduced to its [T] by
    symmetry and NbePerUnfold.v's [teq_glue_l_inv]
    ([cteq_glue_on_r]), and one off its cofibration is related to no
    left side at another head nor to a decoding, by inversion. C3's
    file follows C2's and C1c's NbeKan.v, and through them C1c's
    OpenKan.v, whose predicate [kan_comp] it reads in the completeness
    model, with the boundary equations [E_com_tube] and [E_com_refl];
    a composition at a Glue type on its cofibration composes as its [T]
    by the evaluation (Evaluation.v, after Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 2, p. 4).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemComPrem,
    CartesianUniverses.Typing, CartesianUniverses.NbeNeIf,
    CartesianUniverses.NbeBeta, CartesianUniverses.NbePerUnfold,
    CartesianInterval.Semantics, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeSemComPrem.
From Loquat.CartesianUniverses Require Import Typing NbeNeIf NbeBeta NbePerUnfold.
Import ListNotations.

(** * The predicate *)

(** [ckan_at l A A' ρ ρ' δ]: compositions in the lines [A] under [ρ]
    and [A'] under [ρ'], equal at the level [l], whose dimension [0] is
    the direction of composition, are related at the target, to their tube at the target
    where the cofibration holds, and to their base along a trivial
    direction. The right side may differ from the left in its
    directions and its cofibration, as the congruence [E_com] allows. *)
Definition ckan_at (l : nat) (A A' : ty) (rho rho' : cenv) (delta : stage) : Prop :=
  forall r r1 r' r1' a a' t t' b b',
  dsubst delta r = dsubst delta r1 -> dsubst delta r' = dsubst delta r1' ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a') ->
  (forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) ->
  cper A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))) ->
  cper A rho (dscons (dsubst delta r') delta)
    (ceval (com A r r' a t b) rho delta) (ceval (com A' r1 r1' a' t' b') rho' delta) /\
  (Semantics.sat delta a -> cper A rho (dscons (dsubst delta r') delta)
     (ceval (com A r r' a t b) rho delta) (ceval t' rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper A rho (dscons (dsubst delta r') delta)
     (ceval (com A r r' a t b) rho delta) (ceval b' rho' delta)).

(** [ckan A]: the line [A] is Kan at every level, right side,
    environments and stage. A line whose type has a family, at Σ or Π,
    is asked [ckan_at] only where its family can be read at the filler, since
    relating [B[F/x]] under [ρ] to [B] under [F] consed to [ρ] is the
    substitution lemma of evaluation that the semantic judgments avoid
    (NbeSubst.v). *)
Definition ckan (A : ty) : Prop :=
  forall l A' rho rho' delta, cereg rho -> cereg rho' -> ckan_at l A A' rho rho' delta.

(** * Unfolding [com] at Π, Σ and path types *)

(** A term that evaluates as another with one fuel less is cofinal
    with it. *)
Lemma ccof_unfold t u rho delta : cereg rho ->
  (forall n e sigma, eval (S n) t e delta sigma = eval n u e delta sigma) ->
  ccof (ceval t rho delta) (ceval u rho delta).
Proof.
  intros G E; split; intros m; [exists m | exists (S m)]; intros sigma; unfold ceval.
  - destruct m as [| n]; [exact I |]; rewrite E; apply eval_le; [lia | apply env_le_refl].
  - rewrite E; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

Lemma ccof_com_pi A B r r' a t b rho delta : cereg rho ->
  ccof (ceval (com (TPi A B) r r' a t b) rho delta) (ceval (com_pi A B r r' a t b) rho delta).
Proof. intros G; apply ccof_unfold; [exact G | intros; reflexivity]. Qed.

Lemma ccof_com_sigma A B r r' a t b rho delta : cereg rho ->
  ccof (ceval (com (TSigma A B) r r' a t b) rho delta)
    (ceval (com_sigma A B r r' a t b) rho delta).
Proof. intros G; apply ccof_unfold; [exact G | intros; reflexivity]. Qed.

Lemma ccof_com_path A a0 a1 r r' a t b rho delta : cereg rho ->
  ccof (ceval (com (TPath A a0 a1) r r' a t b) rho delta)
    (ceval (com_path A a0 a1 r r' a t b) rho delta).
Proof. intros G; apply ccof_unfold; [exact G | intros; reflexivity]. Qed.

(** * A Glue type on its cofibration along the line *)

(** Where the cofibration of a Glue type holds along the whole line,
    composition in it evaluates as composition in its [T]
    (Evaluation.v), and the line is [T]'s at each of its stages. *)
Lemma ccof_com_glue_on c T f B r r' a t b rho delta : cereg rho ->
  decide [] (csubst delta (call c)) = true ->
  ccof (ceval (com (TGlue c T f B) r r' a t b) rho delta) (ceval (com T r r' a t b) rho delta).
Proof.
  intros G H; apply ccof_unfold; [exact G |]; intros n e sigma.
  change (eval (S n) (com (TGlue c T f B) r r' a t b) e delta sigma)
    with (if decide [] (csubst (dcomp sigma delta) (call c))
          then eval n (com T r r' a t b) e delta sigma
          else eval n (com_glue c T f B r r' a t b) e delta sigma).
  rewrite (decide_dcomp _ sigma _ H); reflexivity.
Qed.

(** A right closure that is a Glue type on its cofibration is equal
    to whatever its [T] is equal to. *)
Lemma cteq_glue_on_r l A rho delta c T f B rho' delta' : cereg rho -> cereg rho' ->
  decide [] (csubst delta' c) = true ->
  cteq l A rho delta (TGlue c T f B) rho' delta' -> cteq l A rho delta T rho' delta'.
Proof.
  intros G G' Hc H; apply cteq_sym; [exact G' | exact G |].
  apply cteq_sym in H; [| exact G | exact G'].
  destruct H as (R & D); exists R; exact (teq_glue_l_inv _ _ _ _ _ _ _ _ _ _ _ _ Hc D).
Qed.

(** So a right side that is such a Glue type is Kan as its [T] is. *)
Lemma ckan_at_glue_r l A c T f B rho rho' delta : cereg rho -> cereg rho' ->
  decide [] (csubst delta (call c)) = true ->
  ckan_at l A T rho rho' delta -> ckan_at l A (TGlue c T f B) rho rho' delta.
Proof.
  intros G G' Hc K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (HA' : forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
                  T (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x; apply (cteq_glue_on_r _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      (decide_call_at _ _ sigma x Hc) (HA sigma x)). }
  destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA' Hb Ht Htb) as (P & Q).
  split; [| exact Q].
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
           (ccof_sym _ _ (ccof_com_glue_on _ _ _ _ _ _ _ _ _ _ _ G' Hc)) P).
Qed.

(** Where the cofibration does not hold along the line, a Glue type is
    related along it to no left side whose head is another type former,
    nor to the decoding of a code, so such a pair is Kan vacuously. *)
Lemma ckan_at_glue_off l A c T f B rho rho' delta :
  match A with TGlue _ _ _ _ | TEl _ => False | _ => True end ->
  decide [] (csubst delta (call c)) = false -> ckan_at l A (TGlue c T f B) rho rho' delta.
Proof.
  intros HA0 Hc r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  destruct (HA dshift (dvar 0)) as (R & D).
  destruct (decide [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c)) eqn:Hd.
  - enough (E : decide [] (csubst delta (call c)) = true) by congruence.
    apply decide_complete; cbn [csubst]; apply E_all_intro; exact (decide_sound _ _ Hd).
  - destruct A; try contradiction; inversion D; subst; congruence.
Qed.
