(** A Kan predicate of C3's completeness model, on computations: a
    line of types is Kan when two compositions in it, along equal
    directions and under equivalent cofibrations, with related lines,
    bases and tubes, and with the left side's tube agreeing with its
    base at the source, are related at the target; when a composition
    is related to its tube at the target where its cofibration holds;
    and when it is related to its base along a trivial direction. This
    file unfolds [com] at Π, Σ and path types into the right sides of
    their equations, from which the cases at those types start, and at
    a Glue type whose cofibration holds along the line into [com] at
    its [T], so that such a right side is Kan as its [T] is, while one
    whose cofibration fails somewhere along the line is related to no
    other type former. The case at [bool] is in NbeKanBool.v.

    Source: Written here, following C2's NbeKan.v (CartesianGlue),
    unchanged; C2's file follows C1c's NbeKan.v (CartesianPiSigma),
    which follows C1c's OpenKan.v, whose predicate [kan_comp] it reads
    in the completeness model, with the boundary equations [E_com_tube]
    and [E_com_refl] added, since a composition at a path type reads
    its endpoints by them. Departure: C2's [cteq] reads the right side
    by its head (NbePer.v), so the right side may be a Glue type whose
    cofibration holds along the line, which composes as its [T] by
    C2's evaluation (Evaluation.v, after Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 2, p. 4); [ckan_at_glue_r] reduces it to [T].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSemComPrem, CartesianCircle.Typing,
    CartesianCircle.NbeNeIf, CartesianCircle.NbePerShiftGlue,
    CartesianInterval.Semantics, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision.
From Loquat.CartesianCircle Require Export NbeSemComPrem.
From Loquat.CartesianCircle Require Import Typing NbeNeIf NbePerShiftGlue.
Import ListNotations.

(** * The predicate *)

(** [ckan_at A A' ρ ρ' δ]: compositions in the lines [A] under [ρ] and
    [A'] under [ρ'], whose dimension [0] is the direction of
    composition, are related at the target, to their tube at the target
    where the cofibration holds, and to their base along a trivial
    direction. The right side may differ from the left in its
    directions and its cofibration, as the congruence [E_com] allows. *)
Definition ckan_at (A A' : ty) (rho rho' : cenv) (delta : stage) : Prop :=
  forall r r1 r' r1' a a' t t' b b',
  dsubst delta r = dsubst delta r1 -> dsubst delta r' = dsubst delta r1' ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a') ->
  (forall sigma x, cteq A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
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

(** [ckan A]: the line [A] is Kan at every right side, environments
    and stage. A line whose type has a family, at Σ or Π, is asked
    [ckan_at] only where its family can be read at the filler, since
    relating [B[F/x]] under [ρ] to [B] under [F] consed to [ρ] is the
    substitution lemma of evaluation that the semantic judgments avoid
    (NbeSubst.v). *)
Definition ckan (A : ty) : Prop :=
  forall A' rho rho' delta, cereg rho -> cereg rho' -> ckan_at A A' rho rho' delta.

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
Lemma decide_call_at c delta sigma x : decide [] (csubst delta (call c)) = true ->
  decide [] (csubst (dscons x (dcomp sigma delta)) c) = true.
Proof.
  intros H; apply (decide_dcomp _ sigma) in H; apply decide_sound in H; cbn [csubst] in H.
  apply (E_all_elim _ _ x) in H; apply decide_complete; unfold csubst1 in H.
  rewrite csubst_comp in H; erewrite csubst_ext; [exact H |].
  intros [| n]; [reflexivity |]; cbn; now rewrite dsubst_comp, dsubst_id.
Qed.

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

(** So a right side that is such a Glue type is Kan as its [T] is. *)
Lemma ckan_at_glue_r A c T f B rho rho' delta : cereg rho -> cereg rho' ->
  decide [] (csubst delta (call c)) = true ->
  ckan_at A T rho rho' delta -> ckan_at A (TGlue c T f B) rho rho' delta.
Proof.
  intros G G' Hc K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (HA' : forall sigma x, cteq A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
                  T (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x; specialize (HA sigma x); rewrite cteq_head_r in HA |- *.
    cbn [ty_head] in HA; rewrite (decide_call_at _ _ sigma x Hc) in HA; exact HA. }
  destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA' Hb Ht Htb) as (P & Q).
  split; [| exact Q].
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
           (ccof_sym _ _ (ccof_com_glue_on _ _ _ _ _ _ _ _ _ _ _ G' Hc)) P).
Qed.

(** Where the cofibration does not hold along the line, a Glue type is
    related along it to no left side whose head is another type former,
    so such a pair is Kan vacuously. *)
Lemma ckan_at_glue_off A c T f B rho rho' delta :
  match A with TGlue _ _ _ _ => False | _ => True end ->
  decide [] (csubst delta (call c)) = false -> ckan_at A (TGlue c T f B) rho rho' delta.
Proof.
  intros HA0 Hc r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  specialize (HA dshift (dvar 0)).
  destruct (decide [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c)) eqn:Hd.
  - enough (E : decide [] (csubst delta (call c)) = true) by congruence.
    apply decide_complete; cbn [csubst]; apply E_all_intro; exact (decide_sound _ _ Hd).
  - destruct A; cbn [cteq ty_head] in HA; rewrite ?Hd in HA; first [exact HA | exact HA0].
Qed.
