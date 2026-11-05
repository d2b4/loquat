(** The Kan clause at the decodings of [com_u]'s codes reduced to the
    stages where their cofibrations fail (C4's Norm, part (n3d8h2a),
    docs/plans/c4-norm.md). The clause at a code ([ukel], NbeKanClause.v)
    asks [ucl] at every renaming of it at every stage, which is [ucl] at
    the code evaluated in the moved closure ([comp_eq_eval_kripke]),
    where NbeKanUHyps.v's bundle holds too ([cuhyps_move]). There, where
    the cofibration [α ∨ r = r'] holds, the code is cofinal with its
    part, a split of the tube at the target and the base
    ([ccof_com_u_on]), whose clause the relation at [TU j] of the two
    parts gives ([cuhyps_part]; [urel] asks [ukel]), moved by
    NbeCofReadings.v's [ucl_cof] ([cuhyps_ucl_on]). So [cuhyps_kan] holds
    given the clause at the stages where the cofibrations fail
    ([cuhyps_off], [cuhyps_kan_off]), which parts (n3d8h2c) and
    (n3d8h2b) are to give, and the equivalences related at every
    bundle ([cuhyps_equiv]), which NbeKanUEquiv.v's
    [cuhyps_equiv_bundle] gives.

    Source: Written here, after NbeKanU.v's [ccof_com_u_part] and
    NbeKanLineEl.v's [ucl_of_ukel]; C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision, CartesianInterval.InstanceLaws, CartesianUniverses.ComU,
    CartesianUniverses.NbeKanU, CartesianUniverses.NbeKanUCong,
    CartesianUniverses.NbeKanLineEl, CartesianUniverses.NbeCofReadings,
    CartesianUniverses.NbeGlueReadings, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbeSemEl, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Import ComU NbeKanU NbeKanLineEl NbeCofReadings NbeGlueReadings
  NbePerLaws NbeSemEl.
From Loquat.CartesianUniverses Require Export NbeKanUCong.
Import ListNotations.

(** * The stages where the cofibration holds *)

(** Where its cofibration holds, a [com_u] code is cofinal with its
    part. *)
Lemma ccof_com_u_on r r' a t b rho delta : cereg rho -> Semantics.sat delta (cor a (ceq r r')) ->
  ccof (ceval (com_u r r' a t b) rho delta) (ceval (tsplit a (tm_dsubst1 r' t) (ceq r r') b) rho delta).
Proof.
  intros G Hc.
  refine (ccof_trans _ _ _ (ccof_sym _ _ (ccof_unfold (com (TU 0) r r' a t b) (com_u r r' a t b) rho delta G
            (fun n e sigma => eq_refl))) _).
  exact (ccof_com_u_part 0 r r' a t b rho delta G Hc).
Qed.

(** The clauses at the identity stage where the cofibration holds, from
    the parts' relation at the universe. *)
Lemma cuhyps_ucl_on j r r1 r' r1' a a' t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta -> Semantics.sat delta (cor a (ceq r r')) ->
  ucl (teq j) (ceval (com_u r r' a t b) rho delta) /\ ucl (teq j) (ceval (com_u r1 r1' a' t' b') rho' delta).
Proof.
  intros G G' H Ed.
  assert (Ed' : Semantics.sat delta (cor a' (ceq r1 r1')))
    by exact (proj1 (sat_dvar_iff _ _) (proj1 (cuhyps_sat _ _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar)
                                          (proj2 (sat_dvar_iff _ _) Ed))).
  pose proof (cuhyps_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Ed) as U.
  apply cper_univ_iff in U; destruct U as (_ & _ & _ & _ & K & K').
  pose proof (creg_eval (tsplit a (tm_dsubst1 r' t) (ceq r r') b) _ delta G) as CP.
  pose proof (creg_eval (tsplit a' (tm_dsubst1 r1' t') (ceq r1 r1') b') _ delta G') as CP'.
  split.
  - refine (ucl_cof _ _ _ CP (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_com_u_on _ _ _ _ _ _ _ G Ed)) _).
    exact (ucl_of_ukel _ _ _ CP CP (comp_eq_refl _) K).
  - refine (ucl_cof _ _ _ CP' (creg_eval _ _ _ G') (ccof_sym _ _ (ccof_com_u_on _ _ _ _ _ _ _ G' Ed')) _).
    exact (ucl_of_ukel _ _ _ CP' CP' (comp_eq_refl _) K').
Qed.

(** [cuhyps_off j ρ ρ' δ]: the clauses at the identity stage of the two
    [com_u] codes of every bundle whose cofibrations fail. *)
Definition cuhyps_off (j : nat) (rho rho' : cenv) (delta : stage) : Prop :=
  forall r r1 r' r1' a a' t t' b b', cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta ->
  decide [] (csubst delta (cor a (ceq r r'))) = false ->
  ucl (teq j) (ceval (com_u r r' a t b) rho delta) /\ ucl (teq j) (ceval (com_u r1 r1' a' t' b') rho' delta).

(** The clauses at the identity stage, given them where the
    cofibration fails. *)
Lemma cuhyps_ucl j r r1 r' r1' a a' t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta -> cuhyps_off j rho rho' delta ->
  ucl (teq j) (ceval (com_u r r' a t b) rho delta) /\ ucl (teq j) (ceval (com_u r1 r1' a' t' b') rho' delta).
Proof.
  intros G G' H Off.
  destruct (decide [] (csubst delta (cor a (ceq r r')))) eqn:Ed; [| exact (Off _ _ _ _ _ _ _ _ _ _ H Ed)].
  exact (cuhyps_ucl_on _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H (proj1 (decide_csubst _ _) Ed)).
Qed.

(** * The reduction *)

(** The Kan clauses of [com_u]'s codes hold given them at the identity
    stage where the cofibrations fail, at every closure. *)
Theorem cuhyps_kan_off j : (forall rho rho' delta, cereg rho -> cereg rho' -> cuhyps_off j rho rho' delta) ->
  (forall r r1 r' r1' a a' t t' b b' rho rho' delta, cereg rho -> cereg rho' ->
     cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta -> cuhyps_equiv j r r1 r' r1' a a' t t' b b' rho rho' delta) ->
  forall rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Proof.
  intros Off Eqv rho rho' delta G G' r r1 r' r1' a a' t t' b b' H.
  assert (X : forall xi s, ucl (teq j) (ceval (com_u r r' a t b) (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)) /\
                ucl (teq j) (ceval (com_u r1 r1' a' t' b') (cenv_ren xi (cenv_shift s rho')) (dcomp s delta))).
  { intros xi s.
    pose proof (cereg_ren xi _ (cereg_shift s _ G)) as Gs.
    pose proof (cereg_ren xi _ (cereg_shift s _ G')) as Gs'.
    exact (cuhyps_ucl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs Gs' (cuhyps_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' xi s H)
             (Off _ _ _ Gs Gs')). }
  split; [| split]; intros xi s.
  - refine (ucl_ext _ _ _ (creg_eval _ _ _ (cereg_ren xi _ (cereg_shift s _ G))) _
              (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ G)) (proj1 (X xi s))).
    exact (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G))).
  - refine (ucl_ext _ _ _ (creg_eval _ _ _ (cereg_ren xi _ (cereg_shift s _ G'))) _
              (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ G')) (proj2 (X xi s))).
    exact (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G'))).
  - apply Eqv; [exact (cereg_ren xi _ (cereg_shift s _ G)) | exact (cereg_ren xi _ (cereg_shift s _ G')) |].
    exact (cuhyps_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' xi s H).
Qed.
