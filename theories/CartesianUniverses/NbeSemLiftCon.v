(** The lifts of the codes of [bool], the circle and the universes in
    C4's completeness model (C4's Norm, part (n3d8e6a),
    docs/plans/c4-norm.md): each lift equals, at the universe above,
    the code of the level above (Typing.v's [E_lift_bool], [E_lift_s1]
    and [E_lift_U]; NbeSemJudg.v states the judgments).
    Since part (n3d8g7c5b2b2b) the rules take the codes' Kan clauses
    as hypotheses ([csem_kan], NbeSemJudg.v).

    Source: Written here. C3 (CartesianCircle) has no universes. From
    fuel [2], the lift of a code that evaluates to the code of a type
    [A] reads the code of [ty_lift A] (Domain.v's [rlift]), so it is
    cofinal with a code that evaluates to that, and [cper] respects
    cofinality (NbeSubstWk.v's [cper_ccof]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemCodes,
    CartesianUniverses.NbeCofReadings, CartesianUniverses.NbePerLift, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Export NbeSemCodes.
From Loquat.CartesianUniverses Require Import NbeCofReadings NbePerLift.
Import ListNotations.

(** * The lift of a code of a type *)

(** The lift of a code of [A] is cofinal with a code of [ty_lift A]. *)
Lemma ccof_clift_ccon t A t' rho delta : cereg rho -> ccon t A -> ccon t' (ty_lift A) ->
  ccof (ceval (clift t) rho delta) (ceval t' rho delta).
Proof.
  intros G H H'; split; intros m.
  - exists m; destruct m as [| [| n]]; intros s; unfold ceval; [exact I | rewrite eval_clift; exact I |].
    rewrite eval_clift, H, H'; apply rle_refl.
  - exists (S m); destruct m as [| n]; intros s; unfold ceval; [exact I |].
    rewrite eval_clift, H, H'; cbn; split; [reflexivity | split; [intros i; reflexivity |]].
    intros k sigma; apply (cereg_mono _ G); lia.
Qed.

(** The lift of a code that evaluates, under every substitution, to the
    code of the substituted [A] equals, at a universe, a code of that
    universe that evaluates to the code of its lift. *)
Lemma csem_lift_ccon phi Gamma l t A t' : csem_has_ty phi Gamma t' (TU l) ->
  (forall tau, ccon (tm_subst tau t) (ty_subst tau A)) ->
  (forall tau, ccon (tm_subst tau t') (ty_lift (ty_subst tau A))) ->
  csem_tm_eq phi Gamma (clift t) t' (TU l).
Proof.
  intros (HU & H) Ht Ht'; split; [exact HU |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
  refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') _ (ccof_refl _)
            (H _ _ _ _ _ Hs G G' E)).
  apply ccof_sym, (ccof_clift_ccon _ (ty_subst tau A)); [exact G | apply Ht | apply Ht'].
Qed.

(** * The rules *)

Lemma csem_lift_bool phi Gamma l : csem_ctx phi Gamma -> csem_kan phi Gamma (S l) (cbool (S l)) ->
  csem_tm_eq phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l)).
Proof.
  intros HG HK; apply (csem_lift_ccon _ _ _ _ TBool);
    [apply csem_cbool; [exact HG | exact HK] | intros tau; exact (ccon_cbool l) | intros tau; exact (ccon_cbool (S l))].
Qed.

Lemma csem_lift_s1 phi Gamma l : csem_ctx phi Gamma -> csem_kan phi Gamma (S l) (cs1 (S l)) ->
  csem_tm_eq phi Gamma (clift (cs1 l)) (cs1 (S l)) (TU (S l)).
Proof.
  intros HG HK; apply (csem_lift_ccon _ _ _ _ TS1);
    [apply csem_cs1; [exact HG | exact HK] | intros tau; exact (ccon_cs1 l) | intros tau; exact (ccon_cs1 (S l))].
Qed.

Lemma csem_lift_U phi Gamma l j : csem_ctx phi Gamma -> j < l -> csem_kan phi Gamma (S l) (cU (S l) j) ->
  csem_tm_eq phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l)).
Proof.
  intros HG Hj HK; apply (csem_lift_ccon _ _ _ _ (TU j));
    [apply csem_cU; [exact HG | lia | exact HK] | intros tau; exact (ccon_cU l j) | intros tau; exact (ccon_cU (S l) j)].
Qed.

(** * Examples *)

(** In the empty context, the lift of the code of [bool] has the type
    [TU 1], given the Kan clause of the code of [bool] there, and
    decodes to [bool]. *)
Example csem_lift_bool_0 : csem_kan [] [] 1 (cbool 1) -> csem_has_ty [] [] (clift (cbool 0)) (TU 1) /\
  csem_ty_eq [] [] (TEl (clift (cbool 0))) TBool.
Proof.
  intros HK; pose proof (csem_lift_bool [] [] 0 I HK) as H.
  split; [exact (csem_tm_trans _ _ _ _ _ _ H (csem_tm_sym _ _ _ _ _ H)) |].
  apply (csem_ty_trans _ _ _ (TEl (cbool 1))); [exact (csem_el _ _ _ _ _ H) | apply csem_el_bool; exact I].
Qed.
