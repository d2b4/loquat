(** The lifts of the codes of Π, Σ and paths in C4's completeness model
    (C4's Norm, part (n3d8e6c), docs/plans/c4-norm.md): each lift
    equals, at the universe above, the code of the same former applied
    to the lifted parts (Typing.v's [E_lift_pi], [E_lift_sigma] and
    [E_lift_path]; NbeSemJudg.v states the judgments).
    Since part (n3d8g7c5b2b2b) the rules take the codes' Kan clauses
    as hypotheses ([csem_kan], NbeSemJudg.v).

    Source: Written here. C3 (CartesianCircle) has no universes. The
    code is typed at its universe from the rule's premises
    (NbeSemCodesPi.v's [csem_cpi] and [csem_csigma], NbeSemCodesPath.v's
    [csem_cpath]), and its lift at the universe above by [E_clift]
    (NbeSemClift.v's [csem_clift]). The lift reads the code of the
    lifted decoding, which is what the code of the lifted parts
    evaluates to (Domain.v's [ty_lift]), so the right side is replaced
    by it along cofinality (NbeSemLiftCon.v's [ccof_clift_ccon]), as
    NbeSemLiftCon.v replaces the left; the code of the lifted parts is
    never typed, so no context is converted along [TE_El_lift].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemLiftCon,
    CartesianUniverses.NbeSemCodesPi, CartesianUniverses.NbeSemCodesPath,
    CartesianUniverses.NbeSemClift, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeSemLiftCon.
From Loquat.CartesianUniverses Require Import NbeSemCodesPi NbeSemCodesPath NbeSemClift.
Import ListNotations.

(** * The lift of a typed code *)

(** The lift of a code of [A] at the universe [TU l] equals, at the
    universe above, a code that evaluates, under every substitution,
    to the code of the lift of the substituted [A]. *)
Lemma csem_clift_ccon phi Gamma l t A t' : csem_has_ty phi Gamma t (TU l) ->
  (forall tau, ccon (tm_subst tau t) (ty_subst tau A)) ->
  (forall tau, ccon (tm_subst tau t') (ty_lift (ty_subst tau A))) ->
  csem_kan phi Gamma (S l) (clift t) -> csem_tm_eq phi Gamma (clift t) t' (TU (S l)).
Proof.
  intros H Ht Ht' K; destruct (csem_clift _ _ _ _ _ H K K) as (HU & H1); split; [exact HU |].
  intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H1 _ _ _ _ _ Hs G G' E) as P; cbn [tm_subst] in P |- *.
  refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') (ccof_refl _) _ P).
  apply (ccof_clift_ccon _ (ty_subst tau' A)); [exact G' | apply Ht | apply Ht'].
Qed.

(** * The rules *)

Lemma csem_lift_pi phi Gamma l a b : csem_has_ty phi Gamma a (TU l) ->
  csem_has_ty phi (TEl a :: Gamma) b (TU l) ->
  csem_kan phi Gamma l (cpi a b) -> csem_kan phi Gamma (S l) (clift (cpi a b)) ->
  csem_tm_eq phi Gamma (clift (cpi a b)) (cpi (clift a) (clift b)) (TU (S l)).
Proof.
  intros Ha Hb K K'; apply (csem_clift_ccon _ _ _ _ (TPi (TEl a) (TEl b)));
    [apply csem_cpi; assumption | intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity
    | assumption].
Qed.

Lemma csem_lift_sigma phi Gamma l a b : csem_has_ty phi Gamma a (TU l) ->
  csem_has_ty phi (TEl a :: Gamma) b (TU l) ->
  csem_kan phi Gamma l (csigma a b) -> csem_kan phi Gamma (S l) (clift (csigma a b)) ->
  csem_tm_eq phi Gamma (clift (csigma a b)) (csigma (clift a) (clift b)) (TU (S l)).
Proof.
  intros Ha Hb K K'; apply (csem_clift_ccon _ _ _ _ (TSigma (TEl a) (TEl b)));
    [apply csem_csigma; assumption | intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity
    | assumption].
Qed.

Lemma csem_lift_path phi Gamma l a a0 a1 :
  csem_has_ty (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) ->
  csem_has_ty phi Gamma a0 (TEl (tm_dsubst1 d0 a)) ->
  csem_has_ty phi Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
  csem_kan phi Gamma l (cpath a a0 a1) -> csem_kan phi Gamma (S l) (clift (cpath a a0 a1)) ->
  csem_tm_eq phi Gamma (clift (cpath a a0 a1)) (cpath (clift a) a0 a1) (TU (S l)).
Proof.
  intros Ha Ha0 Ha1 K K'; apply (csem_clift_ccon _ _ _ _ (TPath (TEl a) a0 a1));
    [apply csem_cpath; assumption | intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity
    | assumption].
Qed.

(** * Examples *)

(** In the empty context, the lift of the code of [bool → bool] has
    the type [TU 1], given the Kan clauses of the codes. *)
Example csem_lift_pi_bool : (forall Gamma, csem_kan [] Gamma 0 (cbool 0)) -> csem_kan [] [] 0 (cpi (cbool 0) (cbool 0)) ->
  csem_kan [] [] 1 (clift (cpi (cbool 0) (cbool 0))) -> csem_has_ty [] [] (clift (cpi (cbool 0) (cbool 0))) (TU 1).
Proof.
  intros K0 K K1; assert (Hb : csem_has_ty [] [] (cbool 0) (TU 0)) by (apply csem_cbool; [exact I | exact (K0 _)]).
  pose proof (csem_lift_pi [] [] 0 _ _ Hb
    (csem_cbool [] [TEl (cbool 0)] 0 (conj I (proj2 (csem_el _ _ _ _ _ Hb))) (K0 _)) K K1) as H.
  exact (csem_tm_trans _ _ _ _ _ _ H (csem_tm_sym _ _ _ _ _ H)).
Qed.
