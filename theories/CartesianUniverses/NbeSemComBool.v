(** The semantic rules of Kan composition at [bool] in C4's
    completeness model that hold at [bool] alone (C4's Norm, part
    (n3d8g1), docs/plans/c4-norm.md): its equations at canonical
    booleans [E_com_true] and [E_com_false]. The rules at every line
    come with the Kan predicate, in a later part of C4's Norm.

    Source: Written here, following C3's NbeSemComBool.v
    (CartesianCircle), unchanged but for its imports and for C4's
    relation at [bool], which depends on its environment and stage:
    the normal forms are read through [cper_bool_iff] (NbeCperStat.v)
    at each side's environment. C3's file follows C2's and C1c's
    NbeSemComBool.v, and through them C1b's NbeSemCom.v
    (CartesianPaths), whose rules it restates for the semantic
    judgments (NbeSemJudg.v), from the composition at [bool] on
    computations of NbeComBool.v and its premises (NbeSemComPrem.v).
    As for a split (NbeSemSplit.v), the equations read the premises of
    the composition's typing, which its semantic typing does not carry,
    so each takes them as premises; the fundamental lemma carries them
    from [T_com].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemComPrem,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeSemPath,
    CartesianUniverses.NbeSemMotive, CartesianUniverses.SubstLaws,
    CartesianInterval.Faces, CartesianInterval.Semantics,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.StageCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Semantics StageCases.
From Loquat.CartesianInterval Require Instances InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeSemComPrem.
From Loquat.CartesianUniverses Require Import NbeCperStat NbeSemPath NbeSemMotive SubstLaws.
Import ListNotations.

(** * The rules *)

(** At [true] and [false], given tube and base. *)
Theorem csem_com_bool_canon phi Gamma r r' a t b x : x = ttrue \/ x = tfalse ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
  csem_has_ty phi Gamma b (ty_dsubst1 r TBool) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r TBool) ->
  csem_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t x TBool ->
  csem_tm_eq phi Gamma b x TBool ->
  csem_tm_eq phi Gamma (com TBool r r' a t b) x TBool.
Proof.
  intros Hx Ht Hb Htb Htx Hbx; split; [exact (proj1 Hbx) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  assert (Sx : forall s, tm_subst s x = x) by (destruct Hx as [-> | ->]; reflexivity).
  destruct (com_self _ _ _ _ _ _ _ _ _ _ _ Hs G G' E Ht Hb Htb) as (Sb & St & _).
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hb)) Hs) G G' E) as El.
  assert (Ex : forall c rho1 delta1 rho0 delta0, cereg rho1 ->
                 cper TBool rho1 delta1 c (ceval x rho0 delta0) -> forall sigma, cnf c sigma x).
  { intros c rho1 delta1 rho0 delta0 G1 P sigma.
    apply (cper_bool_iff _ _ _ _ G1) in P; destruct P as (_ & _ & _ & _ & N).
    destruct (N sigma) as (y & H1 & H2).
    rewrite (cnf_unique _ _ _ _ H2 (cnf_const _ _ _ _ Hx)) in H1; exact H1. }
  assert (Bx : forall sigma, cnf (ceval (tm_subst tau b) rho delta) sigma x).
  { pose proof (proj2 Hbx _ _ _ _ _ Hs G G El) as P; rewrite Sx in P; exact (Ex _ _ _ _ _ G P). }
  assert (Tx : forall sigma y, Semantics.sat (dcomp sigma delta) a ->
                 cnf (ctube (tm_subst (dlift tau) t) rho delta sigma y) dvar x).
  { intros sigma y Ha.
    pose proof (com_tube_rel _ _ _ _ _ _ _ _ _ _ Hs G G El (proj1 (proj1 Hb)) _ Htx sigma y Ha) as P.
    unfold ctube at 2 in P; rewrite Sx in P; exact (Ex _ _ _ _ _ (cereg_shift sigma _ G) P dvar). }
  assert (Hc : forall sigma,
    cnf (ceval (com TBool r r' a (tm_subst (dlift tau) t) (tm_subst tau b)) rho delta) sigma x).
  { intros sigma.
    destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
    - apply (com_read_refl _ _ _ _ _ _ _ G _ _ Er), Bx.
    - apply (com_read_tube _ _ _ _ _ _ _ G _ _ Er Ea), Tx, Ea.
    - exact (com_stuck_back _ _ _ _ _ _ _ G sigma x Er Ea Hx (Bx sigma)
               (fun e He => Tx _ _ (face_stage_sat _ _ _ _ He))). }
  pose proof (cper_bool_const _ x rho delta Hx G (creg_eval _ _ _ G)
    (com_rnfs _ _ _ _ _ _ _ G (proj1 (cper_bool_iff _ _ _ _ G) Sb)
      (fun sigma y Ha => proj1 (cper_bool_iff _ _ _ _ G) (St sigma y Ha))) Hc) as P.
  rewrite Sx.
  assert (Ec : comp_eq (ceval x rho delta) (ceval x rho' delta))
    by (intros [| m] s; destruct Hx as [-> | ->]; apply req_refl).
  exact (cper_r_eq _ _ _ _ _ _ G (creg_eval _ _ _ G') Ec P).
Qed.
