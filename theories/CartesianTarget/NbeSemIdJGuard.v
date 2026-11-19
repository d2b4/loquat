(** The identity types' eliminator in C5's completeness model at a
    scrutinee reading a pair, against the guarded instance that
    GluingGuardIdJUnder.v's [ggsem_idJ_under] glues: [idJ_under] at the
    stage's instance of the data, evaluated under the read path at the
    identity stage. Its type there is the motive's instance at the
    scrutinee (NbeSemIdJRead.v's [cteq_read_motive]), and it is related
    to [idJ] there ([idJ_guard_model]), each [idJ] reading its guarded
    instance at each later stage (NbeSemIdJStage.v's [cper_idJ_meet]).
    Both are taken at the identity substitution, the scrutinee a term.
    Part (n5d5e4c4c2b) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemIdJStage.v
    ([cper_idJ_stage]) and GluingSumrecInj.v ([sumrec_inj_model]).
    C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Typing NbeSemIdJStage NbeSemIdJRead NbeKanPair NbeIdJPair SubstOrder.

Section Guard.

Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm) (C : ty) (c s : tm).
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis KA : ckp phi Gamma A A.
Hypothesis H0 : forall zeta,
  csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0) (ty_dsubst zeta A).
Hypothesis H1 : forall zeta,
  csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A).
Hypothesis KC : ckp phi (singleton A a1 :: Gamma) C C.
Hypothesis Hc : forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta c) (tm_dsubst zeta c)
  (ty_dsubst zeta (ty_subst1 (pair a1 (trefl a1)) C)).

(** The guarded instance at the read path: typed at the motive's
    instance at the scrutinee, and related to [idJ] there. *)
Lemma idJ_guard_model delta rho cf :
  csat delta phi -> cereg rho -> csub_per Gamma delta var rho var rho ->
  cper (TId A a0 a1) rho delta (ceval s rho delta) (ceval s rho delta) -> cidp (ceval s rho delta) cf ->
  exists k, cteq k (ty_subst1 (pair (tm_ren S (tm_dsubst delta a0)) (idpair cf (var 0)))
                (ty_ren (up_ren S) (ty_dsubst delta C)))
      (ccons (cidpath (ceval s rho delta)) rho) dvar (ty_subst1 (pair a0 s) C) rho delta /\
    cper (ty_subst1 (pair a0 s) C) rho delta
      (ceval (idJ_under (ty_dsubst delta A) (ty_dsubst delta C) (tm_dsubst delta c) cf)
         (ccons (cidpath (ceval s rho delta)) rho) dvar)
      (ceval (idJ A C c s) rho delta).
Proof.
  intros Hs G E P X.
  assert (P' : cper (ty_subst var (TId A a0 a1)) rho delta (ceval (tm_subst var s) rho delta)
                 (ceval (tm_subst var s) rho delta)) by (rewrite ty_subst_id, tm_subst_id; exact P).
  assert (X' : cidp (ceval (tm_subst var s) rho delta) cf) by (rewrite tm_subst_id; exact X).
  (* The type, by η at the read pair. *)
  destruct (cteq_read_motive phi Gamma A a0 a1 C s delta var rho (ceval s rho delta) cf (H0 delta) (H1 delta)
    (csem_ty_wf_l _ _ _ _ (ckp_csv _ _ _ _ KC delta)) Hs G E (ltac:(rewrite ty_subst_id, tm_subst_id; exact P)) X)
    as (k & T).
  change (fun n => tm_dsubst delta (var n)) with var in T.
  rewrite ty_subst_up_var, ty_subst_id in T.
  exists k; split; [exact T |].
  (* The value, through the right guarded instance. *)
  destruct (cper_idJ_meet phi Gamma A A a0 a1 C C c c s s HU KA H0 H1 KC Hc delta var rho var rho cf
    Hs G G E P' P' X') as (Y & L & _ & HY).
  rewrite ty_subst_id, tm_subst_id in L.
  rewrite ty_subst_id, ty_subst_up_var, tm_subst_id, ty_subst_id, tm_subst_id in HY.
  exact (cper_trans _ _ _ _ _ _ G HY (cper_sym _ _ _ _ _ G L)).
Qed.

End Guard.
