(** The Kan property of C3's gluing relation (Gluing.v) at one
    environment, at the lines [bool] and the circle: a composition
    evaluated under an environment and a stage is glued to a
    composition of the instance's dimensions and cofibration when its
    tube is glued as a value, at each stage, where the cofibration
    holds, and its base at every stage. GluingCom.v's rule of [com]
    takes its tube and base glued at every glued environment of a
    context that types them; [s1ind] on a stuck composition evaluates
    a composition whose tube is a path glued only where the
    cofibration holds (S1indReadings.v's [s1ind_comt]), so its gluing
    asks the property at the one environment evaluation gives
    (docs/process/decisions.md, 2026-10-31). Part (d6d4b3a) of C3's
    Dec (docs/plans/c3-dec.md).

    Source: Written here, after C3's GluingS1Rules.v and
    GluingComBool.v, whose [glued_T_com_s1] and [glued_T_com_bool]
    glue a composition at every glued environment through the stage
    lemmas [gs1_com] and [rglued_com_bool] applied here at one, for
    the Kan property at a line of Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, whose
    glued types are Kan.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingS1Rules,
    CartesianCircle.GluingComBool, CartesianCircle.KanTyping,
    CartesianCircle.EvalStageExt, CartesianInterval.Decision,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianCircle Require Export GluingS1Rules GluingComBool.
From Loquat.CartesianCircle Require Import KanTyping EvalStageExt.
Import ListNotations.

(** * The circle *)

(** The tube is glued as evaluation reads it at each stage [σ], under
    the composition's direction. *)
Lemma glued_com_s1_at Delta rho delta r r' c t b T B n :
  erel rho rho ->
  kan_ok [] Delta TS1 (dsubst delta r) (dsubst delta r') (csubst delta c) t b ->
  (forall m sigma theta, entails [] (csubst theta (cshift (csubst (dcomp sigma delta) c))) ->
     gs1 (dctx theta (dshift_ctx (dctx sigma Delta))) (tm_dsubst theta (tm_dsubst (dup sigma) t))
       (eval m T (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) theta)) ->
  (forall m sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (eval m B rho delta sigma)) ->
  glued SS1 Delta TS1 (com TS1 (dsubst delta r) (dsubst delta r') (csubst delta c) t b)
    (eval n (com TS1 r r' c T B) rho delta).
Proof.
  intros Hr HK Ht Hb sigma.
  pose proof (has_ty_dsubst sigma _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ HK)) as Hc.
  cbn [ty_dsubst ty_dsubst1] in Hc.
  destruct n as [| n]; [split; [exact Hc | apply gs1_bot, Hc] |].
  pose proof (kan_ok_dsubst sigma _ _ _ _ _ _ _ _ HK) as HK'; cbn [map ty_dsubst] in HK'.
  cbn [eval ty_dsubst tm_dsubst].
  rewrite !dsubst_comp, csubst_comp in HK' |- *.
  clear Hc; pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK') as Hc.
  set (w := eval n B rho delta).
  set (T' := eval n T _ _).
  assert (Gb : forall s, gs1 (dctx s (dctx sigma Delta)) (tm_dsubst s (tm_dsubst sigma b))
                 (vshift sigma w s))
    by (intros s; rewrite dctx_comp, tm_dsubst_comp; exact (Hb n _)).
  pose proof (gs1_com _ _ _ _ _ _ T' (vshift sigma w) HK' (fun theta H => Ht n sigma theta H) Gb)
    as G.
  split; [exact Hc |].
  destruct (dim_eqb _ _) eqn:E; [| exact G].
  (* At the boundary, the base read at [σ] rather than at [dvar ∘ σ]. *)
  assert (Rw : vrel w w) by exact (proj1 (eval_vrel n) _ _ _ _ _ Hr (seq_refl _)).
  refine (proj2 (rglued_req SS1 _ TS1 _ _ _ _ (conj Hc G))).
  apply rrel_req, Rw; intros i; unfold dcomp; symmetry; apply dsubst_id.
Qed.

(** * [bool] *)

Lemma glued_com_bool_at Delta rho delta r r' c t b T B n :
  wf_ctx [] Delta ->
  kan_ok [] Delta TBool (dsubst delta r) (dsubst delta r') (csubst delta c) t b ->
  (forall m sigma theta, entails [] (csubst theta (cshift (csubst (dcomp sigma delta) c))) ->
     rglued SBool (dctx theta (dshift_ctx (dctx sigma Delta))) TBool
       (tm_dsubst theta (tm_dsubst (dup sigma) t))
       (eval m T (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) theta)) ->
  (forall m, glued SBool Delta TBool b (eval m B rho delta)) ->
  glued SBool Delta TBool (com TBool (dsubst delta r) (dsubst delta r') (csubst delta c) t b)
    (eval n (com TBool r r' c T B) rho delta).
Proof.
  intros HD HK Ht Hb sigma.
  pose proof (kan_ok_dsubst sigma _ _ _ _ _ _ _ _ HK) as HK'; cbn [map ty_dsubst] in HK'.
  rewrite !dsubst_comp, csubst_comp in HK'.
  destruct n as [| n].
  { pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK') as Hc.
    cbn [ty_dsubst tm_dsubst]; rewrite !dsubst_comp, csubst_comp.
    split; [exact Hc |]; split; [exact I |]; intros u Hu; discriminate Hu. }
  cbn [eval ty_dsubst tm_dsubst]; rewrite !dsubst_comp, csubst_comp.
  exact (rglued_com_bool _ _ _ _ _ _ _ (eval n B rho delta sigma) (wf_ctx_dsubst sigma _ HD) HK'
    (fun theta H => Ht n sigma theta H) (Hb n sigma)).
Qed.

(** * Examples *)

(** [true] between equal dimensions, under the empty tube, is glued to
    its evaluation under any environment. *)
Example glued_com_bool_true n :
  glued SBool [] TBool (com TBool d0 d0 cbot abort ttrue)
    (eval n (com TBool d0 d0 cbot abort ttrue) (fun _ => vbot) dvar).
Proof.
  assert (Hc : entails [cbot] cbot) by apply Entailment.E_hyp, in_eq.
  refine (glued_com_bool_at [] _ dvar d0 d0 cbot abort ttrue abort ttrue n (C_nil []) _ _ _).
  - split; [apply W_bool, (C_nil _) |]; split; [| split].
    + apply T_abort; [exact Hc | apply W_bool, (C_nil _)].
    + apply T_true, (C_nil _).
    + apply E_sym, E_absurd; [exact Hc | apply T_true, (C_nil _)].
  - intros m sigma theta H; exfalso; exact (Semantics.consistent H).
  - intros m sigma; destruct m as [| m]; (split; [apply T_true, (C_nil _) |]);
      cbn; [split; [exact I | discriminate] |].
    split; [exact I |]; intros u Hu; injection Hu as <-; apply NfOf.nf_true, E_refl, T_true, (C_nil _).
Qed.
