(** The Kan property of C3's gluing relation (Gluing.v) at one
    environment, as a predicate on a line: a composition evaluated
    under an environment and a stage is glued to a composition along a
    syntactic line glued to the line's closure, when its tube is glued
    as a value where the cofibration holds and its base at every stage,
    with its instances at [bool] and the circle (GluingComAt.v) and the
    laws of restaging evaluation that its cases at other lines use.
    Part (d6d4b3c1) of C3's Dec (docs/plans/c3-dec.md), with
    GluingComAtPath.v.

    Source: Written here, after C3's GluingComAt.v, whose
    [glued_com_bool_at] and [glued_com_s1_at] it restates with the tube
    glued at one stage of the line's context, for the Kan property at
    a line of Sterling and Angiuli, Normalization for Cubical Type
    Theory, LICS 2021, arXiv 2101.11479v2, whose glued types are Kan.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAt,
    CartesianCircle.GluingSubstOrder, CartesianCircle.GluingSim,
    CartesianCircle.EvalStage, CartesianCircle.EvalStageExt,
    CartesianCircle.ContextLaws, CartesianCircle.SyntaxLaws,
    CartesianCircle.Presupposition, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianCircle Require Export GluingComAt GluingSubstOrder GluingSim.
From Loquat.CartesianCircle Require Import EvalStage EvalStageExt ContextLaws SyntaxLaws
  Presupposition.
Import ListNotations.

(** * Equal stages *)

(** Two dimension terms built by composing stages are equal, by cases
    on the variables. *)
Ltac deq := cbn; unfold dshift_dim; rewrite ?dsubst_comp;
  first [ reflexivity
        | apply dsubst_ext; intros [|?]; deq
        | etransitivity; [symmetry; apply dsubst_id | apply dsubst_ext; intros [|?]; deq]
        | etransitivity; [| apply dsubst_id]; apply dsubst_ext; intros [|?]; deq ].

Lemma dctx_ext sigma tau Gamma : (forall n, sigma n = tau n) -> dctx sigma Gamma = dctx tau Gamma.
Proof. intros H; apply map_ext; intros A; apply ty_dsubst_ext, H. Qed.

(** * Restaging *)

Lemma erel_venv1 rho sigma tau sigma' : erel rho rho -> seq (dcomp sigma tau) sigma' ->
  erel (venv sigma (venv tau rho)) (venv sigma' rho).
Proof.
  intros Rr Hd k s s' Hs; unfold venv, vshift; apply Rr; intros i; unfold dcomp in *.
  rewrite <- dsubst_comp, (Hd i); apply dsubst_seq, Hs.
Qed.

Lemma erel_venv2 rho sigma tau sigma' tau' :
  erel rho rho -> seq (dcomp sigma tau) (dcomp sigma' tau') ->
  erel (venv sigma (venv tau rho)) (venv sigma' (venv tau' rho)).
Proof.
  intros Rr Hd k s s' Hs; unfold venv, vshift; apply Rr; intros i; unfold dcomp in *.
  rewrite <- !dsubst_comp, (Hd i); apply dsubst_seq, Hs.
Qed.

Lemma erel_venv3 rho a b c a' b' : erel rho rho -> seq (dcomp (dcomp a b) c) (dcomp a' b') ->
  erel (venv a (venv b (venv c rho))) (venv a' (venv b' rho)).
Proof.
  intros Rr Hd k s s' Hs; unfold venv, vshift; apply Rr; intros i; specialize (Hd i).
  unfold dcomp in *; rewrite <- !dsubst_comp in *; rewrite Hd; apply dsubst_seq, Hs.
Qed.

Lemma env_req_of_erel rho rho' : erel rho rho' -> env_req rho rho'.
Proof. intros H k s; apply rrel_req, H, seq_refl. Qed.

(** A value read at a stage [σ ∘ τ] is related to its evaluation
    under the environment and stage shifted by [τ], read at [σ]. *)
Lemma eval_restage n t rho delta tau rho' delta' sigma :
  erel rho rho -> erel (venv tau rho) rho' -> seq (dcomp tau delta) delta' ->
  rrel (eval n t rho delta (dcomp sigma tau)) (eval n t rho' delta' sigma).
Proof.
  intros Rr Hr Hd.
  apply (rrel_trans _ _ _ (eval_nat n t rho delta tau Rr sigma sigma (seq_refl _))).
  exact (proj1 (eval_vrel n) _ _ _ _ _ Hr Hd sigma sigma (seq_refl _)).
Qed.

Lemma eval_restage0 n t rho delta tau rho' delta' :
  erel rho rho -> erel (venv tau rho) rho' -> seq (dcomp tau delta) delta' ->
  rrel (eval n t rho delta tau) (eval n t rho' delta' dvar).
Proof.
  intros Rr Hr Hd; apply (rrel_trans _ _ _ (eval_stage n t rho delta tau Rr)).
  exact (proj1 (eval_vrel n) _ _ _ _ _ Hr Hd dvar dvar (seq_refl _)).
Qed.

Lemma rglued_eqs s G G' T T' u u' a a' :
  rglued s G T u a -> G = G' -> T = T' -> u = u' -> req a' a -> rglued s G' T' u' a'.
Proof. intros H -> -> -> E; exact (rglued_req _ _ _ _ _ _ E H). Qed.

(** A term glued to its value is glued, under a substitution of
    dimensions, to the substituted term's value under the shifted
    environment and a stage it commutes with. *)
Lemma glued_eval_dsubst tau s Delta T u t rho delta rho' D m : erel rho rho ->
  erel (venv tau rho) rho' -> seq (dcomp D tau) (dcomp tau delta) ->
  glued s Delta T u (eval m t rho delta) ->
  glued s (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau u) (eval m (tm_dsubst tau t) rho' D).
Proof.
  intros Rr Hr Hd G sigma.
  apply (proj2 (rglued_sim _ _ _ _ _ _ (eval_dsubst_sim m t tau rho' D sigma))).
  pose proof (glued_dsubst tau _ _ _ _ _ G sigma) as Gs.
  refine (rglued_req _ _ _ _ _ _ (rrel_req _ _ _) Gs).
  apply rrel_sym, eval_restage; [exact Rr | exact Hr |].
  intros i; symmetry; apply Hd.
Qed.

(** A glued type whose closure is a type under a substitution of
    dimensions is glued at the closure under the composed stage. *)
Lemma glued_ty_code_dsubst s Delta T A tau rho delta delta' :
  seq (dcomp delta tau) delta' -> glued_ty s Delta T A rho delta' ->
  glued_ty s Delta T (ty_dsubst tau A) rho delta.
Proof.
  intros Hd [Rr H]; split; [exact Rr |]; intros sigma.
  rewrite <- (ty_subst_id (ty_dsubst tau A)).
  apply rglued_ty_sub with (delta' := dcomp sigma delta');
    [apply erel_venv; [exact Rr | apply seq_refl] | |].
  - intros i; unfold dcomp at 1 2 3.
    rewrite <- (Hd i); unfold dcomp; rewrite dsubst_comp; reflexivity.
  - exists 0; intros m _; exists (venv sigma rho); split; [apply env_sub_id | apply H].
Qed.

(** * The predicate *)

(** [glued_com_at A]: at every shape of [A]'s skeleton, a composition
    along a syntactic line [A'] glued to [A] under [ρ] at [δ], its
    direction the variable [0], whose tube is glued to [T]'s value at
    every stage of the line's context where the cofibration holds and
    whose base is glued to [B]'s value, is glued to the composition's
    value. *)
Definition glued_com_at (A : ty) : Prop :=
  forall s Delta A' rho delta r r' c t b T B n,
  shape_skel s = shape_skel (shape_of A) -> shape_skel s = shape_skel (shape_of A') ->
  erel rho rho -> glued_ty s (dshift_ctx Delta) A' A (venv dshift rho) (dup delta) ->
  kan_ok [] Delta A' (dsubst delta r) (dsubst delta r') (csubst delta c) t b ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued s (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A') (tm_dsubst tau t)
       (eval m T (venv dshift rho) (dup delta) tau)) ->
  (forall m, glued s Delta (ty_dsubst1 (dsubst delta r) A') b (eval m B rho delta)) ->
  glued s Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta c) t b)
    (eval n (com A r r' c T B) rho delta).

(** The tube at a stage of the line's context, as GluingComAt.v asks
    it: at a stage [σ] of the composition's context and a stage [θ]
    of its line. *)
Lemma tube_restage s Delta A' c t T rho delta : erel rho rho ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued s (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A') (tm_dsubst tau t)
       (eval m T (venv dshift rho) (dup delta) tau)) ->
  forall m sigma theta, entails [] (csubst theta (cshift (csubst (dcomp sigma delta) c))) ->
  rglued s (dctx theta (dshift_ctx (dctx sigma Delta)))
    (ty_dsubst theta (ty_dsubst (dup sigma) A')) (tm_dsubst theta (tm_dsubst (dup sigma) t))
    (eval m T (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) theta).
Proof.
  intros Rr H m sigma theta Hc.
  assert (Hc' : entails [] (csubst (dcomp theta (dup sigma)) (cshift (csubst delta c)))).
  { unfold cshift in *; rewrite !csubst_comp in *; erewrite csubst_ext; [exact Hc |].
    intros i; unfold dcomp; deq. }
  refine (rglued_eqs _ _ _ _ _ _ _ _ _ (H m _ Hc') _ _ _ _).
  - rewrite <- (dctx_dshift Delta), <- (dctx_dshift (dctx sigma Delta)), !dctx_comp.
    apply dctx_ext; intros i; unfold dcomp; deq.
  - rewrite ty_dsubst_comp; reflexivity.
  - rewrite tm_dsubst_comp; reflexivity.
  - apply rrel_req, rrel_sym, eval_restage;
      [apply erel_venv; [exact Rr | apply seq_refl] | apply erel_venv2; [exact Rr |] |];
      intros [| i]; unfold dcomp; deq.
Qed.

(** * [bool] and the circle *)

Lemma glued_ty_bool_inv Delta A' A rho delta : glued_ty SBool Delta A' A rho delta -> A' = TBool.
Proof. intros H; pose proof (glued_ty_base _ _ _ _ _ _ H) as G; destruct A', A; cbn in G; easy. Qed.

Lemma glued_ty_s1_inv Delta A' A rho delta : glued_ty SS1 Delta A' A rho delta -> A' = TS1.
Proof. intros H; pose proof (glued_ty_base _ _ _ _ _ _ H) as G; destruct A', A; cbn in G; easy. Qed.

Lemma glued_com_at_bool : glued_com_at TBool.
Proof.
  intros s Delta A' rho delta r r' c t b T B n Hs _ Rr GL HK Ht Hb.
  destruct s; cbn in Hs; try discriminate.
  rewrite (glued_ty_bool_inv _ _ _ _ _ GL) in *.
  exact (glued_com_bool_at _ _ _ _ _ _ _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ (proj1 (proj2 (proj2 HK)))) HK
    (tube_restage _ _ _ _ _ _ _ _ Rr Ht) Hb).
Qed.

Lemma glued_com_at_s1 : glued_com_at TS1.
Proof.
  intros s Delta A' rho delta r r' c t b T B n Hs _ Rr GL HK Ht Hb.
  destruct s; cbn in Hs; try discriminate.
  rewrite (glued_ty_s1_inv _ _ _ _ _ GL) in *.
  apply (glued_com_s1_at _ _ _ _ _ _ _ _ _ _ _ Rr HK).
  - intros m sigma theta H; exact (proj2 (tube_restage _ _ _ _ _ _ _ _ Rr Ht m sigma theta H)).
  - intros m sigma; exact (proj2 (Hb m sigma)).
Qed.

(** * Examples *)

(** [true] between equal dimensions, under the empty tube, at the
    line [bool] under any environment. *)
Example glued_com_at_true n :
  glued SBool [] TBool (com TBool d0 d0 cbot abort ttrue)
    (eval n (com TBool d0 d0 cbot abort ttrue) (fun _ => vbot) dvar).
Proof.
  assert (Rb : erel (fun _ => vbot) (fun _ => vbot)) by (intros k s s' _; reflexivity).
  assert (Hc : entails [cbot] cbot) by apply Entailment.E_hyp, in_eq.
  refine (glued_com_at_bool SBool [] TBool _ dvar d0 d0 cbot abort ttrue abort ttrue n
    eq_refl eq_refl Rb _ _ _ _).
  - split; [apply erel_venv; [exact Rb | apply seq_refl] |].
    intros sigma; split; [apply W_bool, C_nil | exact I].
  - split; [apply W_bool, (C_nil _) |]; split; [| split].
    + apply T_abort; [exact Hc | apply W_bool, (C_nil _)].
    + apply T_true, (C_nil _).
    + apply E_sym, E_absurd; [exact Hc | apply T_true, (C_nil _)].
  - intros m tau H; exfalso; exact (Semantics.consistent H).
  - intros m sigma; destruct m as [| m]; (split; [apply T_true, (C_nil _) |]);
      cbn; [split; [exact I | discriminate] |].
    split; [exact I |]; intros u Hu; injection Hu as <-; apply NfOf.nf_true, E_refl, T_true, (C_nil _).
Qed.
