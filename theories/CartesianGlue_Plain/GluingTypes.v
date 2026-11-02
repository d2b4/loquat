(** Glued types for C2-Plain's gluing relation (Gluing.v): a type of the
    syntax, judged under no cofibration hypotheses, is glued to the
    closure of a type of the semantics (a type, the values of its term
    variables and the stage of its dimensions) when the two have the
    same head and their parts are glued. At a Glue type the syntactic
    cofibration and the closure's, at the stage, entail each other, the
    bases are glued, and both equivalences are pairs of open terms;
    where the cofibration holds, the partial types are glued too, and
    each open term of the syntactic equivalence sends, after every
    renaming, a term glued to a value to a term glued to the value of
    the closure's open term there ([open_glued]). Readback reads those
    open terms under the binder of their argument ([readback_open],
    Evaluation.v), and [unglue] applies the first where the cofibration
    holds ([vunglue_at]), so reification needs both. A glued type at
    every stage ([glued_ty]) asks the closure's values to be regular;
    it is invariant under pointwise equal closures, and closed under
    substitution of dimensions and renaming. Part (q4) of the
    experiment "Soundness of (a′) on C2-Plain"
    (docs/experiments/plainness-soundness.md).

    Source: Written here, following C2's GluingTypes.v (CartesianGlue)
    for the fragment, after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §7.2 (the
    gluing of types, from p. 30). Departure: where the cofibration
    holds, C2's clause glues the function of the equivalence at a Π
    type; without Π, [open_glued] states that clause for both open
    terms of the equivalence, at every renaming, as (a′)'s readback
    reads both.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.GluingRenaming,
    CartesianGlue_Plain.Stability, CartesianGlue_Plain.EvalStage,
    CartesianGlue.ContextLaws,
    CartesianGlue.SyntaxLaws, CartesianGlue.SubstLaws,
    CartesianInterval.Stages, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages Decision.
From Loquat.CartesianGlue_Plain Require Export GluingRenaming.
From Loquat.CartesianGlue_Plain Require Import Stability EvalStage.
From Loquat.CartesianGlue Require Import ContextLaws SyntaxLaws SubstLaws.
Import ListNotations.

(** * Open terms *)

(** [open_glued Δ T B f ρ δ f']: after every renaming of [Δ], the open
    term [f] from [T] to [B] sends a term glued to [x] at [T] to a term
    glued at [B] to the value of [f'] at [x] under [ρ] and [δ]. *)
Definition open_glued (Delta : list ty) (T B : ty) (f : tm) (rho : nat -> val) (delta : stage)
  (f' : tm) : Prop :=
  forall xi Delta', ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  forall b x n, vrel x x -> glued Delta' (ty_ren xi T) b x ->
  rglued Delta' (ty_ren xi B) (tm_subst (scons b (fun k => var (xi k))) f)
    (eval n f' (econs x (renv xi rho)) delta dvar).

Lemma open_glued_ext Delta T B f rho rho' delta delta' f' :
  env_req rho rho' -> seq delta delta' ->
  open_glued Delta T B f rho delta f' -> open_glued Delta T B f rho' delta' f'.
Proof.
  intros Hr Hd H xi Delta' Hxi HD b x n Hx Hb.
  eapply rglued_req; [| exact (H _ _ Hxi HD _ _ n Hx Hb)].
  exact (eval_ext n f' _ _ _ _ (env_req_cons x _ _ (env_req_renv xi _ _ (env_req_sym _ _ Hr)))
    (seq_sym _ _ Hd) dvar).
Qed.

Lemma open_glued_ren zeta Delta Delta' T B f rho delta f' :
  ren_ok zeta Delta Delta' -> open_glued Delta T B f rho delta f' ->
  open_glued Delta' (ty_ren zeta T) (ty_ren zeta B) (tm_ren (up_ren zeta) f) (renv zeta rho)
    delta f'.
Proof.
  intros Hz H xi Delta'' Hxi HD b x n Hx Hb.
  rewrite ty_ren_comp in Hb |- *; rewrite tm_subst_ren.
  assert (Es : forall k, scons b (fun k => var (xi k)) (up_ren zeta k)
                         = scons b (fun k => var (xi (zeta k))) k) by (intros [| k]; reflexivity).
  rewrite (tm_subst_ext _ _ _ Es).
  eapply rglued_req; [| exact (H _ _ (ren_ok_comp _ _ _ _ _ Hz Hxi) HD _ _ n Hx Hb)].
  apply (eval_ext n f'); [| apply seq_refl].
  apply env_req_cons; intros k sigma; apply rd_ren_comp.
Qed.

(** * Glued types *)

(** [rglued_ty Δ T A ρ δ]: [T] is a type in [Δ], glued to the closure
    of [A] under [ρ] and [δ], at one stage. *)
Fixpoint rglued_ty (Delta : list ty) (T A : ty) (rho : nat -> val) (delta : stage)
  {struct T} : Prop :=
  wf_ty [] Delta T /\
  match T, A with
  | TBool, TBool => True
  | TGlue c T1 e B, TGlue a A1 e' B' =>
      entails [c] (csubst delta a) /\ entails [csubst delta a] c /\
      rglued_ty Delta B B' rho delta /\
      exists f g f' g', e = qeqv f g /\ e' = qeqv f' g' /\
      (decide [] c = true ->
         rglued_ty Delta T1 A1 rho delta /\
         open_glued Delta T1 B f rho delta f' /\ open_glued Delta B T1 g rho delta g')
  | _, _ => False
  end.

(** [glued_ty Δ T A ρ δ]: glued at every stage, with [ρ] regular. *)
Definition glued_ty (Delta : list ty) (T A : ty) (rho : nat -> val) (delta : stage) : Prop :=
  erel rho rho /\
  forall sigma, rglued_ty (dctx sigma Delta) (ty_dsubst sigma T) A (venv sigma rho)
                  (dcomp sigma delta).

Lemma rglued_ty_wf Delta T A rho delta : rglued_ty Delta T A rho delta -> wf_ty [] Delta T.
Proof. destruct T; intros [H _]; exact H. Qed.

(** * Pointwise equal closures *)

Theorem rglued_ty_ext T : forall Delta A rho rho' delta delta',
  env_req rho rho' -> seq delta delta' ->
  rglued_ty Delta T A rho delta -> rglued_ty Delta T A rho' delta'.
Proof.
  induction T as [| | | | c T1 IH1 e B IHB]; intros Delta A rho rho' delta delta' Hr Hd;
    destruct A as [| | | | a A1 e' B']; cbn [rglued_ty]; try easy; intros [HT H];
    split; try exact HT.
  rewrite <- (csubst_ext _ _ a Hd).
  destruct H as (Hc & Hc' & HB & f & g & f' & g' & Ee & Ee' & H).
  split; [exact Hc | split; [exact Hc' | split; [exact (IHB _ _ _ _ _ _ Hr Hd HB) |]]].
  exists f, g, f', g'; split; [exact Ee | split; [exact Ee' |]].
  intros Hcd; destruct (H Hcd) as (H1 & Hf & Hg); split; [exact (IH1 _ _ _ _ _ _ Hr Hd H1) |].
  split; [exact (open_glued_ext _ _ _ _ _ _ _ _ _ Hr Hd Hf) |].
  exact (open_glued_ext _ _ _ _ _ _ _ _ _ Hr Hd Hg).
Qed.

(** A regular environment shifted along stages that compose to the
    same stage is pointwise equal. *)
Lemma erel_req_venv rho sigma sigma' tau :
  erel rho rho -> seq sigma sigma' ->
  env_req (venv (dcomp sigma tau) rho) (venv sigma' (venv tau rho)).
Proof.
  intros Hr Hs k s; apply rrel_req.
  exact (erel_venv_comp rho sigma sigma' tau Hr Hs k s s (seq_refl s)).
Qed.

(** The glued type at the identity stage. *)
Lemma glued_ty_base Delta T A rho delta :
  glued_ty Delta T A rho delta -> rglued_ty Delta T A rho delta.
Proof.
  intros [Hr H]; specialize (H dvar); rewrite dctx_id, ty_dsubst_id in H.
  refine (rglued_ty_ext _ _ _ _ _ _ _ _ _ H).
  - intros k z; apply rrel_req, Hr; intros i; reflexivity.
  - intros i; apply dsubst_id.
Qed.

Lemma glued_ty_ext Delta T A rho rho' delta delta' :
  glued_ty Delta T A rho delta -> erel rho' rho' -> env_req rho rho' -> seq delta delta' ->
  glued_ty Delta T A rho' delta'.
Proof.
  intros [_ H] Hr' Hr Hd; split; [exact Hr' |]; intros sigma.
  refine (rglued_ty_ext _ _ _ _ _ _ _ _ _ (H sigma)); [intros k z; apply Hr |].
  intros i; unfold dcomp; now rewrite (Hd i).
Qed.

(** * Substitution of dimensions *)

Theorem glued_ty_dsubst tau Delta T A rho delta :
  glued_ty Delta T A rho delta ->
  glued_ty (dctx tau Delta) (ty_dsubst tau T) A (venv tau rho) (dcomp tau delta).
Proof.
  intros [Hr H]; split; [exact (erel_venv _ _ _ _ Hr (seq_refl tau)) |].
  intros sigma; rewrite dctx_comp, ty_dsubst_comp.
  refine (rglued_ty_ext _ _ _ _ _ _ _ (erel_req_venv _ _ _ _ Hr (seq_refl sigma))
    (dcomp_assoc sigma tau delta) (H (dcomp sigma tau))).
Qed.

(** * Renaming *)

Theorem rglued_ty_ren T : forall Delta Delta' zeta A rho delta,
  ren_ok zeta Delta Delta' -> wf_ctx [] Delta' -> rglued_ty Delta T A rho delta ->
  rglued_ty Delta' (ty_ren zeta T) A (renv zeta rho) delta.
Proof.
  induction T as [| | | | c T1 IH1 e B IHB]; intros Delta Delta' zeta A rho delta Hz HD;
    destruct A as [| | | | a A1 e' B']; cbn [rglued_ty ty_ren]; try easy; intros [HT H];
    (split; [exact (proj1 (proj2 judg_ren) _ _ _ HT _ _ Hz HD) |]); try exact I.
  destruct H as (Hc & Hc' & HB & f & g & f' & g' & -> & -> & H).
  split; [exact Hc | split; [exact Hc' | split; [exact (IHB _ _ _ _ _ _ Hz HD HB) |]]].
  exists (tm_ren (up_ren zeta) f), (tm_ren (up_ren zeta) g), f', g'.
  split; [reflexivity | split; [reflexivity |]].
  intros Hcd; destruct (H Hcd) as (H1 & Hf & Hg); split; [exact (IH1 _ _ _ _ _ _ Hz HD H1) |].
  split; [exact (open_glued_ren _ _ _ _ _ _ _ _ _ Hz Hf) |].
  exact (open_glued_ren _ _ _ _ _ _ _ _ _ Hz Hg).
Qed.

Corollary glued_ty_ren zeta Delta Delta' T A rho delta :
  ren_ok zeta Delta Delta' -> wf_ctx [] Delta' -> glued_ty Delta T A rho delta ->
  glued_ty Delta' (ty_ren zeta T) A (renv zeta rho) delta.
Proof.
  intros Hz HD [Hr H]; split; [exact (erel_renv _ _ _ Hr) |]; intros sigma.
  rewrite ty_dsubst_ren.
  exact (rglued_ty_ren _ _ _ _ _ _ _ (ren_ok_dsubst sigma _ _ _ Hz) (wf_ctx_dsubst0 sigma _ HD)
    (H sigma)).
Qed.

Lemma glued_ty_wf_ctx Delta T A rho delta : glued_ty Delta T A rho delta -> wf_ctx [] Delta.
Proof.
  intros H; exact (wf_ty_wf_ctx _ _ _ (rglued_ty_wf _ _ _ _ _ (glued_ty_base _ _ _ _ _ H))).
Qed.

(** * Examples *)

(** [bool] is glued to the closure of [bool] under any regular values. *)
Example glued_ty_bool : glued_ty [] TBool TBool (fun _ => vtrue) dvar.
Proof.
  split; [intros k; apply vrel_nf |]; intros sigma; simpl; split; [now repeat constructor | exact I].
Qed.
