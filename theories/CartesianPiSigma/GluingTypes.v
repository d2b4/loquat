(** Glued types for C1c's gluing relation (Gluing.v): a type of the
    syntax, judged under no cofibration hypotheses, is glued to the
    closure of a type of the semantics (a type, the values of its term
    variables and the stage of its dimensions) when the two have the
    same head and their parts are glued: at Π and Σ the domains after
    every renaming, and the families at every term glued to a value;
    at a path type the lines at every dimension term, and the
    endpoints, which reflection of a neutral path at [0] or [1] needs.
    A glued type at every stage ([glue_ty]) asks the closure's values
    to be regular, so that it is invariant under pointwise equal
    stages; it is closed under substitution of dimensions, and its
    domains, families and lines are glued types in turn.

    Source: Written here, following C1b's GluingReflection.v
    (CartesianPaths), whose [rglue_ty] and [glue_ty] these extend with
    Π and Σ, after Hu, Jang and Pientka, Normalization by evaluation
    for modal dependent type theory, JFP 33, 2023, §7.2 (the gluing of
    types, from p. 30). Departures: C1b's semantic types are values of
    their own; C1c's are closures, as its readback is directed by them
    (Evaluation.v), so a glued type carries the closure, and the
    clauses at Π and Σ are Kripke over renamings, as the relation's.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingRenaming, CartesianPiSigma.StageLaws,
    CartesianPiSigma.EvalStage, CartesianPiSigma.ReadingLaws, CartesianPiSigma.Renaming,
    CartesianPiSigma.DimStability, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.SyntaxLaws, CartesianPiSigma.SubstLaws,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianPiSigma Require Export GluingRenaming.
From Loquat.CartesianPiSigma Require Import StageLaws EvalStage ReadingLaws Renaming DimStability
  ContextLaws SyntaxLaws SubstLaws.
Import ListNotations.

(** * Glued types *)

(** [rglue_ty s Δ T A ρ δ]: [T] is a type in [Δ], glued at the shape
    [s] to the closure of [A] under [ρ] and [δ], at one stage. *)
Fixpoint rglue_ty (s : shape) (Delta : list ty) (T A : ty) (rho : nat -> val)
  (delta : stage) {struct s} : Prop :=
  wf_ty [] Delta T /\
  match s, T, A with
  | SBool, TBool, TBool => True
  | SPi s1 s2, TPi T1 T2, TPi A1 A2
  | SSigma s1 s2, TSigma T1 T2, TSigma A1 A2 =>
      forall xi Delta', ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
      rglue_ty s1 Delta' (ty_ren xi T1) A1 (renv xi rho) delta /\
      forall b x, vrel x x -> glue s1 Delta' (ty_ren xi T1) b x ->
      rglue_ty s2 Delta' (ty_subst1 b (ty_ren (up_ren xi) T2)) A2 (econs x (renv xi rho)) delta
  | SPath s1, TPath T1 t0 t1, TPath A1 a0 a1 =>
      (forall r, rglue_ty s1 Delta (ty_dsubst1 r T1) A1 rho (dscons r delta)) /\
      (forall n, glue s1 Delta (ty_dsubst1 d0 T1) t0 (eval n a0 rho delta)) /\
      (forall n, glue s1 Delta (ty_dsubst1 d1 T1) t1 (eval n a1 rho delta))
  | _, _, _ => False
  end.

(** [glue_ty s Δ T A ρ δ]: glued at every stage, with [ρ] regular. *)
Definition glue_ty (s : shape) (Delta : list ty) (T A : ty) (rho : nat -> val)
  (delta : stage) : Prop :=
  erel rho rho /\
  forall sigma, rglue_ty s (dctx sigma Delta) (ty_dsubst sigma T) A (venv sigma rho)
                  (dcomp sigma delta).

Lemma rglue_ty_wf s Delta T A rho delta : rglue_ty s Delta T A rho delta -> wf_ty [] Delta T.
Proof. destruct s; intros [H _]; exact H. Qed.

(** * Pointwise equal closures *)

Lemma env_req_sym rho rho' : env_req rho rho' -> env_req rho' rho.
Proof. intros H k sigma; apply req_sym, H. Qed.

Lemma env_req_renv xi rho rho' : env_req rho rho' -> env_req (renv xi rho) (renv xi rho').
Proof. intros H k sigma; apply req_ren, H. Qed.

Lemma env_req_cons x rho rho' : env_req rho rho' -> env_req (econs x rho) (econs x rho').
Proof. intros H [| k] sigma; [apply req_refl | apply H]. Qed.

Theorem rglue_ty_ext s : forall Delta T A rho rho' delta delta',
  env_req rho rho' -> seq delta delta' ->
  rglue_ty s Delta T A rho delta -> rglue_ty s Delta T A rho' delta'.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1];
    intros Delta T A rho rho' delta delta' Hr Hd;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1], A as [| A1 A2 | A1 A2 | A1 a0 a1];
    simpl; try easy; intros [HT H]; split; try exact HT.
  1, 2: intros xi Delta' Hxi HD; destruct (H _ _ Hxi HD) as [H1 H2]; split;
    [exact (IH1 _ _ _ _ _ _ _ (env_req_renv xi _ _ Hr) Hd H1) |];
    intros b x Hx Hb;
    exact (IH2 _ _ _ _ _ _ _ (env_req_cons x _ _ (env_req_renv xi _ _ Hr)) Hd (H2 b x Hx Hb)).
  destruct H as (H1 & H2 & H3); split; [| split].
  - intros r; exact (IH1 _ _ _ _ _ _ _ Hr (dscons_seq r _ _ Hd) (H1 r)).
  - intros n; eapply glue_le; [| exact (H2 n)]; intros sigma.
    exact (proj1 (eval_ext n a0 _ _ _ _ (env_req_sym _ _ Hr) (seq_sym _ _ Hd) sigma)).
  - intros n; eapply glue_le; [| exact (H3 n)]; intros sigma.
    exact (proj1 (eval_ext n a1 _ _ _ _ (env_req_sym _ _ Hr) (seq_sym _ _ Hd) sigma)).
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
Lemma glue_ty_base s Delta T A rho delta :
  glue_ty s Delta T A rho delta -> rglue_ty s Delta T A rho delta.
Proof.
  intros [Hr H]; specialize (H dvar); rewrite dctx_id, ty_dsubst_id in H.
  refine (rglue_ty_ext _ _ _ _ _ _ _ _ _ _ H).
  - intros k z; apply rrel_req, Hr; intros i; reflexivity.
  - intros i; apply dsubst_id.
Qed.

(** * Substitution of dimensions *)

Theorem glue_ty_dsubst tau s Delta T A rho delta :
  glue_ty s Delta T A rho delta ->
  glue_ty s (dctx tau Delta) (ty_dsubst tau T) A (venv tau rho) (dcomp tau delta).
Proof.
  intros [Hr H]; split; [exact (erel_venv _ _ _ _ Hr (seq_refl tau)) |].
  intros sigma; rewrite dctx_comp, ty_dsubst_comp.
  refine (rglue_ty_ext _ _ _ _ _ _ _ _ (erel_req_venv _ _ _ _ Hr (seq_refl sigma))
    (dcomp_assoc sigma tau delta) (H (dcomp sigma tau))).
Qed.

(** * Parts of glued types *)

(** Π and Σ, which share their clause. *)
Definition sbind (k : bool) (s1 s2 : shape) : shape := if k then SPi s1 s2 else SSigma s1 s2.
Definition tbind (k : bool) (A B : ty) : ty := if k then TPi A B else TSigma A B.

Lemma rglue_ty_bind k s1 s2 Delta T1 T2 A1 A2 rho delta xi Delta' :
  rglue_ty (sbind k s1 s2) Delta (tbind k T1 T2) (tbind k A1 A2) rho delta ->
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  rglue_ty s1 Delta' (ty_ren xi T1) A1 (renv xi rho) delta /\
  forall b x, vrel x x -> glue s1 Delta' (ty_ren xi T1) b x ->
  rglue_ty s2 Delta' (ty_subst1 b (ty_ren (up_ren xi) T2)) A2 (econs x (renv xi rho)) delta.
Proof. destruct k; intros [_ H] Hxi HD; exact (H _ _ Hxi HD). Qed.

Lemma glue_ty_dom k s1 s2 Delta T1 T2 A1 A2 rho delta xi Delta' :
  glue_ty (sbind k s1 s2) Delta (tbind k T1 T2) (tbind k A1 A2) rho delta ->
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
  glue_ty s1 Delta' (ty_ren xi T1) A1 (renv xi rho) delta.
Proof.
  intros [Hr H] Hxi HD; split; [exact (erel_renv xi _ _ Hr) |]; intros sigma.
  assert (H' : rglue_ty (sbind k s1 s2) (dctx sigma Delta)
                 (tbind k (ty_dsubst sigma T1) (ty_dsubst sigma T2)) (tbind k A1 A2)
                 (venv sigma rho) (dcomp sigma delta)) by (destruct k; exact (H sigma)).
  rewrite ty_dsubst_ren.
  exact (proj1 (rglue_ty_bind _ _ _ _ _ _ _ _ _ _ _ _ H' (ren_ok_dsubst sigma _ _ _ Hxi)
    (wf_ctx_dsubst sigma _ HD))).
Qed.

Lemma glue_ty_fam k s1 s2 Delta T1 T2 A1 A2 rho delta xi Delta' b x :
  glue_ty (sbind k s1 s2) Delta (tbind k T1 T2) (tbind k A1 A2) rho delta ->
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> vrel x x -> glue s1 Delta' (ty_ren xi T1) b x ->
  glue_ty s2 Delta' (ty_subst1 b (ty_ren (up_ren xi) T2)) A2 (econs x (renv xi rho)) delta.
Proof.
  intros [Hr H] Hxi HD Hx Hb; split; [exact (erel_econs _ _ _ _ Hx (erel_renv xi _ _ Hr)) |].
  intros sigma.
  assert (H' : rglue_ty (sbind k s1 s2) (dctx sigma Delta)
                 (tbind k (ty_dsubst sigma T1) (ty_dsubst sigma T2)) (tbind k A1 A2)
                 (venv sigma rho) (dcomp sigma delta)) by (destruct k; exact (H sigma)).
  pose proof (glue_dsubst sigma _ _ _ _ _ Hb) as Hb'; rewrite ty_dsubst_ren in Hb'.
  pose proof (proj2 (rglue_ty_bind _ _ _ _ _ _ _ _ _ _ _ _ H' (ren_ok_dsubst sigma _ _ _ Hxi)
    (wf_ctx_dsubst sigma _ HD)) _ _ (vrel_shift _ _ _ _ Hx (seq_refl sigma)) Hb') as Hf.
  rewrite ty_dsubst_subst1, ty_dsubst_ren.
  refine (rglue_ty_ext _ _ _ _ _ _ _ _ _ (seq_refl _) Hf).
  intros [| j] s; apply req_refl.
Qed.

(** The line of a glued path type, at a fresh dimension. *)
Lemma glue_ty_line s1 Delta T1 t0 t1 A1 a0 a1 rho delta :
  glue_ty (SPath s1) Delta (TPath T1 t0 t1) (TPath A1 a0 a1) rho delta ->
  glue_ty s1 (dshift_ctx Delta) T1 A1 (venv dshift rho) (dscons (dvar 0) (dcomp dshift delta)).
Proof.
  intros [Hr H]; split; [exact (erel_venv _ _ _ _ Hr (seq_refl dshift)) |]; intros sigma.
  destruct (H (dcomp sigma dshift)) as (_ & Hl & _); specialize (Hl (sigma 0)).
  rewrite ty_dsubst1_dup in Hl.
  rewrite <- dctx_dshift, dctx_comp.
  replace (ty_dsubst sigma T1) with (ty_dsubst (dscons (sigma 0) (dcomp sigma dshift)) T1)
    by (apply ty_dsubst_ext; intros [| i]; reflexivity).
  refine (rglue_ty_ext _ _ _ _ _ _ _ _ (erel_req_venv _ _ _ _ Hr (seq_refl sigma)) _ Hl).
  intros [| i]; [reflexivity | apply dcomp_assoc].
Qed.

(** The endpoints of a glued path type. *)
Lemma glue_ty_ends s1 Delta T1 t0 t1 A1 a0 a1 rho delta :
  glue_ty (SPath s1) Delta (TPath T1 t0 t1) (TPath A1 a0 a1) rho delta ->
  (forall n, glue s1 Delta (ty_dsubst1 d0 T1) t0 (eval n a0 rho delta)) /\
  (forall n, glue s1 Delta (ty_dsubst1 d1 T1) t1 (eval n a1 rho delta)).
Proof. intros H; destruct (glue_ty_base _ _ _ _ _ _ H) as (_ & _ & H0 & H1); exact (conj H0 H1). Qed.

(** * Examples *)

(** [bool] is glued to the closure of [bool] under any regular values. *)
Example glue_ty_bool : glue_ty SBool [] TBool TBool (fun _ => vtrue) dvar.
Proof.
  split; [intros k; apply vrel_nf |]; intros sigma; simpl; split; [now repeat constructor | exact I].
Qed.
