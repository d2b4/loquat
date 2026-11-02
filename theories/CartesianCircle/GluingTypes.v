(** Glued types for C3's gluing relation (Gluing.v): a type of the
    syntax, judged under no cofibration hypotheses, is glued to the
    closure of a type of the semantics (a type, the values of its term
    variables and the stage of its dimensions) when the two have the
    same head and their parts are glued, as in C1c and C2; the circle is
    glued to the circle. At a Glue type the
    syntactic cofibration and the closure's, at the stage, entail each
    other, and the bases are glued; where the cofibration holds, the
    parts are glued too, and the syntactic equivalence is glued to the
    closure's at the shape of [equiv T B] (Gluing.v's [rglued]), and every
    readback of the closure's equivalence at its [equiv T B] is a
    normal form the syntactic one is related to. Reflection off
    the cofibration needs the entailments, to equate an [unglue] with
    one along the cofibration readback writes; reification of an
    [unglue] needs the function, which its reading applies at the
    stages where the cofibration holds ([vunglue_at], Evaluation.v),
    composition at the Glue type the contraction of its fibers, and
    reification of the Glue type the readback of the equivalence,
    which (a′)'s type readback writes at the faces (parts (l4a) and
    (l4c1) of docs/plans/c3-plainness.md).
    A glued type at every stage ([glued_ty]) asks the closure's values
    to be regular, so that it is invariant under pointwise equal
    stages; it is closed under substitution of dimensions. Its parts
    are in GluingTypeParts.v. Part (d6c4) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingTypes.v (CartesianGlue),
    with the circle's clause, and through it C1c's GluingTypes.v
    (CartesianPiSigma), after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §7.2
    (the gluing of types, from p. 30). C2's departure, the clause of
    Glue types, which C1c lacks, stays, its equivalence related to its
    readback rather than its type glued at [equiv T B], which is not a
    subterm of the Glue type, so that the relation still recurs on the
    shape; departing from C2, the equivalence is glued as a term, by
    Gluing.v's relation, not only its function.
    As in Gluing.v, the relation reads the cofibration in the syntactic
    type, not in the shape.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingRenaming, CartesianCircle.StageLaws,
    CartesianCircle.EvalStage, CartesianCircle.ReadingLaws,
    CartesianCircle.DimStability, CartesianCircle.ContextLaws,
    CartesianCircle.Presupposition, CartesianInterval.Stages,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages Decision.
From Loquat.CartesianCircle Require Export GluingRenaming.
From Loquat.CartesianCircle Require Import StageLaws EvalStage ReadingLaws DimStability ContextLaws
  Presupposition.
Import ListNotations.

(** * Glued types *)

(** [rglued_ty s Δ T A ρ δ]: [T] is a type in [Δ], glued at the shape
    [s] to the closure of [A] under [ρ] and [δ], at one stage. *)
Fixpoint rglued_ty (s : shape) (Delta : list ty) (T A : ty) (rho : nat -> val)
  (delta : stage) {struct s} : Prop :=
  wf_ty [] Delta T /\
  match s, T, A with
  | SBool, TBool, TBool => True
  | SS1, TS1, TS1 => True
  | SPi s1 s2, TPi T1 T2, TPi A1 A2
  | SSigma s1 s2, TSigma T1 T2, TSigma A1 A2 =>
      forall xi Delta', ren_ok xi Delta Delta' -> wf_ctx [] Delta' ->
      rglued_ty s1 Delta' (ty_ren xi T1) A1 (renv xi rho) delta /\
      forall b x, vrel x x -> glued s1 Delta' (ty_ren xi T1) b x ->
      rglued_ty s2 Delta' (ty_subst1 b (ty_ren (up_ren xi) T2)) A2 (econs x (renv xi rho)) delta
  | SPath s1, TPath T1 t0 t1, TPath A1 a0 a1 =>
      (forall r, rglued_ty s1 Delta (ty_dsubst1 r T1) A1 rho (dscons r delta)) /\
      (forall n, glued s1 Delta (ty_dsubst1 d0 T1) t0 (eval n a0 rho delta)) /\
      (forall n, glued s1 Delta (ty_dsubst1 d1 T1) t1 (eval n a1 rho delta))
  | SGlue _ s1 s2, TGlue c T1 f B, TGlue a A1 g B' =>
      entails [c] (csubst delta a) /\ entails [csubst delta a] c /\
      rglued_ty s2 Delta B B' rho delta /\
      if decide [] c then
        rglued_ty s1 Delta T1 A1 rho delta /\
        (forall n, rglued (shape_of (equiv T1 B)) Delta (equiv T1 B) f
                     (eval n g rho delta dvar)) /\
        forall n f', readback n (equiv A1 B') rho delta (eval n g rho delta) = Some f' ->
          nf_of Delta (equiv T1 B) f f'
      else True
  | _, _, _ => False
  end.

(** [glued_ty s Δ T A ρ δ]: glued at every stage, with [ρ] regular. *)
Definition glued_ty (s : shape) (Delta : list ty) (T A : ty) (rho : nat -> val)
  (delta : stage) : Prop :=
  erel rho rho /\
  forall sigma, rglued_ty s (dctx sigma Delta) (ty_dsubst sigma T) A (venv sigma rho)
                  (dcomp sigma delta).

Lemma rglued_ty_wf s Delta T A rho delta : rglued_ty s Delta T A rho delta -> wf_ty [] Delta T.
Proof. destruct s; intros [H _]; exact H. Qed.

(** * Pointwise equal closures *)

Theorem rglued_ty_ext s : forall Delta T A rho rho' delta delta',
  env_req rho rho' -> seq delta delta' ->
  rglued_ty s Delta T A rho delta -> rglued_ty s Delta T A rho' delta'.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c0 s1 IH1 s2 IH2 |];
    intros Delta T A rho rho' delta delta' Hr Hd;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | c T1 f B |],
      A as [| A1 A2 | A1 A2 | A1 a0 a1 | a A1 g B' |];
    cbn [rglued_ty]; try easy; intros [HT H]; split; try exact HT.
  1, 2: intros xi Delta' Hxi HD; destruct (H _ _ Hxi HD) as [H1 H2]; split;
    [exact (IH1 _ _ _ _ _ _ _ (env_req_renv xi _ _ Hr) Hd H1) |];
    intros b x Hx Hb;
    exact (IH2 _ _ _ _ _ _ _ (env_req_cons x _ _ (env_req_renv xi _ _ Hr)) Hd (H2 b x Hx Hb)).
  - destruct H as (H1 & H2 & H3); split; [| split].
    + intros r; exact (IH1 _ _ _ _ _ _ _ Hr (dscons_seq r _ _ Hd) (H1 r)).
    + intros n; eapply glued_le; [| exact (H2 n)]; intros sigma.
      exact (proj1 (eval_ext n a0 _ _ _ _ (env_req_sym _ _ Hr) (seq_sym _ _ Hd) sigma)).
    + intros n; eapply glued_le; [| exact (H3 n)]; intros sigma.
      exact (proj1 (eval_ext n a1 _ _ _ _ (env_req_sym _ _ Hr) (seq_sym _ _ Hd) sigma)).
  - rewrite <- (csubst_ext _ _ a Hd); destruct H as (Hc & Hc' & HB & H).
    split; [exact Hc | split; [exact Hc' | split; [exact (IH2 _ _ _ _ _ _ _ Hr Hd HB) |]]].
    destruct (decide [] c); [| exact I]; destruct H as (H1 & H2 & H3).
    split; [exact (IH1 _ _ _ _ _ _ _ Hr Hd H1) | split].
    + intros n; eapply rglued_req; [| exact (H2 n)].
      exact (eval_ext n g _ _ _ _ (env_req_sym _ _ Hr) (seq_sym _ _ Hd) dvar).
    + intros n f' Hf; apply (H3 n); rewrite <- Hf.
      exact (readback_ext n _ _ _ _ _ _ _ Hr Hd (eval_ext n g _ _ _ _ Hr Hd)).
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
Lemma glued_ty_base s Delta T A rho delta :
  glued_ty s Delta T A rho delta -> rglued_ty s Delta T A rho delta.
Proof.
  intros [Hr H]; specialize (H dvar); rewrite dctx_id, ty_dsubst_id in H.
  refine (rglued_ty_ext _ _ _ _ _ _ _ _ _ _ H).
  - intros k z; apply rrel_req, Hr; intros i; reflexivity.
  - intros i; apply dsubst_id.
Qed.

(** * Substitution of dimensions *)

Theorem glued_ty_dsubst tau s Delta T A rho delta :
  glued_ty s Delta T A rho delta ->
  glued_ty s (dctx tau Delta) (ty_dsubst tau T) A (venv tau rho) (dcomp tau delta).
Proof.
  intros [Hr H]; split; [exact (erel_venv _ _ _ _ Hr (seq_refl tau)) |].
  intros sigma; rewrite dctx_comp, ty_dsubst_comp.
  refine (rglued_ty_ext _ _ _ _ _ _ _ _ (erel_req_venv _ _ _ _ Hr (seq_refl sigma))
    (dcomp_assoc sigma tau delta) (H (dcomp sigma tau))).
Qed.

Lemma glued_ty_ext s Delta T A rho rho' delta delta' :
  glued_ty s Delta T A rho delta -> erel rho' rho' -> env_req rho rho' -> seq delta delta' ->
  glued_ty s Delta T A rho' delta'.
Proof.
  intros [_ H] Hr' Hr Hd; split; [exact Hr' |]; intros sigma.
  refine (rglued_ty_ext _ _ _ _ _ _ _ _ _ _ (H sigma)); [intros k z; apply Hr |].
  intros i; unfold dcomp; now rewrite (Hd i).
Qed.

Lemma glued_ty_wf_ctx s Delta T A rho delta : glued_ty s Delta T A rho delta -> wf_ctx [] Delta.
Proof.
  intros H; exact (wf_ty_wf_ctx _ _ _ (rglued_ty_wf _ _ _ _ _ _ (glued_ty_base _ _ _ _ _ _ H))).
Qed.

(** * Examples *)

(** [bool] is glued to the closure of [bool] under any regular values. *)
Example glued_ty_bool : glued_ty SBool [] TBool TBool (fun _ => vtrue) dvar.
Proof.
  split; [intros k; apply vrel_nf |]; intros sigma; simpl; split; [now repeat constructor | exact I].
Qed.

(** The circle is glued to the closure of the circle. *)
Example glued_ty_s1 : glued_ty SS1 [] TS1 TS1 (fun _ => vtrue) dvar.
Proof.
  split; [intros k; apply vrel_nf |]; intros sigma; simpl; split; [now repeat constructor | exact I].
Qed.
