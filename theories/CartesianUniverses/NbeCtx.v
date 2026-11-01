(** The relations of C4's completeness model by name, and the
    environments of a context (C4's Norm, part (n3d8a),
    docs/plans/c4-norm.md): [cper], the relation at a closure, of a
    derivation of [teq] from the closure to itself at some level, which
    every derivation from the closure at any level has ([cper_iff]);
    [cteq], equality of type closures at a level; their laws of a
    partial equivalence; and equality of environments at a context and
    valid contexts, with symmetry and transitivity.

    Source: Written here, following C3's NbeCtx.v (CartesianCircle),
    which follows Abel, Normalization by Evaluation: Dependent Types
    and Impredicativity, habilitation thesis, LMU München, §4.4
    (p. 46): valid contexts [⊨ Γ, T] and their PERs of environments
    [(ρ, a) = (ρ', a') ∈ ⟦Γ, T⟧], defined by induction on the length of
    the context. Departures: C3's [cper] and [cteq] are fixpoints on
    the type; C4's are read off derivations of [teq] (NbePer.v), and a
    valid context chooses the level of each of its types before the
    environments it relates, as McTT's [per_ctx_env]
    (theories/Core/Semantic/PER/Definitions.v at commit 2643df3, MIT)
    chooses the level of [rel_typ] in [per_ctx_env_cons], so that a
    family is related at one level at every argument.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Export NbePerLaws.
Import ListNotations.

(** * The relation at a closure *)

(** [cper A ρ δ c c']: [c] and [c'] are related at the closure [A ρ δ],
    by the relation of a derivation from it to itself at some level. *)
Definition cper (A : ty) (rho : cenv) (delta : stage) (c c' : comp) : Prop :=
  exists l R, teq l A rho delta A rho delta R /\ R c c'.

(** [cteq l A ρ δ A' ρ' δ']: the type closures are equal at the level
    [l]. *)
Definition cteq (l : nat) (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  exists R, teq l A rho delta A' rho' delta' R.

(** A derivation from a closure to itself, from any derivation from it. *)
Lemma teq_refl_lvl l A rho delta A' rho' delta' R : cereg rho -> cereg rho' ->
  teq l A rho delta A' rho' delta' R -> teq l A rho delta A rho delta R.
Proof.
  intros Gr Gr' D.
  pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ Gr) (cereg_mono _ Gr'))) as D'.
  exact (teq_trans_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ Gr) (cereg_mono _ Gr') _ _ _ _ D'
           (cereg_mono _ Gr)).
Qed.

(** The relation at a closure is the relation of every derivation from
    it, at any level. *)
Lemma cper_iff l A rho delta A' rho' delta' R c c' : cereg rho -> cereg rho' ->
  teq l A rho delta A' rho' delta' R -> cper A rho delta c c' <-> R c c'.
Proof.
  intros Gr Gr' D; split.
  - intros (l1 & R1 & D1 & H1).
    exact (proj1 (teq_irrel_lvl _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_mono _ Gr) (cereg_mono _ Gr') D1 D _ _) H1).
  - intros H; exists l, R; split; [exact (teq_refl_lvl _ _ _ _ _ _ _ _ Gr Gr' D) | exact H].
Qed.

(** The relation of a derivation is a partial equivalence. *)
Lemma teq_per l A rho delta A' rho' delta' R : cereg rho -> cereg rho' ->
  teq l A rho delta A' rho' delta' R -> per R.
Proof. intros Gr Gr' D; exact (proj2 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ Gr) (cereg_mono _ Gr'))). Qed.

(** * Partial equivalence *)

Corollary cper_teq l A rho delta A' rho' delta' c c' : cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta' ->
  cper A rho delta c c' <-> cper A' rho' delta' c c'.
Proof.
  intros Gr Gr' (R & D).
  pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ Gr) (cereg_mono _ Gr'))) as D'.
  rewrite (cper_iff _ _ _ _ _ _ _ _ c c' Gr Gr' D), (cper_iff _ _ _ _ _ _ _ _ c c' Gr' Gr D').
  reflexivity.
Qed.

Corollary cper_sym A rho delta c c' : cereg rho ->
  cper A rho delta c c' -> cper A rho delta c' c.
Proof.
  intros Gr (l & R & D & H); exists l, R; split; [exact D |].
  exact (proj1 (teq_per _ _ _ _ _ _ _ _ Gr Gr D) _ _ H).
Qed.

Corollary cper_trans A rho delta c c' c'' : cereg rho ->
  cper A rho delta c c' -> cper A rho delta c' c'' -> cper A rho delta c c''.
Proof.
  intros Gr (l & R & D & H) H'; exists l, R; split; [exact D |].
  apply (cper_iff _ _ _ _ _ _ _ _ c' c'' Gr Gr D) in H'.
  exact (proj2 (teq_per _ _ _ _ _ _ _ _ Gr Gr D) _ _ _ H H').
Qed.

Corollary cper_refl A rho delta c c' : cereg rho ->
  cper A rho delta c c' -> cper A rho delta c c.
Proof. intros Gr H; exact (cper_trans _ _ _ _ _ _ Gr H (cper_sym _ _ _ _ _ Gr H)). Qed.

Corollary cper_refl_r A rho delta c c' : cereg rho ->
  cper A rho delta c c' -> cper A rho delta c' c'.
Proof. intros Gr H; exact (cper_trans _ _ _ _ _ _ Gr (cper_sym _ _ _ _ _ Gr H) H). Qed.

(** * Equality of type closures *)

Corollary cteq_sym l A rho delta A' rho' delta' : cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta' -> cteq l A' rho' delta' A rho delta.
Proof.
  intros Gr Gr' (R & D); exists R.
  exact (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ Gr) (cereg_mono _ Gr'))).
Qed.

Corollary cteq_trans l A rho delta A' rho' delta' A'' rho'' delta'' :
  cereg rho -> cereg rho' -> cereg rho'' ->
  cteq l A rho delta A' rho' delta' -> cteq l A' rho' delta' A'' rho'' delta'' ->
  cteq l A rho delta A'' rho'' delta''.
Proof.
  intros Gr Gr' Gr'' (R & D) (R' & D'); exists R.
  exact (teq_trans_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ Gr) (cereg_mono _ Gr') _ _ _ _ D'
           (cereg_mono _ Gr'')).
Qed.

Corollary cteq_refl l A rho delta A' rho' delta' : cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta' -> cteq l A rho delta A rho delta.
Proof. intros Gr Gr' (R & D); exists R; exact (teq_refl_lvl _ _ _ _ _ _ _ _ Gr Gr' D). Qed.

Corollary cteq_cumu l l' A rho delta A' rho' delta' : l <= l' ->
  cteq l A rho delta A' rho' delta' -> cteq l' A rho delta A' rho' delta'.
Proof. intros Hl (R & D); exists R; exact (teq_cumu _ _ _ _ _ _ _ _ _ Hl D). Qed.

(** * Environments of a context *)

Definition ctl (rho : cenv) : cenv := fun k => rho (S k).

Lemma cereg_ctl rho : cereg rho -> cereg (ctl rho).
Proof. intros G k; apply G. Qed.

(** [cenv_per Γ δ ρ ρ']: the environments are equal at [Γ], each type
    read under the left environment of the context before it, as
    Abel's [(ρ, a) = (ρ', a') ∈ ⟦Γ, T⟧]. *)
Fixpoint cenv_per (Gamma : list ty) (delta : stage) (rho rho' : cenv) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      cenv_per Gamma delta (ctl rho) (ctl rho') /\
      cper A (ctl rho) delta (rho 0) (rho' 0)
  end.

(** [Γ] is valid at [δ]: each type, read under equal regular
    environments of the context before it, gives equal closures at a
    level chosen before the environments, as Abel's [⊨ Γ, T] and
    McTT's [per_ctx_env]. *)
Fixpoint cctx (Gamma : list ty) (delta : stage) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      cctx Gamma delta /\
      exists l, forall rho rho', cereg rho -> cereg rho' -> cenv_per Gamma delta rho rho' ->
        cteq l A rho delta A rho' delta
  end.

Theorem cenv_per_sym Gamma delta rho rho' : cctx Gamma delta -> cereg rho -> cereg rho' ->
  cenv_per Gamma delta rho rho' -> cenv_per Gamma delta rho' rho.
Proof.
  revert rho rho'; induction Gamma as [| A Gamma IH]; intros rho rho' HG G G' H; [exact I |].
  destruct HG as (HG & l & HA), H as (H1 & H2).
  pose proof (cereg_ctl _ G) as T; pose proof (cereg_ctl _ G') as T'.
  split; [exact (IH _ _ HG T T' H1) |].
  apply (cper_teq _ _ _ _ _ _ _ _ _ T T' (HA _ _ T T' H1)), cper_sym; assumption.
Qed.

Theorem cenv_per_trans Gamma delta rho rho' rho'' :
  cctx Gamma delta -> cereg rho -> cereg rho' -> cereg rho'' ->
  cenv_per Gamma delta rho rho' -> cenv_per Gamma delta rho' rho'' ->
  cenv_per Gamma delta rho rho''.
Proof.
  revert rho rho' rho''; induction Gamma as [| A Gamma IH];
    intros rho rho' rho'' HG G G' G'' H H'; [exact I |].
  destruct HG as (HG & l & HA), H as (H1 & H2), H' as (H1' & H2').
  pose proof (cereg_ctl _ G) as T; pose proof (cereg_ctl _ G') as T';
    pose proof (cereg_ctl _ G'') as T''.
  split; [exact (IH _ _ _ HG T T' T'' H1 H1') |].
  apply (cper_trans _ _ _ _ _ _ T H2).
  apply (cper_teq _ _ _ _ _ _ _ _ _ T T' (HA _ _ T T' H1)), H2'.
Qed.

(** * Examples *)

(** [bool] is valid after the empty context, at the level [0]. *)
Example cctx_bool delta : cctx [TBool] delta.
Proof.
  split; [exact I |]; exists 0; intros rho rho' _ _ _; exists bool_rel.
  constructor; apply releq_refl.
Qed.
