(** The model of C1b-SNe's judgments in the domain of Evaluation.v: a
    reading of a path type is a function whose values at [0] and [1]
    are the type's endpoints and whose values on its line are again
    well typed; reflected neutrals are well typed; and the semantic
    counterparts of the rules that the fundamental lemma
    (Completeness.v) uses.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §6.1
    (the PER model, pp. 23–26) and the realizability of reflected
    neutrals in §6.2 (p. 27). Departures:
    - Two values are related when their readings are equal at every
      stage, so the model needs no partial equivalence of its own: it
      only says which readings are well typed ([rtyped]) and which
      types well formed ([rwf]), stage by stage.
    - Types depend on terms only through the endpoints of path types,
      so the model is indexed by a type's shape, not by a semantic
      universe.

    System: CartesianPaths_SNe. Layer: algorithms.
    Dependencies: CartesianPaths_SNe.EvalSubst, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths_SNe Require Export EvalSubst.
Import ListNotations.

(** * Well-typed readings *)

Fixpoint rtyped (s : shape) (A : rty) (a : rd) : Prop :=
  match s with
  | SBool => match a with RNf _ => True | RPath _ => False end
  | SPath s =>
      match a with
      | RPath f =>
          req (f d0) (rend0 A) /\ req (f d1) (rend1 A) /\
          forall r, rtyped s (rline A r) (f r)
      | RNf _ => False
      end
  end.

Fixpoint rwf (s : shape) (A : rty) : Prop :=
  match s with
  | SBool => match A with RTBool => True | RTPath _ _ _ => False end
  | SPath s =>
      match A with
      | RTPath L e0 e1 =>
          (forall r, rwf s (L r)) /\ rtyped s (L d0) e0 /\ rtyped s (L d1) e1
      | RTBool => False
      end
  end.

Lemma rtyped_req s A a b : rtyped s A a -> req a b -> rtyped s A b.
Proof.
  revert A a b; induction s as [| s IH]; intros A [t | f] [t' | g]; simpl; try tauto.
  intros (H0 & H1 & H) Hfg; split; [| split].
  - eapply req_trans; [apply req_sym, Hfg | exact H0].
  - eapply req_trans; [apply req_sym, Hfg | exact H1].
  - intros r; eapply IH; [apply H | apply Hfg].
Qed.

Lemma rtyped_rteq s A B a : rtyped s A a -> rteq A B -> rtyped s B a.
Proof.
  revert A B a; induction s as [| s IH]; intros A B [t | f]; simpl; try tauto.
  intros (H0 & H1 & H) HAB; split; [| split].
  - eapply req_trans; [exact H0 | now apply rend0_rteq].
  - eapply req_trans; [exact H1 | now apply rend1_rteq].
  - intros r; eapply IH; [apply H | now apply rline_rteq].
Qed.

Lemma rwf_rteq s A B : rwf s A -> rteq A B -> rwf s B.
Proof.
  revert A B; induction s as [| s IH]; intros [| L e0 e1] [| L' e0' e1']; simpl; try tauto.
  intros (HL & H0 & H1) (HLL & H0' & H1'); split; [| split].
  - intros r; eapply IH; [apply HL | apply HLL].
  - eapply rtyped_rteq; [eapply rtyped_req; [exact H0 | exact H0'] | apply HLL].
  - eapply rtyped_rteq; [eapply rtyped_req; [exact H1 | exact H1'] | apply HLL].
Qed.

(** Reflection: a neutral read at a well-formed type is well typed. *)
Lemma rreflect_typed s A e : rwf s A -> rtyped s A (rreflect A e).
Proof.
  revert A e; induction s as [| s IH]; intros [| L e0 e1] e; simpl; try tauto.
  intros (HL & H0 & H1); split; [| split]; try apply req_refl.
  intros [| | j]; auto.
Qed.

Lemma rtyped_path s A a : rtyped (SPath s) A a -> exists f, a = RPath f.
Proof. destruct a; simpl; [tauto | eauto]. Qed.

(** * Well-typed values *)

Definition typed (s : shape) (T : tval) (v : val) : Prop :=
  forall sigma, rtyped s (T sigma) (v sigma).

Definition wf (s : shape) (T : tval) : Prop := forall sigma, rwf s (T sigma).

(** An environment fits [Γ] when its values read pointwise equal
    stages alike and each is well typed at its variable's type. *)
Definition good (Gamma : list ty) (rho : nat -> val) (delta : stage) : Prop :=
  erel rho rho /\
  forall n A, in_ctx Gamma n A -> typed (shape_of A) (evalty A rho delta) (rho n).

(** * Evaluation at a stage *)

Lemma eval_stage t rho delta sigma :
  erel rho rho -> req (eval t rho delta sigma) (eval t (venv sigma rho) (dcomp sigma delta) dvar).
Proof.
  intros H; eapply req_trans; [| apply (eval_nat t rho delta sigma H), seq_refl].
  apply eval_ext; [exact H | apply seq_refl | intros n; symmetry; apply dsubst_id].
Qed.

Lemma evalty_stage A rho delta sigma :
  erel rho rho ->
  rteq (evalty A rho delta sigma) (evalty A (venv sigma rho) (dcomp sigma delta) dvar).
Proof.
  intros H; eapply rteq_trans; [| apply (evalty_nat A rho delta sigma H), seq_refl].
  apply evalty_ext; [exact H | apply seq_refl | intros n; symmetry; apply dsubst_id].
Qed.

Lemma dsubst1_seq r sigma delta :
  seq (dcomp sigma (dcomp delta (dscons r dvar)))
    (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)).
Proof. intros [| n]; reflexivity. Qed.

Lemma eval_dsubst1 t r rho delta sigma :
  erel rho rho ->
  req (eval (tm_dsubst1 r t) rho delta sigma)
    (eval t (venv sigma rho) (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)) dvar).
Proof.
  intros H; eapply req_trans; [apply (eval_dsubst t rho delta _ H), seq_refl |].
  eapply req_trans; [apply eval_stage, H |].
  apply eval_ext; [apply erel_venv; auto using seq_refl | apply dsubst1_seq | apply seq_refl].
Qed.

Lemma evalty_dsubst1 A r rho delta sigma :
  erel rho rho ->
  rteq (evalty (ty_dsubst1 r A) rho delta sigma)
    (evalty A (venv sigma rho) (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)) dvar).
Proof.
  intros H; eapply rteq_trans; [apply (evalty_dsubst A rho delta _ H), seq_refl |].
  eapply rteq_trans; [apply evalty_stage, H |].
  apply evalty_ext; [apply erel_venv; auto using seq_refl | apply dsubst1_seq | apply seq_refl].
Qed.

Lemma dshift_seq r D : seq (dcomp (dscons r D) dshift) D.
Proof. intros n; reflexivity. Qed.

(** * Environments under a binder of a dimension *)

Lemma good_dshift Gamma rho delta sigma r :
  good Gamma rho delta -> good (dshift_ctx Gamma) (venv sigma rho) (dscons r (dcomp sigma delta)).
Proof.
  intros [He Hg]; split; [apply erel_venv; auto using seq_refl |].
  intros n B HB k; destruct (in_ctx_dshift_inv _ _ _ HB) as (A & HA & ->).
  unfold ty_dshift; rewrite shape_of_dsubst.
  eapply rtyped_rteq; [apply (Hg _ _ HA (dcomp k sigma)) |].
  eapply rteq_trans; [apply (evalty_nat A rho delta sigma He), seq_refl |].
  apply rteq_sym; eapply rteq_trans; [apply (evalty_dsubst A _ _ _ (erel_venv _ _ _ _ He
    (seq_refl _))), seq_refl |].
  apply evalty_ext; [apply erel_venv; auto using seq_refl | apply dshift_seq | apply seq_refl].
Qed.
