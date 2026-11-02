(** The model of C4-SNe's judgments in the domain of Domain.v: which
    readings are well typed and which well formed, stage by stage, with
    a reading of the universe well typed when it is a neutral code or
    the code of a small type; values and environments that are well
    typed at every stage; and evaluation at a stage and under a binder
    of a dimension.

    Source: Written here, following CartesianPaths.TypedReadings (C1b)
    and CartesianPaths_SNe.Model (C1b-SNe), which follow Hu, Jang and
    Pientka, Normalization by evaluation for modal dependent type
    theory, JFP 33, 2023, §6.1 (the PER model) and §6.2 (realizability
    of reflected neutrals). Departures from C1b-SNe:
    - C1b's predicates recur on the shape of the syntactic type; these
      recur on the reading of the type, since a decoded type has no
      syntactic shape.
    - The universe is read in two layers, as in McTT's model by levels:
      [rtyped_ P] and [rwf_ u P] take what a code must be ([P]) and
      whether the universe is a type ([u]); the small types are those
      of [rwf0], with no universe, and a reading of the universe is
      well typed when it codes a small type.
    - A well-typed reading of [bool] is a normal boolean, and one of
      the universe that is not a code, or of the decoding of a neutral
      code, a neutral, as is the code of a neutral type's reading
      (NormalForms.v); a good
      environment also reads alike along renamings (RenameReadings.v),
      so that readback's fuel suffices. Together they make readback's
      outputs normal (ReadbackNormal.v), and [if] on a neutral a
      neutral.
    - Two values are related when their readings are equal at every
      stage, as in C1b-SNe, so the model needs no semantic universe of
      its own: no rule of C4-SNe relates the universe to anything but
      itself.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.EvalSubst,
    CartesianUniverses_SNe.RenameReadings, CartesianUniverses_SNe.NormalForms, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export EvalSubst RenameReadings NormalForms.
Import ListNotations.

(** * Well-typed readings *)

(** A reading well typed at [A], where a code must be one of [P]. *)
Fixpoint rtyped_ (P : rty -> Prop) (A : rty) (a : rd) : Prop :=
  match A with
  | RTPath L e0 e1 =>
      match a with
      | RPath f => req (f d0) e0 /\ req (f d1) e1 /\ forall r, rtyped_ P (L r) (f r)
      | _ => False
      end
  | RTU => match a with RCode B => P B | RNf e => ne e | RPath _ => False end
  | RTBool => match a with RNf t => nfb t | _ => False end
  | RTNe _ => match a with RNf e => ne e | _ => False end
  end.

(** A well-formed reading of a type, where the universe is one when [u]
    holds. *)
Fixpoint rwf_ (u : Prop) (P : rty -> Prop) (A : rty) : Prop :=
  match A with
  | RTPath L e0 e1 =>
      (forall r, rwf_ u P (L r)) /\ rtyped_ P (L d0) e0 /\ rtyped_ P (L d1) e1
  | RTU => u
  | RTBool => True
  | RTNe e => ne e
  end.

(** The small types, the codes of the universe. *)
Definition rwf0 : rty -> Prop := rwf_ False (fun _ => False).

Definition rtyped : rty -> rd -> Prop := rtyped_ rwf0.
Definition rwf : rty -> Prop := rwf_ True rwf0.

(** What a code may be is closed under equal readings. *)
Definition closed (P : rty -> Prop) : Prop := forall A B, P A -> rteq A B -> P B.

Lemma rtyped_req P A a b : closed P -> rtyped_ P A a -> req a b -> rtyped_ P A b.
Proof.
  intros HP; revert a b; induction A as [| L IH e0 e1 | |]; intros [x | f | B] [x' | g | B'];
    simpl; try tauto; try (intros ? ?; subst; assumption).
  - intros (H0 & H1 & H) Hfg; split; [| split].
    + eapply req_trans; [apply req_sym, Hfg | exact H0].
    + eapply req_trans; [apply req_sym, Hfg | exact H1].
    + intros r; eapply IH; [apply H | apply Hfg].
  - intros; eapply HP; eauto.
Qed.

Lemma rtyped_rteq P A B a : rtyped_ P A a -> rteq A B -> rtyped_ P B a.
Proof.
  revert B a; induction A as [| L IH e0 e1 | |]; intros [| L' e0' e1' | |] [x | f | C];
    simpl; try tauto; try (intros ? ?; subst; assumption).
  intros (H0 & H1 & H) (HL & H0' & H1'); split; [| split].
  - eapply req_trans; [exact H0 | exact H0'].
  - eapply req_trans; [exact H1 | exact H1'].
  - intros r; eapply IH; [apply H | apply HL].
Qed.

Lemma rwf_rteq u P A B : closed P -> rwf_ u P A -> rteq A B -> rwf_ u P B.
Proof.
  intros HP; revert B; induction A as [| L IH e0 e1 | |]; intros [| L' e0' e1' | |];
    simpl; try tauto; try (intros ? ?; subst; assumption).
  intros (HL & H0 & H1) (HLL & H0' & H1'); split; [| split].
  - intros r; eapply IH; [apply HL | apply HLL].
  - eapply rtyped_rteq; [eapply rtyped_req; [exact HP | exact H0 | exact H0'] | apply HLL].
  - eapply rtyped_rteq; [eapply rtyped_req; [exact HP | exact H1 | exact H1'] | apply HLL].
Qed.

Lemma closed_rwf0 : closed rwf0.
Proof. intros A B H E; eapply rwf_rteq; [intros ? ? [] | exact H | exact E]. Qed.

(** Reflection: a neutral read at a well-formed type is well typed. *)
Lemma rreflect_typed u P A e : ne e -> rwf_ u P A -> rtyped_ P A (rreflect A e).
Proof.
  revert e; induction A as [| L IH e0 e1 | |]; intros e He; simpl; try tauto.
  - intros _; right; right; exact He.
  - intros (HL & H0 & H1); split; [| split]; try apply req_refl.
    intros [| | j]; auto using ne_papp.
Qed.

Lemma rtyped_path P A a : rtyped_ P A a -> (exists L e0 e1, A = RTPath L e0 e1) ->
  exists f, a = RPath f.
Proof. intros H (L & e0 & e1 & ->); destruct a; simpl in H; [tauto | eauto | tauto]. Qed.

(** * Small types *)

(** At a small type, what a code may be does not matter. *)
Lemma rtyped_small Q P P' A a : rwf_ False Q A -> rtyped_ P A a -> rtyped_ P' A a.
Proof.
  revert a; induction A as [| L IH e0 e1 | |]; intros [x | f | B]; simpl; try tauto.
  intros (HL & _) (H0 & H1 & H); split; [| split]; auto.
Qed.

Lemma rwf0_rwf A : rwf0 A -> rwf A.
Proof.
  unfold rwf0, rwf.
  induction A as [| L IH e0 e1 | |]; simpl; try tauto.
  intros (HL & H0 & H1); split; [| split].
  - intros r; apply IH, HL.
  - exact (rtyped_small _ _ rwf0 _ _ (HL d0) H0).
  - exact (rtyped_small _ _ rwf0 _ _ (HL d1) H1).
Qed.

(** A well-typed reading of the universe decodes to a small type. *)
Lemma rtyped_U_decode a : rtyped RTU a -> rwf0 (decode a).
Proof. unfold rtyped; destruct a; simpl; intros H; [exact H | destruct H | exact H]. Qed.

(** * Well-typed values *)

Definition typed (T : tval) (v : val) : Prop := forall sigma, rtyped (T sigma) (v sigma).

Definition wf (T : tval) : Prop := forall sigma, rwf (T sigma).

(** An environment fits [Γ] when its values read pointwise equal
    stages alike, read alike along renamings (so that readback's fuel
    suffices, ReadbackNormal.v), and each is well typed at its
    variable's type. *)
Definition good (Gamma : list ty) (rho : nat -> val) (delta : stage) : Prop :=
  erel rho rho /\ eren dvar rho rho /\
  forall n A, in_ctx Gamma n A -> typed (evalty A rho delta) (rho n).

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

(** * Environments under a binder of a dimension *)

Lemma good_dshift Gamma rho delta sigma r :
  good Gamma rho delta -> good (dshift_ctx Gamma) (venv sigma rho) (dscons r (dcomp sigma delta)).
Proof.
  intros (He & Hr & Hg); split; [apply erel_venv; auto using seq_refl |].
  split; [apply eren_venv with dvar; [exact Hr | apply seq_sym, seq_ren_id] |].
  intros n B HB k; destruct (in_ctx_dshift_inv _ _ _ HB) as (A & HA & ->).
  eapply rtyped_rteq; [apply (Hg _ _ HA (dcomp k sigma)) |].
  eapply rteq_trans; [apply (evalty_nat A rho delta sigma He), seq_refl |].
  apply rteq_sym; eapply rteq_trans; [apply (evalty_dsubst A _ _ _ (erel_venv _ _ _ _ He
    (seq_refl _))), seq_refl |].
  apply evalty_ext; [apply erel_venv; auto using seq_refl | apply dshift_seq | apply seq_refl].
Qed.
