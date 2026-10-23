(** Laws of C4-SNe's domain: equality of readings is an equivalence,
    the operations on readings, the fuel and readback respect it, and
    values that read equal stages alike.

    Source: Written here, following CartesianPaths.ReadingLaws and
    CartesianPaths.StageLaws (C1b), for the domain of Domain.v, whose
    readings of terms and of types are mutually inductive, so the laws
    are proved by its mutual induction; readback is by fuel, so its
    laws are by induction on the fuel.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.Domain, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export Domain.
Import ListNotations.

Scheme rd_mut := Induction for rd Sort Prop
  with rty_mut := Induction for rty Sort Prop.
Combined Scheme rd_rty_mut from rd_mut, rty_mut.

(** * Equality of readings *)

Lemma req_refl_all : (forall a, req a a) /\ (forall A, rteq A A).
Proof. apply rd_rty_mut; simpl; auto. Qed.

Lemma req_refl a : req a a.
Proof. apply req_refl_all. Qed.

Lemma rteq_refl A : rteq A A.
Proof. apply req_refl_all. Qed.

Lemma req_sym_all :
  (forall a b, req a b -> req b a) /\ (forall A B, rteq A B -> rteq B A).
Proof. apply rd_rty_mut; intros; destruct b || destruct B; simpl in *; intuition. Qed.

Lemma req_sym a b : req a b -> req b a.
Proof. apply req_sym_all. Qed.

Lemma rteq_sym A B : rteq A B -> rteq B A.
Proof. apply req_sym_all. Qed.

Lemma req_trans_all :
  (forall a b c, req a b -> req b c -> req a c) /\
  (forall A B C, rteq A B -> rteq B C -> rteq A C).
Proof.
  apply rd_rty_mut; intros; destruct b, c || destruct B, C; simpl in *;
    try contradiction; intuition (congruence || eauto).
Qed.

Lemma req_trans a b c : req a b -> req b c -> req a c.
Proof. apply req_trans_all. Qed.

Lemma rteq_trans A B C : rteq A B -> rteq B C -> rteq A C.
Proof. apply req_trans_all. Qed.

(** * The operations on readings *)

Lemma decode_req a b : req a b -> rteq (decode a) (decode b).
Proof. destruct a, b; simpl; intros; try contradiction; auto. Qed.

Lemma rapp_req a b r : req a b -> req (rapp a r) (rapp b r).
Proof. destruct a, b; simpl; intros; try contradiction; congruence || auto. Qed.

Lemma rline_rteq A B r : rteq A B -> rteq (rline A r) (rline B r).
Proof. destruct A, B; simpl; intuition. Qed.

Lemma rend0_rteq A B : rteq A B -> req (rend0 A) (rend0 B).
Proof. destruct A, B; simpl; intuition. Qed.

Lemma rend1_rteq A B : rteq A B -> req (rend1 A) (rend1 B).
Proof. destruct A, B; simpl; intuition. Qed.

Lemma rnf_req a b : req a b -> rnf a = rnf b.
Proof. destruct a, b; simpl; intros; try contradiction; auto. Qed.

Lemma rreflect_rteq A B e : rteq A B -> req (rreflect A e) (rreflect B e).
Proof.
  revert B e; induction A as [| L IH a0 a1 | |]; intros [| L' a0' a1' | |] e;
    simpl; try contradiction; auto.
  intros (HL & H0 & H1) [| | j]; auto.
Qed.

Lemma rif_req b b' a1 a1' a2 a2' n n' :
  req b b' -> req a1 a1' -> req a2 a2' -> (forall e, req (n e) (n' e)) ->
  req (rif b a1 a2 n) (rif b' a1' a2' n').
Proof.
  destruct b, b'; simpl; intros; try contradiction; subst; try reflexivity.
  destruct t0; auto.
Qed.

(** [rif] on a normal form: a branch, or the neutral case. *)
Lemma rif_cases c a1 a2 neu :
  (c = ttrue /\ rif (RNf c) a1 a2 neu = a1) \/ (c = tfalse /\ rif (RNf c) a1 a2 neu = a2) \/
  rif (RNf c) a1 a2 neu = neu c.
Proof. destruct c; simpl; auto. Qed.

(** * The fuel *)

Lemma depth_req_all :
  (forall a b, req a b -> vdepth a = vdepth b) /\
  (forall A B, rteq A B -> rdepth A = rdepth B).
Proof.
  apply rd_rty_mut;
    [intros t [] H | intros f IH [] H | intros A IH [] H | intros [] H
    | intros L IH e0 IH0 e1 IH1 [] H | intros [] H | intros e [] H];
    simpl in *; try contradiction; auto.
  destruct H as (HL & H0 & H1).
  rewrite (IH (dvar 0) _ (HL _)), (IH d0 _ (HL _)), (IH d1 _ (HL _)),
    (IH0 _ H0), (IH1 _ H1); reflexivity.
Qed.

Lemma vdepth_req a b : req a b -> vdepth a = vdepth b.
Proof. apply depth_req_all. Qed.

Lemma rdepth_rteq A B : rteq A B -> rdepth A = rdepth B.
Proof. apply depth_req_all. Qed.

(** * Readback respects equality *)

Lemma readback_ext_all n :
  (forall T T' v w, (forall sigma, rteq (T sigma) (T' sigma)) ->
     (forall sigma, req (v sigma) (w sigma)) ->
     readback n T v = readback n T' w) /\
  (forall T T', (forall sigma, rteq (T sigma) (T' sigma)) ->
     readback_code n T = readback_code n T').
Proof.
  induction n as [| n IH]; [split; reflexivity |]; split.
  - intros T T' v w HT Hv; simpl.
    generalize (HT dvar); destruct (T dvar), (T' dvar); simpl; intros H;
      try contradiction; try (apply rnf_req, Hv).
    + f_equal; apply IH; intros sigma; [apply rline_rteq, HT | apply rapp_req, Hv].
    + apply IH; intros sigma; apply decode_req, Hv.
  - intros T T' HT; simpl.
    generalize (HT dvar); destruct (T dvar), (T' dvar); simpl; intros H;
      try contradiction; auto.
    f_equal; [apply IH | apply IH ..]; intros sigma;
      first [apply rline_rteq, HT | apply rend0_rteq, HT | apply rend1_rteq, HT].
Qed.

Lemma readback_ext n T T' v w :
  (forall sigma, rteq (T sigma) (T' sigma)) -> (forall sigma, req (v sigma) (w sigma)) ->
  readback n T v = readback n T' w.
Proof. apply readback_ext_all. Qed.

Lemma readback_ty_ext n T T' :
  (forall sigma, rteq (T sigma) (T' sigma)) -> readback_ty n T = readback_ty n T'.
Proof.
  revert T T'; induction n as [| n IH]; intros T T' HT; simpl; [reflexivity |].
  generalize (HT dvar); destruct (T dvar), (T' dvar); simpl; intros H;
    try contradiction; try (subst; reflexivity).
  f_equal; [apply IH | apply readback_ext ..]; intros sigma;
    first [apply rline_rteq, HT | apply rend0_rteq, HT | apply rend1_rteq, HT].
Qed.

(** * Values at equal stages *)

(** [v] and [w] agree on equal stages; [vrel v v] says that [v] reads
    pointwise equal stages alike. *)
Definition vrel (v w : val) : Prop :=
  forall sigma sigma', seq sigma sigma' -> req (v sigma) (w sigma').
Definition trel (T T' : tval) : Prop :=
  forall sigma sigma', seq sigma sigma' -> rteq (T sigma) (T' sigma').
Definition erel (rho rho' : nat -> val) : Prop := forall n, vrel (rho n) (rho' n).

Lemma vrel_sym v w : vrel v w -> vrel w v.
Proof. intros H s s' Hs; apply req_sym, H, seq_sym, Hs. Qed.

Lemma vrel_trans u v w : vrel u v -> vrel v w -> vrel u w.
Proof. intros H1 H2 s s' Hs; eapply req_trans; [apply H1, Hs | apply H2, seq_refl]. Qed.

Lemma trel_sym T T' : trel T T' -> trel T' T.
Proof. intros H s s' Hs; apply rteq_sym, H, seq_sym, Hs. Qed.

Lemma trel_trans T T' T'' : trel T T' -> trel T' T'' -> trel T T''.
Proof. intros H1 H2 s s' Hs; eapply rteq_trans; [apply H1, Hs | apply H2, seq_refl]. Qed.

Lemma vrel_shift v w sigma sigma' :
  vrel v w -> seq sigma sigma' -> vrel (vshift sigma v) (vshift sigma' w).
Proof. intros H Hs k k' Hk; apply H, dcomp_seq; auto. Qed.

Lemma trel_shift T T' sigma sigma' :
  trel T T' -> seq sigma sigma' -> trel (tshift sigma T) (tshift sigma' T').
Proof. intros H Hs k k' Hk; apply H, dcomp_seq; auto. Qed.

Lemma vshift_comp v sigma tau :
  vrel v v -> vrel (vshift (dcomp sigma tau) v) (vshift sigma (vshift tau v)).
Proof.
  intros H k k' Hk; apply H; intros n.
  rewrite (dcomp_assoc k' sigma tau n); apply dcomp_seq; auto using seq_refl.
Qed.

Lemma tshift_comp T sigma tau :
  trel T T -> trel (tshift (dcomp sigma tau) T) (tshift sigma (tshift tau T)).
Proof.
  intros H k k' Hk; apply H; intros n.
  rewrite (dcomp_assoc k' sigma tau n); apply dcomp_seq; auto using seq_refl.
Qed.

Lemma erel_venv rho rho' sigma sigma' :
  erel rho rho' -> seq sigma sigma' -> erel (venv sigma rho) (venv sigma' rho').
Proof. intros H Hs n; now apply vrel_shift. Qed.

Lemma erel_venv_comp rho sigma sigma' tau :
  erel rho rho -> seq sigma sigma' ->
  erel (venv (dcomp sigma tau) rho) (venv sigma' (venv tau rho)).
Proof.
  intros H Hs n; eapply vrel_trans; [apply vshift_comp, H |].
  apply vrel_shift; [apply vrel_shift; [apply H | apply seq_refl] | exact Hs].
Qed.

Lemma erel_econs v v' rho rho' :
  vrel v v' -> erel rho rho' -> erel (econs v rho) (econs v' rho').
Proof. intros H1 H2 [| n]; simpl; auto. Qed.

Lemma vrel_dummy : vrel vdummy vdummy.
Proof. intros s s' _; reflexivity. Qed.

(** * Readback and fuel at equal stages *)

Lemma readback_vrel n T T' v w sigma sigma' :
  trel T T' -> vrel v w -> seq sigma sigma' ->
  readback n (tshift sigma T) (vshift sigma v) = readback n (tshift sigma' T') (vshift sigma' w).
Proof.
  intros HT H Hs; apply readback_ext; intros k; [apply HT | apply H]; apply dcomp_seq;
    auto using seq_refl.
Qed.

Lemma readback_ty_trel n T T' sigma sigma' :
  trel T T' -> seq sigma sigma' ->
  readback_ty n (tshift sigma T) = readback_ty n (tshift sigma' T').
Proof.
  intros H Hs; apply readback_ty_ext; intros k; apply H, dcomp_seq; auto using seq_refl.
Qed.
