(** Equality of readings and of stages for the evaluation of C1b and
    C1b-SNe: readings compared pointwise form an equivalence that
    reflection, renaming, [if] and readback respect, renaming commutes
    with the lines and endpoints of readings of types, and stages
    compared pointwise form one that composition and shifting of values
    respect, with the laws of composition that evaluation under a
    binder of a dimension uses.

    Source: Written here, following the laws of C1b-SNe's domain, first
    written in CartesianPaths_SNe, extended with renaming. C1b-SNe uses
    this file.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Domain, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Domain.
Import ListNotations.

(** * Equality of readings *)

Lemma req_refl a : req a a.
Proof. induction a; simpl; auto. Qed.

Lemma req_sym a b : req a b -> req b a.
Proof. revert b; induction a; intros []; simpl; auto. Qed.

Lemma req_trans a b c : req a b -> req b c -> req a c.
Proof.
  revert b c; induction a; intros [] []; simpl; intros; try contradiction;
    [congruence | eauto].
Qed.

Lemma rteq_refl A : rteq A A.
Proof. induction A; simpl; auto using req_refl. Qed.

Lemma rteq_sym A B : rteq A B -> rteq B A.
Proof. revert B; induction A; intros []; simpl; intuition auto using req_sym. Qed.

Lemma rteq_trans A B C : rteq A B -> rteq B C -> rteq A C.
Proof.
  revert B C; induction A; intros [] []; simpl; intros; try contradiction; auto.
  intuition eauto using req_trans.
Qed.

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

Lemma rd_ren_req xi a b : req a b -> req (rd_ren xi a) (rd_ren xi b).
Proof. revert b; induction a; intros []; simpl; intros; try contradiction; [congruence | auto]. Qed.

Lemma rline_ren xi A r : rty_ren xi (rline A r) = rline (rty_ren xi A) r.
Proof. destruct A; reflexivity. Qed.

Lemma rend0_ren xi A : rd_ren xi (rend0 A) = rend0 (rty_ren xi A).
Proof. destruct A; reflexivity. Qed.

Lemma rend1_ren xi A : rd_ren xi (rend1 A) = rend1 (rty_ren xi A).
Proof. destruct A; reflexivity. Qed.

Lemma rreflect_rteq A B e : rteq A B -> req (rreflect A e) (rreflect B e).
Proof.
  revert B e; induction A as [| L IH a0 a1]; intros [| L' a0' a1'] e;
    simpl; try contradiction; auto.
  intros (HL & H0 & H1) [| | j]; auto.
Qed.

(** * [if] *)

Lemma rif_req b b' a1 a1' a2 a2' n n' :
  req b b' -> req a1 a1' -> req a2 a2' -> (forall e, req (n e) (n' e)) ->
  req (rif b a1 a2 n) (rif b' a1' a2' n').
Proof.
  destruct b, b'; simpl; intros; try contradiction; subst; [| reflexivity].
  destruct t0; auto.
Qed.

(** * Equality of stages *)

Definition seq (sigma tau : stage) : Prop := forall n, sigma n = tau n.

(** [v] and [w] agree on equal stages; [vrel v v] says that [v] reads
    pointwise equal stages alike. *)
Definition vrel (v w : val) : Prop :=
  forall sigma sigma', seq sigma sigma' -> req (v sigma) (w sigma').
Definition trel (T T' : tval) : Prop :=
  forall sigma sigma', seq sigma sigma' -> rteq (T sigma) (T' sigma').
Definition erel (rho rho' : nat -> val) : Prop := forall n, vrel (rho n) (rho' n).

Lemma seq_refl sigma : seq sigma sigma.
Proof. intros n; reflexivity. Qed.

Lemma seq_sym sigma tau : seq sigma tau -> seq tau sigma.
Proof. intros H n; auto. Qed.

Lemma dsubst_seq sigma tau r : seq sigma tau -> dsubst sigma r = dsubst tau r.
Proof. intros H; destruct r; simpl; auto. Qed.

Lemma csubst_seq sigma tau a : seq sigma tau -> csubst sigma a = csubst tau a.
Proof. intros H; exact (csubst_ext _ _ _ H). Qed.

Lemma dcomp_seq sigma sigma' tau tau' :
  seq sigma sigma' -> seq tau tau' -> seq (dcomp sigma tau) (dcomp sigma' tau').
Proof. intros H1 H2 n; unfold dcomp; rewrite H2; now apply dsubst_seq. Qed.

Lemma dcomp_assoc sigma tau delta :
  seq (dcomp (dcomp sigma tau) delta) (dcomp sigma (dcomp tau delta)).
Proof. intros n; unfold dcomp; now rewrite dsubst_comp. Qed.

Lemma dcomp_id_l sigma : seq (dcomp dvar sigma) sigma.
Proof. intros n; apply dsubst_id. Qed.

Lemma dcomp_id_r sigma : seq (dcomp sigma dvar) sigma.
Proof. intros n; reflexivity. Qed.

Lemma dscons_seq r sigma tau : seq sigma tau -> seq (dscons r sigma) (dscons r tau).
Proof. intros H [| n]; simpl; auto. Qed.

Lemma dup_seq sigma tau : seq sigma tau -> seq (dup sigma) (dup tau).
Proof. intros H; exact (dup_ext _ _ H). Qed.

Lemma dscons_dshift r sigma x : dsubst (dscons r sigma) (dsubst dshift x) = dsubst sigma x.
Proof. destruct x; reflexivity. Qed.

Lemma dsubst_dcomp sigma tau r : dsubst (dcomp sigma tau) r = dsubst sigma (dsubst tau r).
Proof. destruct r; reflexivity. Qed.

Lemma dcomp_assoc_seq sigma sigma' tau delta :
  seq sigma sigma' -> seq (dcomp (dcomp sigma tau) delta) (dcomp sigma' (dcomp tau delta)).
Proof.
  intros Hs n; unfold dcomp at 1 3 4; rewrite dsubst_dcomp; apply dsubst_seq, Hs.
Qed.

Lemma dcomp_dup_seq r sigma sigma' delta tau :
  seq sigma sigma' ->
  seq (dcomp (dscons r (dcomp sigma delta)) (dup tau))
    (dscons r (dcomp sigma' (dcomp delta tau))).
Proof.
  intros Hs [| n]; [reflexivity |]; unfold dcomp, dup; simpl.
  rewrite dscons_dshift; fold (dcomp sigma delta); rewrite dsubst_dcomp.
  apply dsubst_seq, Hs.
Qed.

Lemma dsubst1_seq r sigma delta :
  seq (dcomp sigma (dcomp delta (dscons r dvar)))
    (dscons (dsubst sigma (dsubst delta r)) (dcomp sigma delta)).
Proof. intros [| n]; reflexivity. Qed.

Lemma dshift_seq r D : seq (dcomp (dscons r D) dshift) D.
Proof. intros n; reflexivity. Qed.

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

Lemma vrel_ren xi v w : vrel v w -> vrel (vren xi v) (vren xi w).
Proof. intros H s s' Hs; apply rd_ren_req, H, Hs. Qed.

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

Lemma vrel_var0 : vrel vvar0 vvar0.
Proof. intros s s' _; reflexivity. Qed.

(** * Readback respects equality *)

Lemma readback_ext s v w :
  (forall sigma, req (v sigma) (w sigma)) -> readback s v = readback s w.
Proof.
  revert v w; induction s as [| s IH]; intros v w H; simpl.
  - apply rnf_req, H.
  - f_equal; apply IH; intros sigma; apply rapp_req, H.
Qed.

Lemma readback_ty_ext s T T' :
  (forall sigma, rteq (T sigma) (T' sigma)) -> readback_ty s T = readback_ty s T'.
Proof.
  revert T T'; induction s as [| s IH]; intros T T' H; simpl; [reflexivity |].
  f_equal; [apply IH; intros sigma; apply rline_rteq, H | apply readback_ext ..];
    intros sigma; [apply rend0_rteq | apply rend1_rteq]; apply H.
Qed.

Lemma readback_vrel s v w sigma sigma' :
  vrel v w -> seq sigma sigma' ->
  readback s (vshift sigma v) = readback s (vshift sigma' w).
Proof. intros H Hs; apply readback_ext; intros k; apply H, dcomp_seq; auto using seq_refl. Qed.

Lemma readback_ty_trel s T T' sigma sigma' :
  trel T T' -> seq sigma sigma' ->
  readback_ty s (tshift sigma T) = readback_ty s (tshift sigma' T').
Proof.
  intros H Hs; apply readback_ty_ext; intros k; apply H, dcomp_seq; auto using seq_refl.
Qed.
