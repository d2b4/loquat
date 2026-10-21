(** Naturality of Kan composition in C1b's model (NbeModel.v,
    NbeNatural.v): a composition read at a stage refines to its
    reading at any later stage, when its line of types, its tube and
    its base are natural, from the naturality of [vcom] on readings
    (VcomNatural.v) and the laws of evaluation at later stages.

    Source: Written here, extending NbeCom.v and VcomNatural.v; no
    source.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeCom, CartesianPaths.VcomNatural,
    CartesianPaths.Fundamental, CartesianInterval.Decision.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Export NbeCom VcomNatural.
From Loquat.CartesianPaths Require Import Fundamental.

(** * The line and the tube at a later stage *)

Lemma com_env_shift rho sigma k :
  erel rho rho ->
  erel (venv (dup k) (venv dshift (venv sigma rho)))
    (venv dshift (venv (dcomp k sigma) rho)).
Proof.
  intros H n m m' Hm; unfold venv, vshift; apply H; intros i; unfold dcomp.
  rewrite dsubst_comp; apply dsubst_seq; intros j; cbn; destruct (k j); cbn; auto.
Qed.

Lemma com_stage_shift k D : seq (dcomp (dup k) (dup D)) (dup (dcomp k D)).
Proof. intros n; unfold dcomp at 1; now rewrite dup_comp. Qed.

(** Read at a later stage [k], the line and the tube of a composition
    read at [σ] are those read at [k ∘ σ]. *)
Lemma com_line_shift A rho delta sigma k :
  erel rho rho ->
  trel (tshift (dup k) (evalty A (venv dshift (venv sigma rho)) (dup (dcomp sigma delta))))
    (evalty A (venv dshift (venv (dcomp k sigma) rho)) (dup (dcomp (dcomp k sigma) delta))).
Proof.
  intros He.
  assert (He' : erel (venv dshift (venv sigma rho)) (venv dshift (venv sigma rho)))
    by (apply erel_venv; [apply erel_venv |]; auto using seq_refl).
  eapply trel_trans; [apply evalty_nat, He' |].
  apply evalty_ext; [apply com_env_shift, He |].
  intros n; rewrite com_stage_shift; apply dup_seq, seq_sym, dcomp_assoc.
Qed.

Lemma com_tube_shift t rho delta sigma k :
  erel rho rho ->
  vrel (vshift (dup k) (eval t (venv dshift (venv sigma rho)) (dup (dcomp sigma delta))))
    (eval t (venv dshift (venv (dcomp k sigma) rho)) (dup (dcomp (dcomp k sigma) delta))).
Proof.
  intros He.
  assert (He' : erel (venv dshift (venv sigma rho)) (venv dshift (venv sigma rho)))
    by (apply erel_venv; [apply erel_venv |]; auto using seq_refl).
  eapply vrel_trans; [apply eval_nat, He' |].
  apply eval_ext; [apply com_env_shift, He |].
  intros n; rewrite com_stage_shift; apply dup_seq, seq_sym, dcomp_assoc.
Qed.

(** At a later stage [k] and a direction [x], the line and the tube
    read at [σ] are their readings at [x] and the stage [k ∘ σ]. *)
Lemma com_line_at A rho delta sigma k x :
  erel rho rho ->
  rteq (evalty A (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) (dscons x k))
    (evalty A (venv (dcomp k sigma) rho) (dscons x (dcomp (dcomp k sigma) delta)) dvar).
Proof.
  intros He.
  assert (He' : erel (venv dshift (venv sigma rho)) (venv dshift (venv sigma rho)))
    by (apply erel_venv; [apply erel_venv |]; auto using seq_refl).
  eapply rteq_trans; [apply (evalty_ext A _ _ _ _ He' (seq_refl _)), seq_sym, com_stage_seq |].
  eapply rteq_trans; [apply (com_line_shift A rho delta sigma k He), seq_refl |].
  apply evalty_com_stage, He.
Qed.

Lemma com_tube_at t rho delta sigma k x :
  erel rho rho ->
  req (eval t (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) (dscons x k))
    (eval t (venv (dcomp k sigma) rho) (dscons x (dcomp (dcomp k sigma) delta)) dvar).
Proof.
  intros He.
  assert (He' : erel (venv dshift (venv sigma rho)) (venv dshift (venv sigma rho)))
    by (apply erel_venv; [apply erel_venv |]; auto using seq_refl).
  eapply req_trans; [apply (eval_ext t _ _ _ _ He' (seq_refl _)), seq_sym, com_stage_seq |].
  eapply req_trans; [apply (com_tube_shift t rho delta sigma k He), seq_refl |].
  apply eval_com_stage, He.
Qed.

(** * Naturality of composition *)

(** The naturality of the premises of C1b's rule for [com], read in
    the model: its line, its tube where the cofibration holds, and its
    base. *)
Definition com_natural phi delta A r a t b rho : Prop :=
  (forall sigma, sat (dcomp sigma delta) phi ->
     tnatural (cshift_ctx phi) (dup (dcomp sigma delta)) (shape_of A)
       (evalty A (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)))) /\
  (forall sigma, sat (dcomp sigma delta) phi ->
     natural (cshift a :: cshift_ctx phi) (dup (dcomp sigma delta)) (shape_of A)
       (eval t (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)))) /\
  natural phi delta (shape_of (ty_dsubst1 r A)) (eval b rho delta).

Lemma nat_com phi delta A r r' a t b rho :
  erel rho rho -> com_premises phi delta A r a t b rho ->
  com_natural phi delta A r a t b rho ->
  natural phi delta (shape_of (ty_dsubst1 r' A)) (eval (com A r r' a t b) rho delta).
Proof.
  intros He (HA & Ht & Hb & Htb) (HAn & Htn & Hbn) sigma tau Hs.
  rewrite (shape_of_dsubst _ A : shape_of (ty_dsubst1 r' A) = _).
  rewrite (shape_of_dsubst _ A : shape_of (ty_dsubst1 r A) = _) in Hb, Hbn.
  assert (Hphi : forall k, sat (dcomp k (dup (dcomp sigma delta))) (cshift_ctx phi))
    by (intros k; exact (sat_comp _ k _ (sat_up _ _ Hs))).
  assert (Ec : forall k, csubst (dcomp (dcomp k sigma) delta) a =
                 csubst k (csubst (dcomp sigma delta) a))
    by (intros k; rewrite csubst_comp; apply csubst_seq, dcomp_assoc).
  simpl. rewrite !dsubst_dcomp, Ec.
  eapply rnat_req; [apply vcom_nat | apply req_refl | apply vcom_rel].
  - apply evalty_ext; [apply erel_venv; [apply erel_venv |] |]; auto using seq_refl.
  - apply eval_ext; [apply erel_venv; [apply erel_venv |] |]; auto using seq_refl.
  - apply vrel_shift; [apply eval_ext |]; auto using seq_refl.
  - intros k; exact (HA sigma Hs k (Hphi k)).
  - intros k k'; exact (HAn sigma Hs k k' (Hphi k)).
  - intros k Hd; apply (Ht sigma Hs k). apply sat_cons; [apply Hphi |].
    rewrite <- csubst_up_shift, csubst_comp in Hd. exact (decide_sound _ _ Hd).
  - intros k k' Hd; apply (Htn sigma Hs k k'). apply sat_cons; [apply Hphi |].
    rewrite <- csubst_up_shift, csubst_comp in Hd. exact (decide_sound _ _ Hd).
  - intros k; unfold vshift.
    eapply rtyped_rteq; [exact (Hb _ (sat_refine _ _ _ k Hs)) |].
    eapply rteq_trans; [apply evalty_dsubst1, He |].
    rewrite (dsubst_dcomp k sigma). apply rteq_sym, com_line_at, He.
  - intros k k'; unfold vshift.
    eapply rnat_req; [exact (Hbn _ k' (sat_refine _ _ _ k Hs)) | apply req_refl |].
    apply (eval_ext b _ _ _ _ He (seq_refl _)), seq_sym, dcomp_assoc.
  - intros k Hd; unfold vshift.
    assert (Hk : sat (dcomp (dcomp k sigma) delta) (a :: phi)).
    { apply sat_cons; [apply sat_refine, Hs |]. rewrite Ec. exact (decide_sound _ _ Hd). }
    eapply req_trans; [| apply Htb, Hk].
    eapply req_trans; [apply com_tube_at, He |].
    rewrite <- (dsubst_dcomp k sigma). apply req_sym, eval_dsubst1, He.
  - apply com_line_shift, He.
  - apply com_tube_shift, He.
  - apply vrel_sym, vshift_comp, eval_ext; auto using seq_refl.
Qed.
