(** The relations of C3's completeness model (NbePer.v) are
    extensional and Kripke: at regular environments, [cper] and [cteq]
    respect environments and computations equal pointwise and stages
    equal pointwise. Readings equal pointwise are similar with the
    identity renaming and substitution, so both laws are the invariance
    under similarity of NbeSim.v. Closure under shifting by a stage is
    in NbePerShift.v.

    Source: Written here, following C2's NbePerExt.v (CartesianGlue),
    with the circle's stuck composition among the readings, and through
    it C1c's NbePerExt.v (CartesianPiSigma), with the readings of Glue
    types. C1c's file
    follows Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46), whose PERs are on values that are syntax, so
    need no such laws; here values are functions of stages, which
    compose only up to pointwise equality, so the Kripke closure of the
    relations goes through extensionality, derived from NbeSim.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSim, CartesianCircle.SyntaxLaws,
    CartesianCircle.ContextLaws.

    License: MIT. *)

From Loquat.CartesianCircle Require Import SyntaxLaws ContextLaws.
From Loquat.CartesianCircle Require Export NbeSim.

(** * Pointwise equality is a similarity *)

(** Readings equal pointwise are similar by the identity renaming and
    substitution. *)
Lemma req_rsim a b : req a b -> rsim a b.
Proof.
  revert b; induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' a t IHt u IHu |];
    intros b H.
  - exact (req_nf_inv _ _ H).
  - destruct (req_ne_inv _ _ _ _ _ H) as (rho' & delta' & -> & Hr & Hd).
    split; [reflexivity |]; exists (fun n => n), dvar; split; [| split].
    + now rewrite ty_dsubst_id, ty_ren_id.
    + intros i; rewrite (dcomp_id_r delta i); apply Hd.
    + intros k sigma; apply IH, Hr.
  - destruct (req_lam_inv _ _ _ _ H) as (rho' & delta' & -> & Hr & Hd).
    exists (fun n => n), dvar; split; [| split].
    + rewrite tm_dsubst_id, (tm_ren_ext t (up_ren (fun n => n)) (fun n => n)), tm_ren_id;
        [reflexivity | intros [|n]; reflexivity].
    + intros i; rewrite (dcomp_id_r delta i); apply Hd.
    + intros k sigma; apply IH, Hr.
  - destruct (req_pair_inv _ _ _ H) as (b1 & b2 & -> & H1 & H2).
    split; [apply IH1, H1 | apply IH2, H2].
  - destruct (req_path_inv _ _ H) as (g & -> & Hg); intros r; apply IH, Hg.
  - destruct (req_glue_inv _ _ H) as (c & -> & Hc); apply IH, Hc.
  - destruct (req_hcom_inv _ _ _ _ _ _ H) as (t' & u' & -> & Ht & Hu).
    repeat split; intros sigma; [apply IHt, Ht | apply IHu, Hu].
  - exact (req_bot_inv _ H).
Qed.

Lemma comp_eq_csim c d : comp_eq c d -> csim c d.
Proof. intros H m sigma; apply req_rsim, H. Qed.

Lemma ceenv_cclo_sim A rho delta rho' delta' :
  ceenv rho rho' -> seq delta delta' -> cclo_sim A rho delta A rho' delta'.
Proof.
  intros Hr Hd m; exists (fun n => n), dvar; split; [| split].
  - now rewrite ty_dsubst_id, ty_ren_id.
  - intros i; rewrite (dcomp_id_r delta i); apply Hd.
  - intros k sigma; apply req_rsim, Hr.
Qed.

(** * Extensionality *)

Definition cper_ext_at (A : ty) : Prop := forall rho rho' delta delta' c c' d d',
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  comp_eq c d -> comp_eq c' d' -> creg d -> creg d' ->
  cper A rho delta c c' -> cper A rho' delta' d d'.

Definition cteq_ext_at (A : ty) : Prop :=
  forall A' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2',
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  ceenv rho1 rho1' -> seq delta1 delta1' -> ceenv rho2 rho2' -> seq delta2 delta2' ->
  cteq A rho1 delta1 A' rho2 delta2 -> cteq A rho1' delta1' A' rho2' delta2'.

Theorem cper_cteq_ext A : cper_ext_at A /\ cteq_ext_at A.
Proof.
  destruct (cper_cteq_sim A) as (P & T); split.
  - intros rho rho' delta delta' c c' d d' Gr Gr' Hr Hd Hc Hc' Rd Rd' H.
    destruct (cper_reg _ _ _ _ _ H) as (Rc & Rc').
    exact (proj1 (P _ _ _ _ _ _ _ _ _ Gr Gr' (ceenv_cclo_sim _ _ _ _ _ Hr Hd) Rc Rc' Rd Rd'
      (comp_eq_csim _ _ Hc) (comp_eq_csim _ _ Hc')) H).
  - intros A' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2' G1 G1' G2 G2' E1 S1 E2 S2 H.
    exact (proj1 (T _ _ _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' (ceenv_cclo_sim _ _ _ _ _ E1 S1)
      (ceenv_cclo_sim _ _ _ _ _ E2 S2)) H).
Qed.

Corollary cper_ext A : cper_ext_at A.
Proof. apply cper_cteq_ext. Qed.

Corollary cteq_ext A : cteq_ext_at A.
Proof. apply cper_cteq_ext. Qed.
