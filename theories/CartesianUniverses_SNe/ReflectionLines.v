(** Lines and stages for reflection in C4-SNe (Reflection.v): the
    line of a path type at a dimension, read at the identity; the stage
    of a line at a later stage; and the predicate's stage or a reflected
    neutral at one stage ([ne1]), carried from a path to its line at a
    dimension. At [0] and [1], the line of a neutral path reads as the
    endpoint of its type, by the model's typing of its value.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4d1a) of the experiment "Injectivity
    under a cubical universe" (docs/system-map.md, "Experiments").

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.ComputabilityLaws,
    CartesianUniverses_SNe.Model, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export ComputabilityLaws Model.
Import ListNotations.

(** * Lines and stages *)

Lemma trel_tline T : trel T T -> trel (tline T) (tline T).
Proof.
  intros H s s' Hs; unfold tline; rewrite (Hs 0).
  apply rline_rteq, H, dcomp_seq; [exact Hs | apply seq_refl].
Qed.

Lemma vrel_vline v : vrel v v -> vrel (vline v) (vline v).
Proof.
  intros H s s' Hs; unfold vline; rewrite (Hs 0).
  apply rapp_req, H, dcomp_seq; [exact Hs | apply seq_refl].
Qed.

Lemma typed_shift T v rho : typed T v -> typed (tshift rho T) (vshift rho v).
Proof. intros H s; apply H. Qed.

(** The lines of a path read as a path type at every stage are well
    typed. *)
Lemma typed_tline T v :
  typed T v -> (forall s, rhd (T s) = 2) -> typed (tline T) (vline v).
Proof.
  intros H Hp s; unfold tline, vline.
  specialize (H (dcomp s dshift)); specialize (Hp (dcomp s dshift)).
  destruct (T (dcomp s dshift)); try discriminate Hp.
  destruct (v (dcomp s dshift)); cbn in H |- *; try contradiction; apply H.
Qed.

(** A stable reading with a path type at the identity has one at every
    stage. *)
Lemma stable_path T : stable T -> rhd (T dvar) = 2 -> forall s, rhd (T s) = 2.
Proof. intros H E s; destruct (H s) as [E' | E']; congruence. Qed.

(** The line of a path at a dimension [r], as a reading at the
    identity. *)
Definition tinst (r : dim) (T : tval) : tval := tshift (dscons r dvar) (tline T).
Definition vinst (r : dim) (v : val) : val := vshift (dscons r dvar) (vline v).

Lemma seq_inst r s : seq (dcomp (dcomp s (dscons r dvar)) dshift) s.
Proof. intros n; reflexivity. Qed.

Lemma tinst_at r T s : trel T T -> rteq (tinst r T s) (rline (T s) (dsubst s r)).
Proof. intros H; unfold tinst, tshift, tline; apply rline_rteq, H, seq_inst. Qed.

Lemma vinst_at r v s : vrel v v -> req (vinst r v s) (rapp (v s) (dsubst s r)).
Proof. intros H; unfold vinst, vshift, vline; apply rapp_req, H, seq_inst. Qed.

(** The line of a reading at stage [ρ], at stage [σ], is the line at
    [σ 0] of the reading at the stage [τ] that [σ] gives the others. *)
Definition tau (sigma rho : stage) : stage := dcomp (dcomp sigma dshift) rho.

Lemma seq_tau s sigma rho :
  seq (dcomp (dcomp (dcomp s sigma) dshift) rho) (dcomp s (tau sigma rho)).
Proof.
  intros n; unfold tau, dcomp; rewrite dsubst_comp; apply dsubst_ext; intros m; reflexivity.
Qed.

Lemma tline_stage T rho sigma :
  trel T T -> tsim (tshift sigma (tline (tshift rho T))) (tinst (sigma 0) (tshift (tau sigma rho) T)).
Proof.
  intros H s; eapply rteq_trans; [| apply rteq_sym, tinst_at, trel_shift; [exact H | apply seq_refl]].
  unfold tshift, tline; apply rline_rteq, H, seq_tau.
Qed.

Lemma vline_stage v rho sigma :
  vrel v v -> vsim (vshift sigma (vline (vshift rho v))) (vinst (sigma 0) (vshift (tau sigma rho) v)).
Proof.
  intros H s; eapply req_trans; [| apply req_sym, vinst_at, vrel_shift; [exact H | apply seq_refl]].
  unfold vshift, vline; apply rapp_req, H, seq_tau.
Qed.

(** * One stage *)

Lemma comp1_conv n T v Gamma A B u :
  comp1 (comp n) (compty n) T v Gamma A u -> ty_eq Gamma A B ->
  comp1 (comp n) (compty n) T v Gamma B u.
Proof.
  intros [Hu Hm] E; split; [exact (T_conv _ _ _ _ Hu E) |].
  destruct (nty T); try exact (E_conv _ _ _ _ _ Hm E); try exact Hm.
  destruct Hm as [Hm Hd]; split; [exact (E_conv _ _ _ _ _ Hm E) | exact Hd].
Qed.

(** At one stage, the predicate holds, or the value reflects a neutral
    equal to the term. *)
Definition ne1 n T v Gamma A e : Prop :=
  comp1 (comp n) (compty n) T v Gamma A e \/
  (has_ty Gamma e A /\
   exists e', tm_eq Gamma e e' A /\ req (v dvar) (rreflect (T dvar) e')).

Lemma ne1_ext n T T' v v' Gamma A e :
  tsim T T' -> vsim v v' -> ne1 n T v Gamma A e -> ne1 n T' v' Gamma A e.
Proof.
  intros HT Hv [H | (Ht & e' & He & Hr)]; [left | right].
  - revert H; apply comp1_ext; [apply comp_ext | apply compty_ext | exact HT | exact Hv].
  - split; [exact Ht |]; exists e'; split; [exact He |].
    eapply req_trans; [apply req_sym, Hv |]; eapply req_trans; [exact Hr |].
    apply rreflect_rteq, HT.
Qed.

Lemma ne1_conv n T v Gamma A B e :
  ne1 n T v Gamma A e -> ty_eq Gamma A B -> ne1 n T v Gamma B e.
Proof.
  intros [H | (Ht & e' & He & Hr)] E; [left; exact (comp1_conv _ _ _ _ _ _ _ H E) | right].
  split; [exact (T_conv _ _ _ _ Ht E) |]; exists e'; split; [exact (E_conv _ _ _ _ _ He E) | exact Hr].
Qed.

(** * The line of a path at a dimension *)

Lemma typed_end0 T v s : typed T v -> rhd (T s) = 2 -> req (rend0 (T s)) (rapp (v s) d0).
Proof.
  intros H E; specialize (H s); destruct (T s); try discriminate E.
  destruct (v s); cbn in H |- *; try contradiction; apply req_sym, H.
Qed.

Lemma typed_end1 T v s : typed T v -> rhd (T s) = 2 -> req (rend1 (T s)) (rapp (v s) d1).
Proof.
  intros H E; specialize (H s); destruct (T s); try discriminate E.
  destruct (v s); cbn in H |- *; try contradiction; apply req_sym, H.
Qed.

Lemma tinst_end r T : trel T T -> r = d0 \/ r = d1 -> tsim (tinst r T) (tend r T).
Proof. intros H Hr s; eapply rteq_trans; [apply tinst_at, H |]; destruct Hr as [-> | ->]; apply rteq_refl. Qed.

(** Where the term is computable, its line at [r] is, and where it
    reflects a neutral, its line at a variable reflects the neutral's
    application; at [0] and [1], its line reads as the type's endpoint,
    which is computable. *)
Lemma ne1_line n X w Delta C t B b0 b1 r :
  trel X X -> vrel w w -> typed X w ->
  compty1 (comp (S n)) (compty (S n)) X Delta C -> nty X = TPath B b0 b1 ->
  ne1 (S n) X w Delta C t ->
  ne1 n (tinst r X) (vinst r w) Delta (ty_dsubst1 r B) (papp t r).
Proof.
  intros HX Hw Hty (E & Hs & Hm) N H; rewrite N in E, Hm; destruct Hm as (HL & H0 & H1).
  assert (Ht : has_ty Delta t (TPath B b0 b1)).
  { apply T_conv with C; [| exact E]; destruct H as [[Ht _] | [Ht _]]; exact Ht. }
  assert (EX : rhd (X dvar) = 2).
  { unfold nty, tfuel in N; cbn [readback_ty] in N; destruct (X dvar); try discriminate N; reflexivity. }
  pose proof (stable_path _ Hs EX) as HP.
  assert (HLr : forall r, compty (S n) (tinst r X) Delta (ty_dsubst1 r B)).
  { intros r'; pose proof (compty_dsubst _ (dscons r' dvar) _ _ _ (trel_tline _ HX) HL) as H'.
    rewrite dctx_dscons_dshift, dctx_id in H'; exact H'. }
  destruct r as [| | k].
  - left; apply comp_id; apply comp_ext with (tend d0 X) (vend0 X).
    + intros s; apply rteq_sym, (tinst_end _ _ HX (or_introl eq_refl)).
    + intros s; eapply req_trans; [apply typed_end0; [exact Hty | apply HP] | apply req_sym, vinst_at, Hw].
    + apply comp_tm_eq with b0; [| exact H0 | exact (E_sym _ _ _ _ (E_papp0 _ _ _ _ _ Ht)) |
        exact (T_papp _ _ _ _ _ _ Ht)].
      apply compty_ext with (tinst d0 X); [apply (tinst_end _ _ HX (or_introl eq_refl)) | apply HLr].
  - left; apply comp_id; apply comp_ext with (tend d1 X) (vend1 X).
    + intros s; apply rteq_sym, (tinst_end _ _ HX (or_intror eq_refl)).
    + intros s; eapply req_trans; [apply typed_end1; [exact Hty | apply HP] | apply req_sym, vinst_at, Hw].
    + apply comp_tm_eq with b1; [| exact H1 | exact (E_sym _ _ _ _ (E_papp1 _ _ _ _ _ Ht)) |
        exact (T_papp _ _ _ _ _ _ Ht)].
      apply compty_ext with (tinst d1 X); [apply (tinst_end _ _ HX (or_intror eq_refl)) | apply HLr].
  - destruct H as [Hl | (_ & e' & He & Hr)].
    + left; apply comp_id; destruct Hl as [_ Hl]; rewrite N in Hl.
      pose proof (comp_dsubst _ (dscons (dvar k) dvar) _ _ _ _ _
        (trel_tline _ HX) (vrel_vline _ Hw) Hl) as H'.
      rewrite dctx_dscons_dshift, dctx_id in H'; cbn [tm_dsubst] in H'.
      fold (tm_dsubst1 (dvar k) (tm_dshift t)) in H'; rewrite tm_dsubst1_shift in H'; exact H'.
    + right; split; [exact (T_papp _ _ _ _ _ _ Ht) |]; exists (papp e' (dvar k)); split.
      * exact (E_papp _ _ _ _ _ _ _ (E_conv _ _ _ _ _ He E)).
      * eapply req_trans; [apply vinst_at, Hw |]; cbn [dsubst].
        destruct (X dvar) as [| L e0 e1 | |] eqn:EL; try discriminate EX.
        eapply req_trans; [apply rapp_req, Hr |]; cbn [rapp rreflect].
        apply rreflect_rteq; eapply rteq_trans; [| apply rteq_sym, tinst_at, HX].
        rewrite EL; apply rteq_refl.
Qed.
