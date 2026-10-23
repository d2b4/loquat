(** Reflection for C4-SNe's computability predicates: a term is
    computable when, at every stage, either the predicate holds at that
    stage or the term's value is the reflection of a neutral judgmentally
    equal to it, given that its value is well typed in the model of
    Model.v. The two cases are needed together: the line of a neutral
    path reads as an endpoint where its dimension is [0] or [1], and a
    stuck [if] reads as a branch where its scrutinee becomes [true] or
    [false]. The model's typing makes the value of a path at [0] and [1]
    the endpoints of its type, which the type's clause makes computable.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4d1a) of the experiment "Injectivity
    under a cubical universe" (docs/system-map.md, "Experiments"),
    following CartesianPaths_SNe.Reflection (C1b-SNe), whose reflection
    asks a neutral to stay neutral at every stage, as stabilized
    neutrals do (Sterling and Angiuli, Normalization for Cubical Type
    Theory, LICS 2021, arXiv 2101.11479v2).

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.ReflectionLines, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export ReflectionLines.
Import ListNotations.

(** * Normal types and normal forms of reflected neutrals *)

Lemma nty_path T : rhd (T dvar) = 2 -> exists B b0 b1, nty T = TPath B b0 b1.
Proof. unfold nty, tfuel; cbn [readback_ty]; destruct (T dvar); try discriminate; eauto. Qed.

Lemma nty_neu T e : T dvar = RTNe e -> nty T = TEl e.
Proof. intros E; unfold nty, tfuel; cbn [readback_ty]; now rewrite E. Qed.

Lemma nty_bool T : T dvar = RTBool -> nty T = TBool.
Proof. intros E; unfold nty, tfuel; cbn [readback_ty]; now rewrite E. Qed.

Lemma nty_univ T : T dvar = RTU -> nty T = TU 0.
Proof. intros E; unfold nty, tfuel; cbn [readback_ty]; now rewrite E. Qed.

Lemma req_nf a e : req a (RNf e) -> a = RNf e.
Proof. destruct a; cbn; intros H; [now subst | contradiction | contradiction]. Qed.

Lemma readback_neu T v e :
  rhd (T dvar) <> 2 -> T dvar <> RTU -> v dvar = RNf e -> readback (fuel T v) T v = e.
Proof.
  intros H2 HU E; unfold fuel; cbn [readback].
  destruct (T dvar); try (now rewrite E); now contradiction.
Qed.

Lemma readback_neu_U T v e : T dvar = RTU -> v dvar = RNf e -> readback (fuel T v) T v = e.
Proof.
  intros ET E; unfold fuel; rewrite ET, E; cbn [readback readback_code rdepth vdepth]; rewrite ET.
  cbn [Nat.add readback_code]; unfold vdecode; rewrite E; reflexivity.
Qed.

(** * Stages *)

Lemma ctx_tau sigma rho Gamma :
  dctx sigma (dshift_ctx (dctx rho Gamma)) = dctx (tau sigma rho) Gamma.
Proof.
  rewrite <- dctx_dshift, !dctx_comp; apply map_ext; intros A; apply ty_dsubst_ext.
  intros n; reflexivity.
Qed.

Lemma tm_tau sigma rho e :
  tm_dsubst sigma (papp (tm_dshift (tm_dsubst rho e)) (dvar 0)) =
  papp (tm_dsubst (tau sigma rho) e) (sigma 0).
Proof.
  cbn [tm_dsubst dsubst]; f_equal; unfold tm_dshift; rewrite !tm_dsubst_comp.
  apply tm_dsubst_ext; intros n; reflexivity.
Qed.

(** * Reflection *)

(** The decoding of a neutral code, at every stage computable or a
    neutral type, is a computable type. *)
Lemma reflect_ty m Y Delta t :
  (forall sigma,
     compty1 (comp m) (compty m) (tshift sigma Y) (dctx sigma Delta) (TEl (tm_dsubst sigma t)) \/
     exists e', tm_eq (dctx sigma Delta) (tm_dsubst sigma t) e' (TU 0) /\
                rteq (tshift sigma Y dvar) (RTNe e')) ->
  compty (S m) Y Delta (TEl t).
Proof.
  intros H sigma; cbn [ty_dsubst]; destruct (H sigma) as [Hl | (e' & He & Hr)]; [exact Hl |].
  destruct (tshift sigma Y dvar) as [| | | e''] eqn:EY; try contradiction; cbn in Hr; subst e''.
  unfold compty1; rewrite (nty_neu _ _ EY); split; [now apply TE_El |].
  split; [intros s; left; now rewrite EY | exact I].
Qed.

(** One stage of reflection, given the line of a path type. *)
Lemma reflect_at n T v Gamma A e rho :
  trel T T -> vrel v v -> compty (S n) T Gamma A ->
  (forall rho, ne1 n (tshift rho T) (vshift rho v) (dctx rho Gamma) (ty_dsubst rho A)
                 (tm_dsubst rho e)) ->
  (forall B b0 b1, nty (tshift rho T) = TPath B b0 b1 ->
     comp n (tline (tshift rho T)) (vline (vshift rho v)) (dshift_ctx (dctx rho Gamma)) B
       (papp (tm_dshift (tm_dsubst rho e)) (dvar 0))) ->
  comp1 (comp n) (compty n) (tshift rho T) (vshift rho v) (dctx rho Gamma) (ty_dsubst rho A)
    (tm_dsubst rho e).
Proof.
  intros HT Hv HA H Hline.
  destruct (H rho) as [Hl | (Ht & e' & He & Hr)]; [exact Hl |].
  destruct (HA rho) as (E & Hs & _).
  split; [exact Ht |].
  destruct (tshift rho T dvar) as [| L e0 e1 | | e0] eqn:ET.
  - rewrite (nty_bool _ ET); cbn [rreflect] in Hr; apply req_nf in Hr.
    rewrite (readback_neu _ _ e' ltac:(rewrite ET; discriminate)
      ltac:(rewrite ET; discriminate) Hr); exact He.
  - destruct (nty_path (tshift rho T) ltac:(rewrite ET; reflexivity)) as (B & b0 & b1 & N).
    rewrite N; exact (Hline _ _ _ N).
  - rewrite (nty_univ _ ET); cbn [rreflect] in Hr; apply req_nf in Hr.
    split; [rewrite (readback_neu_U _ _ _ ET Hr); exact He |].
    destruct n as [| m]; [exact I |].
    apply reflect_ty; intros sigma.
    assert (EU : tshift (dcomp sigma rho) T dvar = RTU).
    { destruct (Hs sigma) as [E0 | E0]; rewrite ET in E0; [discriminate E0 |].
      pose proof (HT (dcomp dvar (dcomp sigma rho)) (dcomp sigma rho) (dcomp_id_l _)) as R.
      unfold tshift in E0 |- *; destruct (T (dcomp dvar (dcomp sigma rho))), (T (dcomp sigma rho));
        cbn in R, E0; try discriminate E0; try contradiction; reflexivity. }
    rewrite dctx_comp, tm_dsubst_comp.
    destruct (H (dcomp sigma rho)) as [Hl | (_ & e'' & He'' & Hr'')].
    + left; destruct Hl as (_ & Hl); unfold comp1 in Hl; rewrite (nty_univ _ EU) in Hl.
      destruct Hl as (_ & Hd); apply compty_id in Hd.
      apply compty1_ext with (vdecode (vshift (dcomp sigma rho) v));
        [apply comp_ext_all | apply comp_ext_all | | exact Hd].
      intros s; unfold tshift, vdecode, vshift; apply decode_req, Hv, seq_sym, dcomp_assoc.
    + right; exists e''; split.
      * destruct (HA (dcomp sigma rho)) as (E' & _ & _); rewrite (nty_univ _ EU) in E'.
        exact (E_conv _ _ _ _ _ He'' E').
      * rewrite EU in Hr''; cbn [rreflect] in Hr''; apply req_nf in Hr''.
        unfold tshift, vdecode, vshift at 1; unfold vshift in Hr''.
        change (RTNe e'') with (decode (RNf e'')); rewrite <- Hr''.
        apply decode_req, Hv, dcomp_assoc.
  - rewrite (nty_neu _ _ ET); cbn [rreflect] in Hr; apply req_nf in Hr.
    rewrite (readback_neu _ _ e' ltac:(rewrite ET; discriminate)
      ltac:(rewrite ET; discriminate) Hr); exact He.
Qed.

Lemma nty_path_rhd T B b0 b1 : nty T = TPath B b0 b1 -> rhd (T dvar) = 2.
Proof. unfold nty, tfuel; cbn [readback_ty]; destruct (T dvar); try discriminate; reflexivity. Qed.

(** Reflection: a term computable or reflecting a neutral at every
    stage, with a value well typed in the model, is computable. *)
Theorem reflect n : forall T v Gamma A e,
  trel T T -> vrel v v -> typed T v -> compty (S n) T Gamma A ->
  (forall rho, ne1 n (tshift rho T) (vshift rho v) (dctx rho Gamma) (ty_dsubst rho A)
                 (tm_dsubst rho e)) ->
  comp (S n) T v Gamma A e.
Proof.
  induction n as [| m IH]; intros T v Gamma A e HT Hv Hty HA H rho;
    apply reflect_at; auto; intros B b0 b1 N; [exact I |].
  pose proof (trel_shift _ _ rho rho HT (seq_refl _)) as HT'.
  pose proof (vrel_shift _ _ rho rho Hv (seq_refl _)) as Hv'.
  destruct (HA rho) as (_ & Hs & Hm); rewrite N in Hm; destruct Hm as (HL & _ & _).
  pose proof (stable_path _ Hs (nty_path_rhd _ _ _ _ N)) as HP.
  apply IH; [apply trel_tline, HT' | apply vrel_vline, Hv' |
    apply typed_tline; [apply typed_shift, Hty | exact HP] | exact HL |].
  intros sigma; rewrite ctx_tau, tm_tau.
  assert (Ht2 : rhd (tshift (tau sigma rho) T dvar) = 2).
  { rewrite <- (HP (dcomp sigma dshift)); apply rhd_rteq, HT, dcomp_id_l. }
  destruct (nty_path _ Ht2) as (Bt & c0 & c1 & Nt).
  pose proof (HA (tau sigma rho)) as HXt.
  pose proof (ne1_line _ _ _ _ _ _ _ _ _ (sigma 0)
    (trel_shift _ _ _ _ HT (seq_refl _)) (vrel_shift _ _ _ _ Hv (seq_refl _))
    (typed_shift _ _ _ Hty) HXt Nt (H (tau sigma rho))) as L.
  destruct HXt as (_ & _ & HXm); rewrite Nt in HXm; destruct HXm as (HLt & _ & _).
  eapply ne1_conv; [eapply ne1_ext; [| | exact L] |].
  - intros s; apply rteq_sym, (tline_stage T rho sigma HT s).
  - intros s; apply req_sym, (vline_stage v rho sigma Hv s).
  - pose proof (reify_ty _ _ _ _ (compty_dsubst (S m) (dscons (sigma 0) dvar)
      (tline (tshift (tau sigma rho) T)) _ _ (trel_tline _ (trel_shift _ _ _ _ HT (seq_refl _))) HLt)) as Eb.
    rewrite dctx_dscons_dshift, dctx_id in Eb.
    pose proof (reify_ty _ _ _ _ (compty_dsubst (S m) sigma (tline (tshift rho T)) _ _
      (trel_tline _ HT') HL)) as Ea.
    rewrite ctx_tau, (nty_ext _ _ (tline_stage T rho sigma HT)) in Ea.
    exact (TE_trans _ _ _ _ Eb (TE_sym _ _ _ Ea)).
Qed.
