(** The glued validity of a line in C3, toward the rule of [com] in the
    glued judgments (GluingSemantic.v): a type [A] of [Γ] under [φ] is
    valid at a substitution [ζ] of dimensions and a syntactic
    substitution [σ] of [Γ] into [Δ], under cofibrations [ψ] that its
    instance lives under, when, by recursion on [A], the endpoints of
    its path types have glued instances under [ψ], at Π and Σ the
    domain is valid at [ζ] and [σ] and the family at the domain's glued
    terms consed to [σ], after any renaming and substitution of
    dimensions and under any stronger cofibrations, and at a Glue type
    its [T] is valid under its cofibration, its [B] is valid, and its
    equivalence has glued instances under its cofibration. A family's
    instance [B[u/x]] is then the family at [u · σ], with no
    substitution lemma of evaluation, which the glued judgments,
    evaluating a term under an environment and not its instance, lack.
    The validity is invariant under pointwise equal substitutions, and
    closed under renaming, substitution of dimensions and stronger
    cofibrations, which the rule of [com] at a Glue line asks of its
    [T], valid under the line's cofibration [α] and composed in where
    [∀z.α] holds. Part (d6d3) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingValid.v (CartesianGlue),
    with the circle's case, and through it C1c's GluingValid.v
    (CartesianPiSigma), and Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP 33,
    2023, §7.5 (Theorem 7.4, the fundamental theorem, p. 36, whose proof
    the paper leaves to its Agda development). Departures from C1c: the
    clause at Glue types, which asks of the parts what C2's [ckv]
    (NbeKanValid.v) asks of a Glue type off its cofibration, for the
    rule of [com] at a Glue line by [E_com_glue]; and the validity
    indexed by the cofibrations of the instance, not by those and the
    context of the type, with the Π and Σ clauses Kripke in them, since
    C1c's is not closed under stronger cofibrations.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingSim, CartesianCircle.ContextLaws,
    CartesianCircle.SubstInstances, CartesianCircle.CofStability,
    CartesianCircle.ComGlueLaws, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingSim.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianCircle Require Import ContextLaws SubstInstances CofStability ComGlueLaws.
Import ListNotations.

(** * The validity *)

(** [gkv ψ A Δ ζ σ]: [A] is valid at [ζ] and [σ], whose instance
    [A[ζ][σ]] is a type of [Δ] under [ψ]. *)
Fixpoint gkv (psi : list cof) (A : ty) (Delta : list ty) (zeta : nat -> dim) (sigma : nat -> tm)
  {struct A} : Prop :=
  match A with
  | TBool | TS1 => True
  | TPi A1 B | TSigma A1 B =>
      gkv psi A1 Delta zeta sigma /\
      forall zeta' xi psi' Delta', cof_le psi' (map (csubst zeta') psi) ->
      ren_ok xi (dctx zeta' Delta) Delta' -> wf_ctx psi' Delta' ->
      forall u,
      has_ty psi' Delta' u (ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A1)))) ->
      glued_has_ty psi' Delta' u (ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A1)))) ->
      gkv psi' B Delta' (dcomp zeta' zeta) (scons u (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))))
  | TPath A1 a0 a1 =>
      gkv (cshift_ctx psi) A1 (dshift_ctx Delta) (dup zeta) (dlift sigma) /\
      glued_has_ty psi Delta (tm_subst sigma (tm_dsubst zeta a0))
        (ty_subst sigma (ty_dsubst zeta (ty_dsubst1 d0 A1))) /\
      glued_has_ty psi Delta (tm_subst sigma (tm_dsubst zeta a1))
        (ty_subst sigma (ty_dsubst zeta (ty_dsubst1 d1 A1)))
  | TGlue a T f B =>
      gkv (csubst zeta a :: psi) T Delta zeta sigma /\ gkv psi B Delta zeta sigma /\
      glued_has_ty (csubst zeta a :: psi) Delta (tm_subst sigma (tm_dsubst zeta f))
        (ty_subst sigma (ty_dsubst zeta (equiv T B)))
  end.

(** [gline φ Γ A]: the line [A], a type of [Γ] under [φ] and one more
    dimension, is valid at the identity. *)
Definition gline (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  gkv (cshift_ctx phi) A (dshift_ctx Gamma) dvar var.

(** * Pointwise equal substitutions *)

Theorem gkv_ext A : forall psi Delta zeta zeta' sigma sigma',
  (forall n, zeta n = zeta' n) -> (forall n, sigma n = sigma' n) ->
  gkv psi A Delta zeta sigma -> gkv psi A Delta zeta' sigma'.
Proof.
  induction A as [| A1 IH1 B IHB | A1 IH1 B IHB | A1 IH1 a0 a1 | a T IHT f B IHB |];
    intros psi Delta zeta zeta' sigma sigma' Hz Hs; cbn [gkv]; try easy.
  1, 2: intros [H1 H2]; split; [exact (IH1 _ _ _ _ _ _ Hz Hs H1) |];
    intros zeta'' xi psi' Delta' Hle Hxi HD u Hu Gu;
    assert (Hz' : forall n, dcomp zeta'' zeta n = dcomp zeta'' zeta' n)
      by (intros n; unfold dcomp; now rewrite Hz);
    rewrite <- (ty_subst_ext _ _ _ Hs), <- (ty_dsubst_ext _ _ _ Hz) in *;
    refine (IHB _ _ _ _ _ _ Hz' _ (H2 zeta'' xi psi' Delta' Hle Hxi HD u Hu Gu));
    apply scons_ext; intros n; now rewrite Hs.
  2: { intros (HT & HB & Hf); rewrite <- (csubst_ext _ _ _ Hz).
       split; [exact (IHT _ _ _ _ _ _ Hz Hs HT) |].
       split; [exact (IHB _ _ _ _ _ _ Hz Hs HB) |].
       rewrite <- (ty_subst_ext _ _ _ Hs), <- (tm_subst_ext _ _ _ Hs),
         <- (ty_dsubst_ext _ _ _ Hz), <- (tm_dsubst_ext _ _ _ Hz); exact Hf. }
  intros (H1 & H0 & H1'); split; [| split].
  - refine (IH1 _ _ _ _ _ _ (dup_seq _ _ Hz) _ H1).
    intros n; unfold dlift; now rewrite Hs.
  - rewrite <- (ty_subst_ext _ _ _ Hs), <- (tm_subst_ext _ _ _ Hs),
      <- (ty_dsubst_ext _ _ _ Hz), <- (tm_dsubst_ext _ _ _ Hz); exact H0.
  - rewrite <- (ty_subst_ext _ _ _ Hs), <- (tm_subst_ext _ _ _ Hs),
      <- (ty_dsubst_ext _ _ _ Hz), <- (tm_dsubst_ext _ _ _ Hz); exact H1'.
Qed.

(** * Renaming, substitution of dimensions and stronger cofibrations *)

Lemma cof_le_trans psi' psi phi : cof_le psi' psi -> cof_le psi phi -> cof_le psi' phi.
Proof. intros H1 H2 c Hc; exact (entails_le _ _ _ (H2 c Hc) H1). Qed.

Theorem gkv_kripke A : forall psi Delta zeta sigma,
  gkv psi A Delta zeta sigma ->
  forall zeta' xi psi' Delta', cof_le psi' (map (csubst zeta') psi) ->
  ren_ok xi (dctx zeta' Delta) Delta' -> wf_ctx psi' Delta' ->
  gkv psi' A Delta' (dcomp zeta' zeta) (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))).
Proof.
  induction A as [| A1 IH1 B IHB | A1 IH1 B IHB | A1 IH1 a0 a1 | a T IHT f B IHB |];
    intros psi Delta zeta sigma H zeta' xi psi' Delta' Hle Hxi HD; cbn [gkv] in H |- *; try easy.
  1, 2: destruct H as [H1 H2]; split; [exact (IH1 _ _ _ _ H1 _ _ _ _ Hle Hxi HD) |];
    intros zeta'' xi' psi'' Delta'' Hle' Hxi' HD' u Hu Gu;
    assert (Ez : forall n, dcomp (dcomp zeta'' zeta') zeta n = dcomp zeta'' (dcomp zeta' zeta) n)
      by (intros n; unfold dcomp; symmetry; apply dsubst_comp);
    assert (Hxi2 : ren_ok (fun n => xi' (xi n)) (dctx (dcomp zeta'' zeta') Delta) Delta'')
      by (unfold dcomp; rewrite <- dctx_comp;
          exact (ren_ok_comp _ _ _ _ _ (ren_ok_dsubst zeta'' _ _ _ Hxi) Hxi'));
    assert (Hle2 : cof_le psi'' (map (csubst (dcomp zeta'' zeta')) psi))
      by (rewrite <- map_csubst_comp; exact (cof_le_trans _ _ _ Hle' (cof_le_csubst _ _ _ Hle)));
    assert (ET : ty_ren xi' (ty_dsubst zeta''
                   (ty_subst (fun n => tm_ren xi (tm_dsubst zeta' (sigma n)))
                      (ty_dsubst (dcomp zeta' zeta) A1)))
                 = ty_ren (fun n => xi' (xi n))
                     (ty_dsubst (dcomp zeta'' zeta') (ty_subst sigma (ty_dsubst zeta A1))))
      by (rewrite !ty_inst_comp, (ty_dsubst_ext _ _ _ Ez); apply ty_subst_ext; intros n;
          apply inst_inst);
    rewrite ET in Hu, Gu;
    refine (gkv_ext _ _ _ _ _ _ _ Ez _ (H2 _ _ _ _ Hle2 Hxi2 HD' u Hu Gu));
    apply scons_ext; intros n; symmetry; apply inst_inst.
  2: { (* A Glue type: [T] under the cofibration, [B], and the
          equivalence. *)
       destruct H as (HT & HB & Hf).
       assert (Ea : csubst (dcomp zeta' zeta) a = csubst zeta' (csubst zeta a))
         by (symmetry; apply csubst_comp).
       assert (Hle1 : cof_le (csubst (dcomp zeta' zeta) a :: psi')
                        (map (csubst zeta') (csubst zeta a :: psi)))
         by (rewrite Ea; exact (cof_le_cons _ _ _ Hle)).
       split; [| split].
       - refine (IHT _ _ _ _ HT _ _ _ _ Hle1 Hxi _).
         apply (proj1 judg_cof_le _ _ HD), cof_le_incl; intros x Hx; now right.
       - exact (IHB _ _ _ _ HB _ _ _ _ Hle Hxi HD).
       - pose proof (glued_has_ty_ren xi _ _ _ _ _ (glued_has_ty_dsubst zeta' _ _ _ _ Hf) Hxi) as G.
         rewrite ty_inst_comp, tm_inst_comp in G; exact (glued_has_ty_cof_le _ _ _ _ _ G Hle1). }
  destruct H as (H1 & H0 & H1'); split; [| split].
  - (* The line, under the dimension, by induction. *)
    assert (Hxi' : ren_ok xi (dctx (dup zeta') (dshift_ctx Delta)) (dshift_ctx Delta'))
      by (rewrite <- dshift_ctx_dsubst; exact (ren_ok_dshift _ _ _ Hxi)).
    assert (Hle' : cof_le (cshift_ctx psi') (map (csubst (dup zeta')) (cshift_ctx psi)))
      by (rewrite <- cshift_ctx_dsubst; exact (cof_le_shift _ _ Hle)).
    refine (gkv_ext _ _ _ _ _ _ _ (dcomp_dup_dup_seq zeta' zeta) _
      (IH1 _ _ _ _ H1 _ _ _ _ Hle' Hxi' (wf_ctx_dshift _ _ HD))).
    intros n; unfold dlift, tm_dshift at 1; rewrite tm_dsubst_up_shift.
    unfold tm_dshift; rewrite tm_dsubst_ren; reflexivity.
  - (* The endpoints, by the closure of the glued judgments. *)
    pose proof (glued_has_ty_ren xi _ _ _ _ _ (glued_has_ty_dsubst zeta' _ _ _ _ H0) Hxi) as G.
    rewrite ty_inst_comp, tm_inst_comp in G; exact (glued_has_ty_cof_le _ _ _ _ _ G Hle).
  - pose proof (glued_has_ty_ren xi _ _ _ _ _ (glued_has_ty_dsubst zeta' _ _ _ _ H1') Hxi) as G.
    rewrite ty_inst_comp, tm_inst_comp in G; exact (glued_has_ty_cof_le _ _ _ _ _ G Hle).
Qed.

(** Validity under stronger cofibrations. *)
Corollary gkv_cof_le A psi psi' Delta zeta sigma :
  gkv psi A Delta zeta sigma -> cof_le psi' psi -> wf_ctx psi' Delta ->
  gkv psi' A Delta zeta sigma.
Proof.
  intros H Hle HD.
  assert (Hle' : cof_le psi' (map (csubst dvar) psi)) by now rewrite map_csubst_id.
  assert (Hxi : ren_ok (fun n => n) (dctx dvar Delta) Delta) by (rewrite dctx_id; apply ren_ok_id).
  refine (gkv_ext _ _ _ _ _ _ _ _ _ (gkv_kripke _ _ _ _ _ H _ _ _ _ Hle' Hxi HD));
    intros n; [apply dsubst_id | rewrite tm_dsubst_id; apply tm_ren_id].
Qed.

(** * Instances *)

(** An instance [A[ζ][σ]] is valid at [ζ'] and [σ'] when [A] is valid
    at the composite substitutions. *)
Theorem gkv_inst A : forall psi Delta zeta sigma zeta' sigma',
  gkv psi A Delta (dcomp zeta' zeta) (fun n => tm_subst sigma' (tm_dsubst zeta' (sigma n))) ->
  gkv psi (ty_subst sigma (ty_dsubst zeta A)) Delta zeta' sigma'.
Proof.
  induction A as [| A1 IH1 B IHB | A1 IH1 B IHB | A1 IH1 a0 a1 | a T IHT f B IHB |];
    intros psi Delta zeta sigma zeta' sigma' H;
    cbn [gkv ty_dsubst ty_subst] in H |- *; try easy.
  1, 2: destruct H as [H1 H2]; split; [exact (IH1 _ _ _ _ _ _ H1) |];
    intros zeta'' xi psi' Delta' Hle Hxi HD u Hu Gu;
    assert (Ez : forall n, dcomp zeta'' (dcomp zeta' zeta) n = dcomp (dcomp zeta'' zeta') zeta n)
      by (intros n; unfold dcomp; apply dsubst_comp);
    rewrite ty_inst_inst in Hu, Gu;
    refine (IHB _ _ _ _ _ _ _);
    refine (gkv_ext _ _ _ _ _ _ _ Ez _ (H2 _ _ _ _ Hle Hxi HD u Hu Gu));
    intros [| n]; [reflexivity |]; cbn [scons up];
    rewrite tm_dsubst_ren, tm_subst_ren; apply tm_inst_comp.
  2: { destruct H as (HT & HB & Hf).
       assert (Ea : csubst (dcomp zeta' zeta) a = csubst zeta' (csubst zeta a))
         by (symmetry; apply csubst_comp).
       rewrite Ea in HT, Hf.
       split; [exact (IHT _ _ _ _ _ _ HT) |].
       split; [exact (IHB _ _ _ _ _ _ HB) |].
       rewrite tm_inst_inst, <- ty_subst_equiv, <- ty_dsubst_equiv, ty_inst_inst; exact Hf. }
  destruct H as (H1 & H0 & H1'); rewrite !tm_inst_inst; split; [| split].
  - (* The line, under the dimension. *)
    refine (IH1 _ _ _ _ _ _ _).
    refine (gkv_ext _ _ _ _ _ _ _ (fun n => eq_sym (dcomp_dup_dup_seq zeta' zeta n)) _ H1).
    intros n; unfold dlift at 1; rewrite <- tm_subst_dshift, <- tm_dsubst_up_shift; reflexivity.
  - replace (ty_dsubst1 d0 (ty_subst (dlift sigma) (ty_dsubst (dup zeta) A1)))
      with (ty_subst sigma (ty_dsubst zeta (ty_dsubst1 d0 A1)))
      by now rewrite ty_dsubst_dsubst1, ty_subst_dsubst1.
    rewrite ty_inst_inst; exact H0.
  - replace (ty_dsubst1 d1 (ty_subst (dlift sigma) (ty_dsubst (dup zeta) A1)))
      with (ty_subst sigma (ty_dsubst zeta (ty_dsubst1 d1 A1)))
      by now rewrite ty_dsubst_dsubst1, ty_subst_dsubst1.
    rewrite ty_inst_inst; exact H1'.
Qed.

(** A type valid at the identity is valid at the identity under a
    substitution of dimensions. *)
Corollary gkv_dsubst zeta psi psi' A Delta Delta' :
  gkv psi A Delta dvar var -> cof_le psi' (map (csubst zeta) psi) ->
  ren_ok (fun n => n) (dctx zeta Delta) Delta' -> wf_ctx psi' Delta' ->
  gkv psi' (ty_dsubst zeta A) Delta' dvar var.
Proof.
  intros H Hle Hxi HD; pose proof (gkv_kripke _ _ _ _ _ H zeta _ _ _ Hle Hxi HD) as K.
  rewrite <- (ty_subst_id (ty_dsubst zeta A)).
  apply (gkv_inst A).
  refine (gkv_ext _ _ _ _ _ _ _ _ _ K); intros n; [symmetry; apply dsubst_id | reflexivity].
Qed.

(** * Examples *)

(** [bool] is valid everywhere. *)
Example gkv_bool psi Delta zeta sigma : gkv psi TBool Delta zeta sigma.
Proof. exact I. Qed.
