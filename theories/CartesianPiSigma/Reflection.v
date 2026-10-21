(** Reflection and reification for C1c's computability predicates of
    open terms: a term that, at each stage, is computable or
    judgmentally equal to a neutral form is computable, a variable in
    particular; and a computable term at a computable type is
    judgmentally equal to a normal form of its type's shape. The two are
    proved by one induction on the size of the type, since at Π each
    needs the other: reflecting an application reifies its argument, and
    reifying a function applies it to a reflected variable.

    Source: Written here, following C1b's Reflection.v (CartesianPaths),
    whose proofs at [bool] and path types these restate for C1c, and
    through it Sterling and Angiuli, Normalization for Cubical Type
    Theory, LICS 2021, arXiv 2101.11479v2: reflection of path types
    (Fig. 6, p. 9) and the neutral and normal forms of Π and Σ
    (Appendix C, Fig. 12, p. 22). Departures from C1b's: reification
    asks the type to be computable, for the variable that a function is
    applied to; and, as in C1b, the case split between computability
    and a neutral form is made at each stage.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.OpenConversion, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianPiSigma Require Export OpenConversion.
Import ListNotations.

(** [e] is judgmentally equal to a neutral form at the stage [Γ]. *)
Definition neutral_at (Gamma : list ty) (A : ty) (e : tm) : Prop :=
  exists n, ne n /\ tm_eq [] Gamma e n A.

(** At each stage, [e] is computable or equal to a neutral form. *)
Definition stagewise (Gamma : list ty) (A : ty) (e : tm) : Prop :=
  forall rho,
    ocomp (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e) \/
    neutral_at (dctx rho Gamma) (ty_dsubst rho A) (tm_dsubst rho e).

(** * Reflection at path types *)

(** At a stage where [e] is neutral, its application to a dimension
    term is computable at [0] and [1], by the endpoints, and neutral at
    a variable. *)
Lemma reflect_papp Gamma B a0 a1 e n s :
  ocompty Gamma (ty_dsubst1 d0 B) -> ocompty Gamma (ty_dsubst1 d1 B) ->
  ocomp Gamma (ty_dsubst1 d0 B) a0 -> ocomp Gamma (ty_dsubst1 d1 B) a1 ->
  has_ty [] Gamma e (TPath B a0 a1) -> ne n -> tm_eq [] Gamma e n (TPath B a0 a1) ->
  ocomp Gamma (ty_dsubst1 s B) (papp e s) \/
  neutral_at Gamma (ty_dsubst1 s B) (papp e s).
Proof.
  intros HB0 HB1 H0 H1 He Hn Hen; destruct s as [| | i].
  - left; apply ocomp_tm_eq with a0; [exact HB0 | exact H0 | | exact (T_papp _ _ _ _ _ _ _ He)].
    apply E_sym, (E_papp0 _ _ _ _ _ _ He).
  - left; apply ocomp_tm_eq with a1; [exact HB1 | exact H1 | | exact (T_papp _ _ _ _ _ _ _ He)].
    apply E_sym, (E_papp1 _ _ _ _ _ _ He).
  - right; exists (papp n (dvar i)); split; [now apply ne_papp |].
    eapply E_papp; [exact Hen | apply Entailment.E_refl].
Qed.

(** η for a term of a path type, with its typing. *)
Lemma path_eta_typed Gamma B a0 a1 u :
  has_ty [] Gamma u (TPath B a0 a1) ->
  has_ty [] Gamma (plam (papp (tm_dshift u) (dvar 0))) (TPath B a0 a1).
Proof.
  intros Hu; apply T_plam.
  - pose proof (has_ty_dshift _ _ _ _ Hu) as Hs; cbn [ty_dshift ty_dsubst] in Hs.
    pose proof (T_papp _ _ _ _ _ _ (dvar 0) Hs) as Hp.
    rewrite ty_dsubst1_dup, ty_dsubst_dscons_shift in Hp; exact Hp.
  - cbn [tm_dsubst1 tm_dsubst dsubst dscons].
    fold (tm_dsubst1 d0 (tm_dshift u)); rewrite tm_dsubst1_shift.
    exact (E_papp0 _ _ _ _ _ _ Hu).
  - cbn [tm_dsubst1 tm_dsubst dsubst dscons].
    fold (tm_dsubst1 d1 (tm_dshift u)); rewrite tm_dsubst1_shift.
    exact (E_papp1 _ _ _ _ _ _ Hu).
Qed.

(** * Reflection and reification *)

Definition reflects (A : ty) : Prop :=
  forall Gamma e, ocompty Gamma A -> has_ty [] Gamma e A -> stagewise Gamma A e ->
  ocomp Gamma A e.

Definition reifies (A : ty) : Prop :=
  forall Gamma u, ocompty Gamma A -> ocomp Gamma A u ->
  exists v, nf_tm (shape_of A) v /\ tm_eq [] Gamma u v A.

Theorem reflect_reify A : reflects A /\ reifies A.
Proof.
  induction A as [A IH] using ty_size_ind.
  destruct A as [| A B | A B | B a0 a1]; split.
  - intros Gamma e _ He Hst; split; [exact He |]; intros rho.
    destruct (Hst rho) as [Hc | (n & Hn & Hen)].
    + now apply ocomp_bool_nf.
    + exists n; split; [now apply nf_ne | exact Hen].
  - intros Gamma u _; apply ocomp_bool_nf.
  - intros Gamma e HA He Hst.
    rewrite ocompty_pi in HA; destruct HA as (HG & Hw & HF).
    rewrite ocomp_pi; split; [exact He |]; intros rho xi Delta Hxi HD a Ha.
    destruct (HF _ _ _ Hxi HD) as (HA2 & HB2 & _).
    apply (proj1 (IH (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B))) ltac:(size_tac)));
      [exact (HB2 a Ha) | eapply T_app; [| exact (ocomp_typed _ _ _ Ha)] |].
    { exact (has_ty_ren _ _ _ _ _ _ Hxi HD (has_ty_dsubst rho _ _ _ He)). }
    intros rho'.
    set (sigma := fun m => dsubst rho' (rho m)).
    assert (Ee : tm_dsubst rho' (tm_ren xi (tm_dsubst rho e)) = tm_ren xi (tm_dsubst sigma e))
      by (rewrite tm_dsubst_ren, tm_dsubst_comp; reflexivity).
    assert (EA : ty_dsubst rho' (ty_ren xi (ty_dsubst rho A)) = ty_ren xi (ty_dsubst sigma A))
      by (rewrite ty_dsubst_ren, ty_dsubst_comp; reflexivity).
    assert (EB : ty_dsubst rho' (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B)))
                 = ty_subst1 (tm_dsubst rho' a) (ty_ren (up_ren xi) (ty_dsubst sigma B)))
      by (rewrite ty_dsubst_subst1, ty_dsubst_ren, ty_dsubst_comp; reflexivity).
    cbn [tm_dsubst]; rewrite Ee, EB.
    pose proof (ren_ok_dsubst rho' _ _ _ Hxi) as Hxi'; rewrite dctx_comp in Hxi'.
    pose proof (wf_ctx_dsubst rho' _ HD) as HD'.
    pose proof (ocomp_dsubst rho' _ _ _ Ha) as Ha'; rewrite EA in Ha'.
    destruct (Hst sigma) as [Hc | (n & Hn & Hen)].
    + left; cbn [ty_dsubst] in Hc; exact (ocomp_app _ _ _ _ _ _ _ Hc Hxi' HD' Ha').
    + right.
      pose proof (ocompty_dsubst rho' _ _ HA2) as HA2'; rewrite EA in HA2'.
      destruct (proj2 (IH (ty_ren xi (ty_dsubst sigma A)) ltac:(size_tac)) _ _ HA2' Ha')
        as (v & Hv & Hav).
      exists (app (tm_ren xi n) v); split; [exact (ne_app _ _ _ (ne_ren _ _ Hn) Hv) |].
      eapply E_app; [exact (tm_eq_ren _ _ _ _ _ _ _ Hxi' HD' Hen) | exact Hav].
  - intros Gamma u HA Hu.
    rewrite ocompty_pi in HA; destruct HA as (HG & Hw & HF).
    destruct (wf_pi_inv _ _ _ _ Hw) as [HwA HwB].
    pose proof (C_cons _ _ _ HG HwA) as HG1.
    assert (Hxi : ren_ok S (dctx dvar Gamma) (A :: Gamma))
      by (rewrite dctx_id; apply ren_ok_shift).
    pose proof (HF _ _ _ Hxi HG1) as H; rewrite !ty_dsubst_id in H;
      destruct H as (HA1 & HB1 & _).
    assert (Hv0 : ocomp (A :: Gamma) (ty_ren S A) (var 0)).
    { assert (Ht : has_ty [] (A :: Gamma) (var 0) (ty_ren S A))
        by (apply T_var; [exact HG1 | constructor]).
      apply (proj1 (IH (ty_ren S A) ltac:(size_tac))); [exact HA1 | exact Ht |].
      intros rho; right; exists (var 0); split; [constructor |].
      apply E_refl; exact (has_ty_dsubst rho _ _ _ Ht). }
    pose proof (ocomp_app _ _ _ _ _ _ _ Hu (ren_ok_shift Gamma A) HG1 Hv0) as Happ.
    pose proof (HB1 _ Hv0) as HB.
    rewrite ty_subst1_var0_shift in Happ, HB.
    destruct (proj2 (IH B ltac:(size_tac)) _ _ HB Happ) as (v & Hv & Huv).
    exists (lam v); split; [now constructor |].
    apply E_trans with (lam (app (tm_ren S u) (var 0)));
      [exact (E_lam_eta _ _ _ _ _ (ocomp_typed _ _ _ Hu)) | exact (E_lam _ _ _ _ _ _ HwA Huv)].
  - intros Gamma e HA He Hst.
    rewrite ocompty_sigma in HA; destruct HA as (HG & Hw & HF).
    rewrite ocomp_sigma; split; [exact He |]; intros rho.
    pose proof (wf_ctx_dsubst rho _ HG) as HG'.
    destruct (ocompfam_stage _ _ _ rho HF HG') as (HA1 & HB1 & _).
    pose proof (has_ty_dsubst rho _ _ _ He) as He'; cbn [ty_dsubst] in He'.
    assert (Hf : ocomp (dctx rho Gamma) (ty_dsubst rho A) (fst (tm_dsubst rho e))).
    { apply (proj1 (IH (ty_dsubst rho A) ltac:(size_tac)));
        [exact HA1 | eapply T_fst; exact He' |].
      intros rho'; cbn [tm_dsubst]; rewrite tm_dsubst_comp, dctx_comp, ty_dsubst_comp.
      destruct (Hst (fun m => dsubst rho' (rho m))) as [Hc | (n & Hn & Hen)].
      + left; exact (proj1 (ocomp_proj _ _ _ _ Hc)).
      + right; exists (fst n); split; [now apply ne_fst | eapply E_fst; exact Hen]. }
    split; [exact Hf |].
    apply (proj1 (IH (ty_subst1 (fst (tm_dsubst rho e)) (ty_dsubst rho B)) ltac:(size_tac)));
      [exact (HB1 _ Hf) | eapply T_snd; exact He' |].
    intros rho'; rewrite ty_dsubst_subst1; cbn [tm_dsubst];
      rewrite tm_dsubst_comp, dctx_comp, ty_dsubst_comp.
    destruct (Hst (fun m => dsubst rho' (rho m))) as [Hc | (n & Hn & Hen)].
    + left; exact (proj2 (ocomp_proj _ _ _ _ Hc)).
    + right; exists (snd n); split; [now apply ne_snd | eapply E_snd; exact Hen].
  - intros Gamma u HA Hu.
    rewrite ocompty_sigma in HA; destruct HA as (HG & Hw & HF).
    destruct (wf_sigma_inv _ _ _ _ Hw) as [HwA HwB].
    assert (HG0 : wf_ctx [] (dctx dvar Gamma)) by (rewrite dctx_id; exact HG).
    pose proof (ocompfam_stage _ _ _ dvar HF HG0) as H.
    rewrite dctx_id, !ty_dsubst_id in H; destruct H as (HA1 & HB1 & _).
    destruct (ocomp_proj _ _ _ _ Hu) as [H1 H2].
    destruct (proj2 (IH A ltac:(size_tac)) _ _ HA1 H1) as (v1 & Hv1 & E1).
    destruct (proj2 (IH (ty_subst1 (fst u) B) ltac:(size_tac)) _ _ (HB1 _ H1) H2)
      as (v2 & Hv2 & E2).
    exists (pair v1 v2); split.
    + constructor; [exact Hv1 |].
      unfold ty_subst1 in Hv2; rewrite shape_of_subst in Hv2; exact Hv2.
    + apply E_trans with (pair (fst u) (snd u));
        [exact (E_pair_eta _ _ _ _ _ (ocomp_typed _ _ _ Hu))
        | exact (E_pair _ _ _ _ _ _ _ _ HwA HwB E1 E2)].
  - intros Gamma e HA He Hst.
    rewrite ocompty_path in HA; destruct HA as (HG & Hw & HL & H0 & H1).
    rewrite ocomp_path; split; [exact He |]; intros rho r.
    apply (proj1 (IH (ty_dsubst (dscons r rho) B) ltac:(size_tac)));
      [apply HL | rewrite <- ty_dsubst1_dup; eapply T_papp;
                  exact (has_ty_dsubst rho _ _ _ He) |].
    intros delta; cbn [tm_dsubst]; rewrite dctx_comp, tm_dsubst_comp, ty_dsubst_dscons_comp.
    set (sigma := fun m => dsubst delta (rho m)); set (s := dsubst delta r).
    assert (Hes : has_ty [] (dctx sigma Gamma) (tm_dsubst sigma e)
                    (TPath (ty_dsubst (dup sigma) B) (tm_dsubst sigma a0)
                       (tm_dsubst sigma a1)))
      by exact (has_ty_dsubst sigma _ _ _ He).
    rewrite <- ty_dsubst1_dup.
    destruct (Hst sigma) as [Hc | (n & Hn & Hen)].
    + left; cbn [ty_dsubst] in Hc; rewrite ocomp_path in Hc.
      destruct Hc as [_ Hc]; specialize (Hc dvar s).
      rewrite dctx_id, tm_dsubst_id in Hc.
      change (ty_dsubst (dscons s dvar) ?X) with (ty_dsubst1 s X) in Hc.
      exact Hc.
    + apply (reflect_papp _ _ (tm_dsubst sigma a0) (tm_dsubst sigma a1) _ n);
        [| | | | exact Hes | exact Hn | exact Hen].
      * rewrite ty_dsubst1_dup; apply HL.
      * rewrite ty_dsubst1_dup; apply HL.
      * pose proof (ocomp_dsubst sigma _ _ _ H0) as H'; rewrite ty_dsubst_dsubst1 in H'.
        exact H'.
      * pose proof (ocomp_dsubst sigma _ _ _ H1) as H'; rewrite ty_dsubst_dsubst1 in H'.
        exact H'.
  - intros Gamma u HA Hu.
    rewrite ocompty_path in HA; destruct HA as (_ & _ & HL & _).
    specialize (HL dshift (dvar 0)); rewrite ty_dsubst_dscons_shift, dctx_dshift in HL.
    rewrite ocomp_path in Hu; destruct Hu as [Hu Hp].
    specialize (Hp dshift (dvar 0)); rewrite ty_dsubst_dscons_shift, dctx_dshift in Hp.
    destruct (proj2 (IH B ltac:(size_tac)) _ _ HL Hp) as (v & Hv & Huv).
    exists (plam v); split; [now constructor |].
    apply E_trans with (plam (papp (tm_dshift u) (dvar 0))).
    + exact (E_path_eta _ _ _ _ _ _ Hu).
    + apply E_plam; [now apply path_eta_typed | exact Huv].
Qed.

Corollary reflect Gamma A e :
  ocompty Gamma A -> has_ty [] Gamma e A -> stagewise Gamma A e -> ocomp Gamma A e.
Proof. apply (proj1 (reflect_reify A)). Qed.

Corollary reify Gamma A u :
  ocompty Gamma A -> ocomp Gamma A u ->
  exists v, nf_tm (shape_of A) v /\ tm_eq [] Gamma u v A.
Proof. apply (proj2 (reflect_reify A)). Qed.

(** A variable is neutral at every stage, so computable at a computable
    type. *)
Corollary reflect_var Gamma A n :
  ocompty Gamma A -> has_ty [] Gamma (var n) A -> ocomp Gamma A (var n).
Proof.
  intros HA Hn; apply reflect; [exact HA | exact Hn |].
  intros rho; right; exists (var n); split; [constructor |].
  exact (E_refl _ _ _ _ (has_ty_dsubst rho _ _ _ Hn)).
Qed.

(** * Examples *)

Example ocomp_var_bool : ocomp [TBool] TBool (var 0).
Proof.
  assert (HG : wf_ctx [] [TBool]) by (repeat constructor).
  apply reflect_var.
  - apply ocompty_bool; split; [exact HG | split; [now constructor | exact I]].
  - apply T_var; [exact HG | exact (in_here [] TBool)].
Qed.
