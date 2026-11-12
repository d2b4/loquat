(** Closure of C2's computability predicates for open terms
    (OpenComputability.v, OpenTypes.v) under judgmental equality of
    types and of terms: a computable term is computable at every
    well-formed type equal to its own, and a term judgmentally equal to
    a computable one, at a computable type, is computable.

    Source: Written here, following C1c's OpenConversion.v
    (CartesianPiSigma), whose proofs at [bool], Π, Σ and path types
    these restate for C2, keeping its departures (conversion by
    induction on the sum of the sizes of the two types, and closure
    under judgmental equality asking the type to be computable), and
    through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, §3: invariance under forced equality of types
    (Lemma 3.8 (1), p. 10), here under judgmental equality, with no
    computability of the second type asked, and the Expansion Lemma
    (Lemma 3.11, p. 13). At Glue types: a Glue type whose cofibration
    holds is converted through its [T]; two others through the
    inversion of their judgmental equality (Injectivity.v's
    [glue_eq]), which stands for Huber's forcing rule Gl-E (§3, p. 7)
    but compares two cofibrations entailing each other where Gl-E has
    one, with the annotations of [unglue] moved
    along it (OpenGlue.v). The induction carries both types well
    formed, since a Glue type's equality with its [T] asks it; the
    theorem takes them from the equality, by Presupposition.v.

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianGlue Require Export OpenGlue.
From Loquat.CartesianGlue Require Import Presupposition.
Import ListNotations.

(** * Conversion *)

Lemma ocomp_conv_n n Gamma A B u :
  ty_size A + ty_size B < n -> wf_ctx [] Gamma -> wf_ty [] Gamma A -> wf_ty [] Gamma B ->
  ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u.
Proof.
  revert Gamma A B u; induction n as [|n IH];
    intros Gamma A B u Hn HG HwA HwB HAB Hu; [lia |].
  pose proof (T_conv _ _ _ _ _ (ocomp_typed _ _ _ Hu) HAB) as Hs.
  destruct (whd_cases A) as [(a & T & f & B0 & -> & Ha) | EA].
  { destruct (wf_glue_inv _ _ _ _ _ _ HwA) as (_ & HwT & _).
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HwT _ (cof_le_cut _ _ Ha)) as HwT'.
    apply (IH Gamma T B u); [cbn [ty_size] in Hn; lia | exact HG | exact HwT' | exact HwB | |].
    - apply TE_trans with (TGlue a T f B0); [apply TE_sym, TE_glue_face; assumption | exact HAB].
    - exact (ocomp_glue_face _ _ _ _ _ _ Hu Ha). }
  destruct (whd_cases B) as [(a & T & f & B0 & -> & Ha) | EB].
  { destruct (wf_glue_inv _ _ _ _ _ _ HwB) as (_ & HwT & _).
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HwT _ (cof_le_cut _ _ Ha)) as HwT'.
    apply ocomp_glue_holds; [exact Ha | exact Hs |].
    apply (IH Gamma A T u); [cbn [ty_size] in Hn; lia | exact HG | exact HwA | exact HwT' | |
      exact Hu].
    eapply TE_trans; [exact HAB | apply TE_glue_face; assumption]. }
  pose proof (ty_eq_inv _ _ _ _ HAB _ Decision.cof_prime_nil (cof_le_refl _)) as Hh.
  unfold head_eq in Hh; rewrite EA, EB in Hh.
  destruct A as [| A1 A2 | A1 A2 | A a0 a1 | a T f B0],
    B as [| B1 B2 | B1 B2 | B b0 b1 | a' T' f' B0'];
    try (exfalso; exact Hh); cbn [ty_size] in Hn.
  - exact Hu.
  - destruct Hh as [E1 E2].
    destruct (wf_pi_inv _ _ _ _ HwA) as [HwA1 HwA2].
    destruct (wf_pi_inv _ _ _ _ HwB) as [HwB1 HwB2].
    rewrite ocomp_pi in *; destruct Hu as [_ H]; split; [exact Hs |].
    intros rho xi Delta Hxi HD a Ha.
    pose proof (wf_ctx_dsubst rho _ HG) as HGr.
    assert (Hw1 : forall X, wf_ty [] Gamma X -> wf_ty [] Delta (ty_ren xi (ty_dsubst rho X)))
      by (intros X HX; exact (wf_ty_ren _ _ _ _ _ Hxi HD (wf_ty_dsubst rho _ _ HX))).
    assert (Hw2 : forall X Y v, wf_ty [] Gamma X -> wf_ty [] (X :: Gamma) Y ->
      has_ty [] Delta v (ty_ren xi (ty_dsubst rho X)) ->
      wf_ty [] Delta (ty_subst1 v (ty_ren (up_ren xi) (ty_dsubst rho Y)))).
    { intros X Y v HX HY Hv; apply (wf_ty_subst1 _ _ (ty_ren xi (ty_dsubst rho X)) _ _ HD); [| exact Hv].
      apply (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ _ Hxi));
        [exact (C_cons _ _ _ HD (Hw1 X HX)) | exact (wf_ty_dsubst rho _ _ HY)]. }
    assert (E : ty_eq [] Delta
                  (TPi (ty_ren xi (ty_dsubst rho A1)) (ty_ren (up_ren xi) (ty_dsubst rho A2)))
                  (TPi (ty_ren xi (ty_dsubst rho B1)) (ty_ren (up_ren xi) (ty_dsubst rho B2))))
      by exact (ty_eq_ren _ _ _ _ _ _ Hxi HD (ty_eq_dsubst rho _ _ _ HAB)).
    destruct (pi_eq_inv _ _ _ _ _ E) as [E1' E2'].
    assert (Ha' : ocomp Delta (ty_ren xi (ty_dsubst rho A1)) a).
    { refine (IH _ _ _ _ _ HD (Hw1 _ HwB1) (Hw1 _ HwA1) (TE_sym _ _ _ _ E1') Ha);
        rewrite ?ty_size_ren, ?ty_size_dsubst; lia. }
    pose proof (ocomp_typed _ _ _ Ha) as HaB; pose proof (ocomp_typed _ _ _ Ha') as HaA.
    refine (IH _ _ _ _ _ HD (Hw2 _ _ _ HwA1 HwA2 HaA) (Hw2 _ _ _ HwB1 HwB2 HaB)
              (E2' a HD HaA) (H _ _ _ Hxi HD a Ha'));
      rewrite ?ty_size_subst1, ?ty_size_ren, ?ty_size_dsubst; lia.
  - destruct (wf_sigma_inv _ _ _ _ HwA) as [HwA1 HwA2].
    destruct (wf_sigma_inv _ _ _ _ HwB) as [HwB1 HwB2].
    rewrite ocomp_sigma in *; destruct Hu as [_ H]; split; [exact Hs |].
    intros rho; destruct (H rho) as [H1 H2].
    pose proof (wf_ctx_dsubst rho _ HG) as HG'.
    destruct (sigma_eq_inv _ _ _ _ _ (ty_eq_dsubst rho _ _ _ HAB)) as [E1 E2].
    pose proof (ocomp_typed _ _ _ H1) as Hf.
    split.
    + refine (IH _ _ _ _ _ HG' (wf_ty_dsubst rho _ _ HwA1) (wf_ty_dsubst rho _ _ HwB1) E1 H1);
        rewrite ?ty_size_dsubst; lia.
    + refine (IH _ _ _ _ _ HG' _ _ (E2 _ HG' Hf) H2);
        [rewrite ?ty_size_subst1, ?ty_size_dsubst; lia | |].
      * exact (wf_ty_subst1 _ _ _ _ _ HG' (wf_ty_dsubst rho _ _ HwA2) Hf).
      * exact (wf_ty_subst1 _ _ _ _ _ HG' (wf_ty_dsubst rho _ _ HwB2)
                 (T_conv _ _ _ _ _ Hf E1)).
  - destruct (wf_path_inv _ _ _ _ _ HwA) as (HwL & _).
    destruct (wf_path_inv _ _ _ _ _ HwB) as (HwL' & _).
    rewrite ocomp_path in *; destruct Hu as [_ H]; split; [exact Hs |].
    intros rho r; destruct Hh as (HL & _).
    assert (Hw : forall X, wf_ty (cshift_ctx []) (dshift_ctx Gamma) X ->
      wf_ty [] (dctx rho Gamma) (ty_dsubst (dscons r rho) X)).
    { intros X HX; rewrite <- (dctx_dscons_dshift r rho Gamma).
      exact (proj1 (proj2 judg_dsubst) _ _ _ HX (dscons r rho)). }
    refine (IH _ _ _ _ _ (wf_ctx_dsubst rho _ HG) (Hw _ HwL) (Hw _ HwL') _ (H rho r));
      [rewrite ?ty_size_dsubst; lia |].
    rewrite <- (dctx_dscons_dshift r rho Gamma); exact (ty_eq_dsubst _ _ _ _ HL).
  - pose proof Hh as Hh'; destruct Hh as (Haa' & Ha'a & EB0 & ET & _ & _).
    destruct (wf_glue_inv _ _ _ _ _ _ HwA) as (HwB0 & HwT & _).
    destruct (wf_glue_inv _ _ _ _ _ _ HwB) as (HwB0' & HwT' & _).
    rewrite ocomp_glue in Hu |- *; destruct Hu as (_ & HT & HU).
    split; [exact Hs | split].
    + intros rho Ha'; pose proof (sat_cons _ _ _ (sat_nil rho) Ha') as Hsa'.
      pose proof (sat_entails rho _ _ Hsa' Ha'a) as Ha.
      pose proof (sat_cons _ _ _ (sat_nil rho) Ha) as Hsa.
      refine (IH _ _ _ _ _ (wf_ctx_dsubst rho _ HG) (wf_ty_inst _ _ _ _ HwT Hsa)
                (wf_ty_inst _ _ _ _ HwT' Hsa') (ty_eq_inst _ _ _ _ _ ET Hsa) (HT rho Ha));
        rewrite ?ty_size_dsubst; lia.
    + intros rho xi Delta Hxi HD Hn' a'' f'' Hf.
      assert (Hn0 : ~ entails [] (csubst rho a))
        by (intros H; apply Hn'; exact (sat_entails rho _ _ (sat_cons _ _ _ (sat_nil rho) H) Haa')).
      pose proof (HU rho xi Delta Hxi HD Hn0 a'' f''
                    (glue_ann_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hh' Hxi HD Hf)) as Hc.
      refine (IH _ _ _ _ _ HD _ _ _ Hc); [rewrite ?ty_size_ren, ?ty_size_dsubst; lia | | |].
      * exact (wf_ty_ren _ _ _ _ _ Hxi HD (wf_ty_dsubst rho _ _ HwB0)).
      * exact (wf_ty_ren _ _ _ _ _ Hxi HD (wf_ty_dsubst rho _ _ HwB0')).
      * exact (ty_eq_ren _ _ _ _ _ _ Hxi HD (ty_eq_dsubst rho _ _ _ EB0)).
Qed.

(** Invariance under judgmental equality of types. *)
Theorem ocomp_conv Gamma A B u :
  wf_ctx [] Gamma -> ty_eq [] Gamma A B -> ocomp Gamma A u -> ocomp Gamma B u.
Proof.
  intros HG HAB; destruct (ty_eq_wf_ty _ _ _ _ HAB) as [HwA HwB].
  apply ocomp_conv_n with (n := S (ty_size A + ty_size B)); [lia | assumption..].
Qed.

(** * Judgmental equality *)

(** A family at the stage of a substitution of dimensions alone. *)
Lemma ocompfam_stage Gamma A B rho :
  ocompfam Gamma A B -> wf_ctx [] (dctx rho Gamma) ->
  ocompty (dctx rho Gamma) (ty_dsubst rho A) /\
  (forall a, ocomp (dctx rho Gamma) (ty_dsubst rho A) a ->
     ocompty (dctx rho Gamma) (ty_subst1 a (ty_dsubst rho B))) /\
  (forall a a', ocomp (dctx rho Gamma) (ty_dsubst rho A) a ->
     ocomp (dctx rho Gamma) (ty_dsubst rho A) a' ->
     tm_eq [] (dctx rho Gamma) a a' (ty_dsubst rho A) ->
     ty_eq [] (dctx rho Gamma) (ty_subst1 a (ty_dsubst rho B))
       (ty_subst1 a' (ty_dsubst rho B))).
Proof.
  intros H HG; specialize (H rho _ _ (ren_ok_id _) HG).
  rewrite ty_ren_id, (ty_ren_ext _ _ (fun n => n)), ty_ren_id in H;
    [exact H | now intros [|n]].
Qed.

(** Closure under judgmental equality, which stands for Huber's
    Expansion Lemma. *)
Theorem ocomp_tm_eq Gamma A u v :
  ocompty Gamma A -> ocomp Gamma A u -> tm_eq [] Gamma u v A ->
  has_ty [] Gamma v A -> ocomp Gamma A v.
Proof.
  revert Gamma u v; induction A as [A IH] using ty_size_ind;
    intros Gamma u v HA Hu Huv Hv.
  destruct (ocompty_wf _ _ HA) as [HG _].
  destruct A as [| A B | A B | B a0 a1 | a T f B].
  - rewrite ocomp_bool in *; destruct Hu as [_ Hu]; split; [exact Hv |]; intros rho.
    destruct (Hu rho) as (w & Hw & Huw); exists w; split; [exact Hw |].
    apply E_trans with (tm_dsubst rho u); [| exact Huw].
    apply E_sym; exact (tm_eq_dsubst rho _ _ _ _ Huv).
  - rewrite ocompty_pi in HA; destruct HA as (_ & _ & HF).
    rewrite ocomp_pi in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho xi Delta Hxi HD a Ha.
    destruct (HF _ _ _ Hxi HD) as (_ & HF2 & _).
    pose proof (ocomp_typed _ _ _ Ha) as Ha'.
    apply (IH (ty_subst1 a (ty_ren (up_ren xi) (ty_dsubst rho B))))
      with (app (tm_ren xi (tm_dsubst rho u)) a).
    + rewrite ty_size_subst1, ty_size_ren, ty_size_dsubst; cbn [ty_size]; lia.
    + exact (HF2 a Ha).
    + exact (Hu _ _ _ Hxi HD a Ha).
    + eapply E_app; [| exact (E_refl _ _ _ _ Ha')].
      exact (tm_eq_ren _ _ _ _ _ _ _ Hxi HD (tm_eq_dsubst rho _ _ _ _ Huv)).
    + eapply T_app; [| exact Ha'].
      exact (has_ty_ren _ _ _ _ _ _ Hxi HD (has_ty_dsubst rho _ _ _ Hv)).
  - rewrite ocompty_sigma in HA; destruct HA as (_ & _ & HF).
    rewrite ocomp_sigma in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho; destruct (Hu rho) as [H1 H2].
    pose proof (wf_ctx_dsubst rho _ HG) as HG'.
    destruct (ocompfam_stage _ _ _ rho HF HG') as (HF1 & HF2 & HF3).
    pose proof (tm_eq_dsubst rho _ _ _ _ Huv) as Huv'.
    pose proof (has_ty_dsubst rho _ _ _ Hv) as Hv'.
    assert (Hf : ocomp (dctx rho Gamma) (ty_dsubst rho A) (fst (tm_dsubst rho v))).
    { apply (IH (ty_dsubst rho A)) with (fst (tm_dsubst rho u));
        [rewrite ty_size_dsubst; cbn [ty_size]; lia | exact HF1 | exact H1
        | eapply E_fst; exact Huv' | eapply T_fst; exact Hv']. }
    split; [exact Hf |].
    assert (E : ty_eq [] (dctx rho Gamma)
                  (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
                  (ty_subst1 (fst (tm_dsubst rho v)) (ty_dsubst rho B))).
    { apply HF3; [exact H1 | exact Hf | eapply E_fst; exact Huv']. }
    apply (ocomp_conv _ _ _ _ HG' E).
    apply (IH (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B)))
      with (snd (tm_dsubst rho u)).
    + rewrite ty_size_subst1, ty_size_dsubst; cbn [ty_size]; lia.
    + exact (HF2 _ H1).
    + exact H2.
    + eapply E_snd; exact Huv'.
    + eapply T_conv; [eapply T_snd; exact Hv' | exact (TE_sym _ _ _ _ E)].
  - rewrite ocompty_path in HA; destruct HA as (_ & _ & HL & _).
    rewrite ocomp_path in *; destruct Hu as [_ Hu]; split; [exact Hv |].
    intros rho r.
    apply (IH (ty_dsubst (dscons r rho) B)) with (papp (tm_dsubst rho u) r).
    + rewrite ty_size_dsubst; cbn [ty_size]; lia.
    + apply HL.
    + apply Hu.
    + rewrite <- ty_dsubst1_dup; eapply E_papp; [exact (tm_eq_dsubst rho _ _ _ _ Huv) |].
      apply Entailment.E_refl.
    + rewrite <- ty_dsubst1_dup; eapply T_papp; exact (has_ty_dsubst rho _ _ _ Hv).
  - rewrite ocompty_glue in HA; destruct HA as (_ & HwG & HB & HT).
    pose proof (ocomp_typed _ _ _ Hu) as Hu0.
    rewrite ocomp_glue in *; destruct Hu as (_ & Hu1 & Hu2); split; [exact Hv | split].
    + intros rho Ha; destruct (HT rho Ha) as [HTr _].
      pose proof (wf_ty_dsubst rho _ _ HwG) as HwGr; cbn [ty_dsubst] in HwGr.
      assert (E : ty_eq [] (dctx rho Gamma)
        (TGlue (csubst rho a) (ty_dsubst rho T) (tm_dsubst rho f) (ty_dsubst rho B))
        (ty_dsubst rho T)) by (apply TE_glue_face; assumption).
      apply (IH (ty_dsubst rho T)) with (tm_dsubst rho u);
        [rewrite ty_size_dsubst; cbn [ty_size]; lia | exact HTr | exact (Hu1 rho Ha)
        | apply (E_conv _ _ _ _ _ _ (tm_eq_dsubst rho _ _ _ _ Huv) E)
        | apply (T_conv _ _ _ _ _ (has_ty_dsubst rho _ _ _ Hv) E)].
    + intros rho xi Delta Hxi HD Hn a' f' Hf.
      pose proof (Hu2 rho xi Delta Hxi HD Hn a' f' Hf) as Hc.
      destruct Hf as (H1 & H2 & H3 & H4).
      set (G := TGlue (csubst rho a) (ty_ren xi (ty_dsubst rho T))
                  (tm_ren xi (tm_dsubst rho f)) (ty_ren xi (ty_dsubst rho B))).
      assert (Hty : forall w, has_ty [] Gamma w (TGlue a T f B) ->
                has_ty [] Delta (tm_ren xi (tm_dsubst rho w)) G)
        by (intros w Hw; exact (has_ty_ren _ _ _ _ _ _ Hxi HD (has_ty_dsubst rho _ _ _ Hw))).
      assert (Hgg : tm_eq [] Delta (tm_ren xi (tm_dsubst rho u)) (tm_ren xi (tm_dsubst rho v)) G)
        by exact (tm_eq_ren _ _ _ _ _ _ _ Hxi HD (tm_eq_dsubst rho _ _ _ _ Huv)).
      pose proof (Hty _ Hu0) as Hgu.
      apply (IH (ty_ren xi (ty_dsubst rho B))) with (unglue a' f' (tm_ren xi (tm_dsubst rho u)));
        [rewrite ty_size_ren, ty_size_dsubst; cbn [ty_size]; lia
        | exact (ocompty_ren _ _ _ _ Hxi HD (HB rho)) | exact Hc | |].
      * apply E_trans with (unglue (csubst rho a) (tm_ren xi (tm_dsubst rho f))
                              (tm_ren xi (tm_dsubst rho u))).
        -- apply E_sym; eapply E_unglue; [exact Hgu | exact H1 | exact H2 | exact H3 |].
           now apply E_refl.
        -- eapply E_unglue; [exact Hgu | exact H1 | exact H2 | exact H3 | exact Hgg].
      * eapply T_unglue; [exact H4 |].
        apply T_conv with G; [exact (Hty _ Hv) |].
        pose proof (wf_ty_ren _ _ _ _ _ Hxi HD (wf_ty_dsubst rho _ _ HwG)) as HwG'.
        cbn [ty_dsubst ty_ren] in HwG'.
        destruct (wf_glue_inv _ _ _ _ _ _ HwG') as (HwB' & HwT' & _).
        apply TE_glue; [exact HwG' | exact H1 | exact H2 | now apply TE_refl | exact H3
          | now apply TE_refl].
Qed.
