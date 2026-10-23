(** The semantic rules of C4-SNe's computability predicates for the
    codes of the universe: the code of [bool], and the code of a path
    type, whose normal form is the code of its normal line and normal
    endpoints.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4d1b1) of the experiment
    "Injectivity under a cubical universe" (docs/system-map.md,
    "Experiments"). C1b-SNe has no universe.

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.CompRules, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses_SNe Require Export CompRules.
Import ListNotations.

(** * Codes *)

(** The normal form of a code of the universe. *)
Lemma code_eq w Gamma u k :
  vren dvar w w -> (forall n, comp n (fun _ => RTU) w Gamma (TU 0) u) ->
  tfuel (vdecode w) <= k -> tm_eq Gamma u (readback_code k (vdecode w)) (TU 0).
Proof.
  intros Hw H Hk; destruct (comp_id _ _ _ _ _ _ (H 1)) as [_ Hm].
  unfold comp1 in Hm; rewrite nty_univ in Hm by reflexivity; destruct Hm as [Hm _].
  unfold fuel in Hm; cbn [readback rdepth Nat.add] in Hm.
  pose proof (vdecode_ren _ Hw) as Hd.
  rewrite (readback_code_fuel _ _ Hd) in Hm
    by (unfold tfuel, vdecode; pose proof (rdepth_decode (w dvar)); lia).
  rewrite (readback_code_fuel _ _ Hd Hk); exact Hm.
Qed.

(** The readback of a code of a path type, in terms of its parts. *)
Lemma readback_cpath w :
  rhd (vdecode w dvar) = 2 -> (exists Y, w dvar = RCode Y) ->
  readback (fuel (fun _ => RTU) w) (fun _ => RTU) w =
  cpath (readback_code (S (rdepth (vdecode w dvar))) (tline (vdecode w)))
    (readback (S (rdepth (vdecode w dvar))) (tend d0 (vdecode w)) (vend0 (vdecode w)))
    (readback (S (rdepth (vdecode w dvar))) (tend d1 (vdecode w)) (vend1 (vdecode w))).
Proof.
  intros Hp [Y E]; unfold vdecode in *; rewrite E in Hp |- *; unfold fuel; rewrite E.
  destruct Y; try discriminate Hp.
  cbn [rdepth vdepth Nat.add readback readback_code decode]; unfold vdecode at 1; rewrite E.
  reflexivity.
Qed.

(** * The rules of codes *)

Lemma stm_cbool Gamma : stm Gamma (cbool 0) (TU 0).
Proof.
  intros xi Delta _ HD [| m]; [exact I |]; intros rho.
  split; [apply T_cbool, wf_ctx_dsubst, HD |].
  unfold comp1; rewrite nty_univ by reflexivity.
  split; [apply E_refl, T_cbool, wf_ctx_dsubst, HD |].
  eapply compty_conv; [apply compty_bool, wf_ctx_dsubst, HD |].
  apply TE_sym, TE_El_bool, wf_ctx_dsubst, HD.
Qed.

Lemma stm_cpath Gamma a a0 a1 :
  stm (dshift_ctx Gamma) a (TU 0) -> stm Gamma a0 (TEl (tm_dsubst1 d0 a)) ->
  stm Gamma a1 (TEl (tm_dsubst1 d1 a)) -> stm Gamma (cpath a a0 a1) (TU 0).
Proof.
  intros Ha H0 H1 xi Delta Hr HD.
  pose proof (ren_ok_dshift _ _ _ Hr) as Hr'; pose proof (wf_ctx_dshift _ HD) as HD'.
  set (E := env Gamma xi); set (X := evalty (TPath (TEl a) a0 a1) E dvar).
  pose proof (sty_path _ _ _ _ (sty_El _ _ Ha) H0 H1 xi Delta Hr HD) as HX.
  pose proof (stm_typed _ _ _ _ _ Ha Hr' HD') as Hta.
  pose proof (stm_typed _ _ _ _ _ H0 Hr HD) as Ht0.
  pose proof (stm_typed _ _ _ _ _ H1 Hr HD) as Ht1.
  cbn [ty_ren tm_ren] in HX, Hta, Ht0, Ht1 |- *; rewrite tm_ren_dsubst1 in Ht0, Ht1.
  set (a' := tm_ren xi a) in *; set (a0' := tm_ren xi a0) in *; set (a1' := tm_ren xi a1) in *.
  pose proof (T_cpath _ _ _ _ Hta Ht0 Ht1) as Hc.
  pose proof (TE_El_path _ _ _ _ Hta Ht0 Ht1) as HE.
  (* the line, and the endpoints at its instances *)
  assert (HL : forall n, compty n (tline X) (dshift_ctx Delta) (TEl a')).
  { intros n; eapply compty_ext; [intros s; apply rteq_sym, tline_path |].
    exact (sty_El _ _ Ha xi _ Hr' HD' n). }
  assert (H0' : forall n, comp n (tend d0 X) (vend0 X) Delta (ty_dsubst1 d0 (TEl a')) a0').
  { intros n; eapply comp_ext;
      [intros s; apply rteq_sym, tend_path; left; reflexivity | intros s; apply req_refl |].
    pose proof (H0 xi Delta Hr HD n) as H; cbn [ty_ren] in H; rewrite tm_ren_dsubst1 in H.
    exact H. }
  assert (H1' : forall n, comp n (tend d1 X) (vend1 X) Delta (ty_dsubst1 d1 (TEl a')) a1').
  { intros n; eapply comp_ext;
      [intros s; apply rteq_sym, tend_path; right; reflexivity | intros s; apply req_refl |].
    pose proof (H1 xi Delta Hr HD n) as H; cbn [ty_ren] in H; rewrite tm_ren_dsubst1 in H.
    exact H. }
  intros [| m]; [exact I |]; intros rho.
  split; [exact (has_ty_dsubst rho _ _ _ Hc) |].
  unfold comp1; rewrite nty_univ by reflexivity.
  split; [| exact (compty_conv _ _ _ _ _ (compty_dsubst m rho X _ _ (trel_ev _ _ _) (HX m))
                     (TE_sym _ _ _ (ty_eq_dsubst rho _ _ _ HE)))].
  set (V := vshift rho (eval (cpath a a0 a1) E dvar)).
  change (tshift rho (evalty (TU 0) E dvar)) with (fun _ : stage => RTU).
  rewrite (readback_cpath V) by (try reflexivity; eexists; reflexivity).
  cbn [tm_dsubst ty_dsubst]; change (vdecode V) with (tshift rho X).
  set (k := S (rdepth (tshift rho X dvar))).
  assert (Hp : rhd (tshift rho X dvar) = 2) by reflexivity.
  assert (Hk : fuel (tend d0 (tshift rho X)) (vshift rho (vend0 X)) <= k /\
               fuel (tend d1 (tshift rho X)) (vshift rho (vend1 X)) <= k).
  { generalize Hp; unfold k, fuel, tend, vend0, vend1, vshift, tshift.
    destruct (X (dcomp dvar rho)); cbn [rline rend0 rend1 rdepth rhd]; intros Ep;
      try discriminate Ep; lia. }
  apply E_cpath.
  - (* the line, by its equation at the universe *)
    set (w := vshift (dup rho) (eval a (env (dshift_ctx Gamma) xi) dvar)).
    assert (Hw : forall n, comp n (fun _ => RTU) w (dshift_ctx (dctx rho Delta)) (TU 0)
                   (tm_dsubst (dup rho) a')).
    { intros n; rewrite <- dctx_dup.
      exact (comp_dsubst n (dup rho) _ _ _ _ _ (trel_ev _ _ _) (vrel_ev _ _ _)
        (Ha xi _ Hr' HD' n)). }
    assert (Hs : tsim (vdecode w) (tline (tshift rho X))).
    { intros s; eapply rteq_trans; [| apply (tline_dup X rho (trel_ev _ _ _) s)].
      apply rteq_sym, tline_path. }
    rewrite <- (proj2 (readback_ext_all k) _ _ Hs).
    apply code_eq; [apply vren_shift, vren_ev | exact Hw |].
    unfold tfuel; rewrite (rdepth_rteq _ _ (Hs dvar)), rdepth_tline by (apply tren_shift, tren_ev).
    generalize Hp; unfold k; destruct (tshift rho X dvar); cbn [rline rdepth rhd]; intros Ep;
      try discriminate Ep; lia.
  - exact (proj2 (proj2 (end_at d0 X (vend0 X) Delta (TEl a') a0' rho k (trel_ev _ _ _)
      (tren_ev _ _ _) (vrel_vend0 _ (trel_ev _ _ _)) (vend0_ren _ (tren_ev _ _ _))
      (or_introl eq_refl) HL H0' (proj1 Hk)))).
  - exact (proj2 (proj2 (end_at d1 X (vend1 X) Delta (TEl a') a1' rho k (trel_ev _ _ _)
      (tren_ev _ _ _) (vrel_vend1 _ (trel_ev _ _ _)) (vend1_ren _ (tren_ev _ _ _))
      (or_intror eq_refl) HL H1' (proj2 Hk)))).
Qed.
