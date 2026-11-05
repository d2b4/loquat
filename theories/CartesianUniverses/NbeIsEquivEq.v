(** Two types of proofs that a function is an equivalence as equal
    closures in C4's completeness model (C4's Norm, part (n3d8h2c2b),
    docs/plans/c4-norm.md): [is_equiv T B f] and [is_equiv T' B' f']
    (IdentityEquiv.v) are equal at a level [l] where [T], [T'] and [B],
    [B'] are equal at [l] at every pair of environments reached from
    the closures' by renamings and later stages (NbeReach.v's
    [kreach]), and [f], [f'] are related at [TPi T (ty_ren S B)]
    ([cteq_is_equiv]). It is a Π type over [B], whose family at related
    points is a contractible type of fibers, equal by NbeContrEq.v's
    [cteq_contractible] and NbeFiberEq.v's [cteq_hfiber] at every pair
    reached from the family's environments, whose tails are reached
    from the closures' ([kreach_tail]). [coe_is_equiv] (ComU.v)
    coerces along a line of such types.

    Source: Written here, after NbeEquivContr.v's [cteq_fam_contr],
    with a function that is a term at the closure's environment where
    that file's is a variable of the family of [equiv]. C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeEquivContr,
    CartesianUniverses.NbeKanFiber, CartesianUniverses.NbePerLeft,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.IdentityEquiv.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeEquivContr IdentityEquiv.
From Loquat.CartesianUniverses Require Import NbeKanFiber NbePerLeft NbeSubstWk SyntaxLaws.

(** * The environments reached from an extended one *)

(** The tails of the pairs reached from two extended environments are
    reached from the environments extended. *)
Lemma kreach_tail b b' E E' D E1 E1' D1 : kreach (ccons b E) (ccons b' E') D E1 E1' D1 ->
  kreach E E' D (fun k => E1 (S k)) (fun k => E1' (S k)) D1.
Proof.
  intros K; induction K as [| xi sigma E1 E1' D1 K IH | s E1 E1' D1 K IH];
    [apply kreach_refl | exact (kreach_ren _ _ _ xi sigma _ _ _ IH) | exact (kreach_shift _ _ _ s _ _ _ IH)].
Qed.

(** * The types of proofs that a function is an equivalence *)

Theorem cteq_is_equiv l T B f T' B' f' E E' D : cereg E -> cereg E' ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq l T E1 D1 T' E1' D1) ->
  (forall E1 E1' D1, kreach E E' D E1 E1' D1 -> cteq l B E1 D1 B' E1' D1) ->
  cper (TPi T (ty_ren S B)) E D (ceval f E D) (ceval f' E' D) ->
  cteq l (is_equiv T B f) E D (is_equiv T' B' f') E' D.
Proof.
  intros G G' HT HB Hf.
  assert (GK : forall xi sigma E0, cereg E0 -> cereg (cenv_ren xi (cenv_shift sigma E0)))
    by (intros; apply cereg_ren, cereg_shift; assumption).
  assert (HF : forall E1 E1' D1, kreach E E' D E1 E1' D1 ->
    cteq l (TPi T (ty_ren S B)) E1 D1 (TPi T' (ty_ren S B')) E1' D1).
  { intros E1 E1' D1 K; destruct (kreach_reg _ _ _ _ _ _ G G' K) as (G1 & G1').
    apply (cteq_fun_reached _ _ _ _ _ _ _ _ G1 G1'); intros E2 E2' D2 K2;
      [apply HT | apply HB]; exact (kreach_trans _ _ _ _ _ _ _ _ _ K K2). }
  (* the parts of the fibers at the pairs reached from the family's *)
  assert (HR : forall E2 E2' D2 b b', kreach E E' D E2 E2' D2 -> cper B E2 D2 b b' ->
    forall E1 E1' D1, kreach (ccons b E2) (ccons b' E2') D2 E1 E1' D1 ->
    fiber_rel l (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0) (ty_ren S T') (ty_ren S B') (tm_ren S f')
      (var 0) E1 E1' D1).
  { intros E2 E2' D2 b b' K2 Hb E1 E1' D1 K1.
    destruct (kreach_reg _ _ _ _ _ _ G G' K2) as (G2 & G2').
    destruct (cper_reg _ _ _ _ _ Hb) as (Rb & Rb').
    assert (GB : cereg (ccons b E2)) by (apply cereg_ccons; assumption).
    assert (GB' : cereg (ccons b' E2')) by (apply cereg_ccons; assumption).
    assert (RN : forall Y Y', (forall E3 E3' D3, kreach E E' D E3 E3' D3 -> cteq l Y E3 D3 Y' E3' D3) ->
      forall E3 E3' D3, kreach (ccons b E2) (ccons b' E2') D2 E3 E3' D3 ->
      cteq l (ty_ren S Y) E3 D3 (ty_ren S Y') E3' D3).
    { intros Y Y' HY E3 E3' D3 K3; destruct (kreach_reg _ _ _ _ _ _ GB GB' K3) as (G3 & G3').
      assert (GS : cereg (fun k => E3 (S k))) by (intros k; apply G3).
      apply (cteq_ty_ren_l _ _ _ _ _ _ _ _ G3 G3'), (cteq_ty_ren_r _ _ _ _ _ _ _ _ GS G3').
      exact (HY _ _ _ (kreach_trans _ _ _ _ _ _ _ _ _ K2 (kreach_tail _ _ _ _ _ _ _ _ K3))). }
    split; [exact (RN _ _ HT _ _ _ K1) | split; [exact (RN _ _ HB _ _ _ K1) | split; [| split]]].
    - intros s; exact (RN _ _ HB _ _ _ (kreach_shift _ _ _ s _ _ _ K1)).
    - (* the functions *)
      assert (EP : ty_ren S (TPi T (ty_ren S B)) = TPi (ty_ren S T) (ty_ren S (ty_ren S B)))
        by (cbn [ty_ren]; rewrite ty_ren_up_shift; reflexivity).
      rewrite <- EP.
      eapply (kreach_cper_eval _ _ (ty_ren S (TPi T' (ty_ren S B'))) _ _ _ _ _ _ _ _ GB GB');
        [exact (RN _ _ HF) | | exact K1].
      apply (proj2 (cper_ty_ren _ _ _ _ _ _ GB)).
      pose proof (kreach_cper_eval _ _ _ _ _ _ _ _ _ _ _ G G' HF Hf K2) as P.
      refine (cper_l_sim _ _ _ _ _ _ G2 (creg_eval _ _ _ GB) (csim_ren_cons f b E2 D2) _).
      exact (cper_r_sim _ _ _ _ _ _ G2 (creg_eval _ _ _ GB') (csim_ren_cons f' b' E2' D2) P).
    - (* the points *)
      eapply (kreach_cper_eval _ _ (ty_ren S B') _ _ _ _ _ _ _ _ GB GB'); [exact (RN _ _ HB) | | exact K1].
      apply (proj2 (cper_ty_ren _ _ _ _ _ _ GB)).
      refine (cper_l_ccof _ _ _ b _ _ G2 (creg_eval _ _ _ GB) (ccof_sym _ _ (ccof_var 0 _ _ GB)) _).
      exact (cper_r_ccof _ _ _ _ b' _ G2 (creg_eval _ _ _ GB') (ccof_sym _ _ (ccof_var 0 _ _ GB')) Hb). }
  unfold is_equiv; eexists; eapply teq_pi with
    (RA := fun xi sigma => cper B (cenv_ren xi (cenv_shift sigma E)) (dcomp sigma D))
    (RB := fun xi sigma b b' => cper (contractible (hfiber (ty_ren S T) (ty_ren S B) (tm_ren S f) (var 0)))
             (ccons b (cenv_ren xi (cenv_shift sigma E))) (dcomp sigma D)).
  - intros xi sigma; exact (cteq_cper _ _ _ _ _ _ _ (GK _ _ _ G) (GK _ _ _ G') (HB _ _ _ (kreach_ren1 _ _ _ _ _))).
  - intros xi sigma b b' Hb; destruct (cper_reg _ _ _ _ _ Hb) as (Rb & Rb').
    assert (GB : cereg (ccons b (cenv_ren xi (cenv_shift sigma E)))) by (apply cereg_ccons; [exact Rb | apply GK, G]).
    assert (GB' : cereg (ccons b' (cenv_ren xi (cenv_shift sigma E'))))
      by (apply cereg_ccons; [exact Rb' | apply GK, G']).
    apply cteq_cper; [exact GB | exact GB' |].
    apply (cteq_contractible _ _ _ _ _ _ GB GB'); intros E1 E1' D1 K1.
    destruct (kreach_reg _ _ _ _ _ _ GB GB' K1) as (G1 & G1').
    pose proof (HR _ _ _ _ _ (kreach_ren1 _ _ _ _ _) Hb) as H.
    apply (cteq_hfiber _ _ _ _ _ _ _ _ _ _ _ _ G1 G1'); [exact (H _ _ _ K1) |].
    intros xi' sigma'; exact (H _ _ _ (kreach_ren _ _ _ xi' sigma' _ _ _ K1)).
  - apply releq_refl.
Qed.
