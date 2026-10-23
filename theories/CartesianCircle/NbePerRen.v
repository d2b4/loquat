(** C3's relation [cper] of computations (NbePer.v) is closed under
    renaming of term variables, at regular environments: renaming
    commutes with application up to the composition of renamings, and
    with the projections, path application, [unglue] and evaluation up
    to the
    pointwise equality [req] (EvalRen.v). The clause of [cper] at [Σ]
    on neutral readings is Kripke in renamings, so that it holds of the
    renamed neutral at the composite renaming.

    Source: Written here, following C2's NbePerRen.v (CartesianGlue),
    with the case of the circle by NbeS1Order.v's [cs1_ren], and through
    it C1c's NbePerRen.v (CartesianPiSigma), with the case of Glue
    types. C1c's file follows
    its NbePerShift.v, whose [cper_shift] it restates for renamings of
    term variables, with the laws of EvalRen.v in place of those of
    EvalStage.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbePerShift, CartesianCircle.EvalRen,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Import EvalRen.
From Loquat.CartesianCircle Require Export NbePerShift.

Import ListNotations.

(** * Renaming of computations *)

Lemma comp_eq_ren_comp xi zeta c :
  comp_eq (cren xi (cren zeta c)) (cren (fun n => xi (zeta n)) c).
Proof. intros m s; apply rd_ren_comp. Qed.

Lemma ceenv_ren_comp xi zeta rho :
  ceenv (cenv_ren xi (cenv_ren zeta rho)) (cenv_ren (fun n => xi (zeta n)) rho).
Proof. intros k; apply comp_eq_ren_comp. Qed.

Lemma comp_eq_ren_fst xi c : comp_eq (cren xi (cfst c)) (cfst (cren xi c)).
Proof. intros m s; unfold cren, cfst, vren; rewrite rd_ren_fst; apply req_refl. Qed.

Lemma comp_eq_ren_snd xi c : comp_eq (cren xi (csnd c)) (csnd (cren xi c)).
Proof.
  intros m s; eapply req_trans; [apply req_ren_snd | apply req_snd; [apply req_refl |]].
  intros s'; unfold vren, vshift, cfst, cren; rewrite rd_ren_fst; apply req_refl.
Qed.

Lemma comp_eq_ren_papp xi c r : comp_eq (cren xi (cpapp c r)) (cpapp (cren xi c) r).
Proof. intros m s; apply (proj1 (proj2 (proj2 (proj2 (eval_rd_ren m))))), req_refl. Qed.

Lemma comp_eq_ren_eval xi t rho delta :
  comp_eq (cren xi (ceval t rho delta)) (ceval t (cenv_ren xi rho) delta).
Proof. intros m s; apply eval_vren. Qed.

Lemma comp_eq_ren_unglue xi a f rho delta c :
  comp_eq (cren xi (cunglue a rho delta (ceval f rho delta) c))
    (cunglue a (cenv_ren xi rho) delta (ceval f (cenv_ren xi rho) delta) (cren xi c)).
Proof.
  eapply comp_eq_trans.
  2: apply comp_eq_unglue; [apply seq_refl | apply comp_eq_ren_eval | apply comp_eq_refl].
  intros m s; unfold cren, cunglue.
  apply (proj1 (proj2 (eval_rd_ren m))); [intros k s'; apply req_refl | apply seq_refl | |];
    intros s'; apply req_refl.
Qed.

(** * Renaming of term variables *)

(** Renaming fixes [true] and [false], so it keeps stability. *)
Local Lemma cstable_ren xi c : cmono c -> cstable c -> cstable (cren xi c).
Proof.
  intros M S sigma s t Ht (m & Hm).
  assert (Et : tm_ren xi t = t) by (destruct Ht as [-> | ->]; reflexivity).
  assert (H0 : rnfo (c m sigma) = Some t).
  { specialize (Hm m (le_n m)); unfold cren, vren in Hm; rewrite rnfo_ren in Hm.
    destruct (rnfo (c m sigma)) as [t0 |]; [| discriminate]; f_equal.
    injection Hm; destruct Ht as [-> | ->]; destruct t0; try discriminate; reflexivity. }
  destruct (S sigma s t Ht (cnf_mono _ _ _ _ M H0)) as (k & Hk).
  exists k; intros k' Hl; unfold cren, vren; rewrite rnfo_ren, (Hk k' Hl); simpl; f_equal; exact Et.
Qed.

Lemma cbool_ren xi c : cmono c -> cbool c -> cbool (cren xi c).
Proof.
  intros M (B & S); split; [| exact (cstable_ren xi c M S)].
  intros m sigma; unfold cren, vren; destruct (B m sigma) as [-> | (t & ->)];
    [left | right; eexists]; reflexivity.
Qed.

Theorem cper_ren A : forall rho delta c c' xi, cereg rho -> cper A rho delta c c' ->
  cper A (cenv_ren xi rho) delta (cren xi c) (cren xi c').
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros rho delta c c' xi Gr (Rc & Rc' & H);
    (split; [apply creg_ren, Rc | split; [apply creg_ren, Rc' |]]).
  - destruct H as (S & S' & H).
    split; [apply cbool_ren; [apply Rc | exact S] |].
    split; [apply cbool_ren; [apply Rc' | exact S'] |].
    intros sigma. destruct (H sigma) as (t & (m & Ht) & (m' & Ht')).
    exists (tm_ren xi t); split; [exists m | exists m']; intros k Hk;
      unfold cren, vren; rewrite rnfo_ren; [rewrite (Ht k Hk) | rewrite (Ht' k Hk)]; reflexivity.
  - (* Renaming by [ξ'] after [ξ] is renaming by their composite. *)
    intros xi' sigma a a' Ha. destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    set (zeta := fun n => xi' (xi n)).
    assert (G1 : cereg (cenv_ren xi' (cenv_shift sigma (cenv_ren xi rho))))
      by (apply cereg_ren, cereg_shift, cereg_ren, Gr).
    assert (G2 : cereg (cenv_ren zeta (cenv_shift sigma rho)))
      by (apply cereg_ren, cereg_shift, Gr).
    pose proof (ceenv_ren_comp xi' xi (cenv_shift sigma rho)) as E.
    pose proof (cper_ext _ _ _ _ _ _ _ _ _ G1 G2 E (seq_refl _)
      (comp_eq_refl a) (comp_eq_refl a') Ra Ra' Ha) as Ha0.
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G2) (cereg_ccons _ _ Ra G1)
      (ceenv_ccons _ _ _ _ (comp_eq_refl a) (ceenv_sym _ _ E)) (seq_refl _)
      (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_ren_comp xi' xi _)) (comp_eq_refl a))
      (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_ren_comp xi' xi _)) (comp_eq_refl a'))
      (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_ren _ _ Rc))) Ra)
      (creg_app _ _ (creg_ren _ _ (creg_shift _ _ (creg_ren _ _ Rc'))) Ra')
      (H zeta sigma a a' Ha0)).
  - destruct H as (H1 & H2 & N).
    split; [| split].
    + exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_ren _ _ Gr) (cereg_ren _ _ Gr) (ceenv_refl _)
        (seq_refl _) (comp_eq_ren_fst _ _) (comp_eq_ren_fst _ _) (creg_fst _ (creg_ren _ _ Rc))
        (creg_fst _ (creg_ren _ _ Rc')) (IHA _ _ _ _ xi Gr H1)).
    + assert (Gf : cereg (ccons (cfst c) rho))
        by (apply cereg_ccons; [apply creg_fst, Rc | exact Gr]).
      refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_ren _ _ Gf) _ _ (seq_refl _)
        (comp_eq_ren_snd _ _) (comp_eq_ren_snd _ _) (creg_snd _ (creg_ren _ _ Rc))
        (creg_snd _ (creg_ren _ _ Rc')) (IHB _ _ _ _ xi Gf H2)).
      * apply cereg_ccons; [apply creg_fst, creg_ren, Rc | apply cereg_ren, Gr].
      * intros [| k]; [apply comp_eq_ren_fst | apply comp_eq_refl].
    + (* A neutral reading of the renamed computation is the renaming of
         one of the computation, whose clause holds at the composite
         renaming. *)
      intros dd xi' sigma m A1 B1 rho1 delta1 e Hdd Hm a a' Ha.
      assert (Hx : exists cc, (cc = c \/ cc = c') /\ dd = cren xi cc /\ creg cc)
        by (destruct Hdd as [-> | ->];
            [exists c; exact (conj (or_introl eq_refl) (conj eq_refl Rc))
            | exists c'; exact (conj (or_intror eq_refl) (conj eq_refl Rc'))]).
      destruct Hx as (cc & Hcc & -> & Rcc).
      assert (Hn : exists rho0 e0, cc m sigma = RNe (TSigma A1 B1) rho0 delta1 e0).
      { unfold cren, vren in Hm. destruct (cc m sigma); try discriminate Hm.
        injection Hm as -> _ -> _. eexists _, _; reflexivity. }
      destruct Hn as (rho0 & e0 & Hm0).
      destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
      set (zeta := fun n => xi' (xi n)).
      assert (G1 : cereg (cenv_ren xi' (cenv_shift sigma (cenv_ren xi rho))))
        by (apply cereg_ren, cereg_shift, cereg_ren, Gr).
      assert (G2 : cereg (cenv_ren zeta (cenv_shift sigma rho)))
        by (apply cereg_ren, cereg_shift, Gr).
      pose proof (ceenv_ren_comp xi' xi (cenv_shift sigma rho)) as E.
      pose proof (cper_ext _ _ _ _ _ _ _ _ _ G1 G2 E (seq_refl _)
        (comp_eq_refl a) (comp_eq_refl a') Ra Ra' Ha) as Ha0.
      assert (En : ceenv (cenv_ren zeta (cne_env cc sigma))
        (cenv_ren xi' (cne_env (cren xi cc) sigma))).
      { intros k. eapply comp_eq_trans; [apply comp_eq_sym, (ceenv_ren_comp xi' xi _ k) |].
        apply comp_eq_ren, comp_eq_sym, ceenv_cne_ren. }
      exact (cteq_ext _ _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra G2) (cereg_ccons _ _ Ra G1)
        (cereg_ccons _ _ Ra' (cereg_ren _ _ (cereg_cne _ _ Rcc)))
        (cereg_ccons _ _ Ra' (cereg_ren _ _ (cereg_cne _ _ (creg_ren _ _ Rcc))))
        (ceenv_ccons _ _ _ _ (comp_eq_refl a) (ceenv_sym _ _ E)) (seq_refl _)
        (ceenv_ccons _ _ _ _ (comp_eq_refl a') En) (seq_refl _)
        (N cc zeta sigma m A1 B1 rho0 delta1 e0 Hcc Hm0 a a' Ha0)).
  - destruct H as (P & E0 & E0' & E1 & E1').
    (* An endpoint, renamed by [ξ], is the endpoint of the renamed type. *)
    assert (Q : forall t c r, creg c ->
      cper A rho (dscons r delta) (cpapp c r) (ceval t rho delta) ->
      cper A (cenv_ren xi rho) (dscons r delta) (cpapp (cren xi c) r)
        (ceval t (cenv_ren xi rho) delta)).
    { intros t c0 r R0 E.
      exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_ren _ _ Gr) (cereg_ren _ _ Gr)
        (ceenv_refl _) (seq_refl _) (comp_eq_ren_papp _ _ _) (comp_eq_ren_eval _ _ _ _)
        (creg_papp _ _ (creg_ren _ _ R0)) (creg_eval _ _ _ (cereg_ren _ _ Gr))
        (IHA _ _ _ _ xi Gr E)). }
    split; [| split; [apply (Q _ _ d0 Rc E0) | split; [apply (Q _ _ d0 Rc' E0')
      | split; [apply (Q _ _ d1 Rc E1) | apply (Q _ _ d1 Rc' E1')]]]].
    intros sigma r.
    exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr))
      (cereg_shift _ _ (cereg_ren _ _ Gr)) (ceenv_refl _) (seq_refl _)
      (comp_eq_ren_papp _ _ _) (comp_eq_ren_papp _ _ _)
      (creg_papp _ _ (creg_shift _ _ (creg_ren _ _ Rc)))
      (creg_papp _ _ (creg_shift _ _ (creg_ren _ _ Rc')))
      (IHA _ _ _ _ xi (cereg_shift _ _ Gr) (P sigma r))).
  - (* A Glue type: on its cofibration by its [T]; off it, by [unglue]
       renamed, and at later stages by [T], renaming commuting with
       shifting. *)
    cbn [cper] in H |- *.
    destruct (decide [] (csubst delta a)); [exact (IHT _ _ _ _ xi Gr H) |].
    destruct H as (H1 & H2); split.
    + exact (cper_ext _ _ _ _ _ _ _ _ _ (cereg_ren _ _ Gr) (cereg_ren _ _ Gr) (ceenv_refl _)
        (seq_refl _) (comp_eq_ren_unglue _ _ _ _ _ _) (comp_eq_ren_unglue _ _ _ _ _ _)
        (creg_unglue _ _ _ _ _ (creg_eval _ _ _ (cereg_ren _ _ Gr)) (creg_ren _ _ Rc))
        (creg_unglue _ _ _ _ _ (creg_eval _ _ _ (cereg_ren _ _ Gr)) (creg_ren _ _ Rc'))
        (IHB _ _ _ _ xi Gr H1)).
    + intros sigma Hs; exact (IHT _ _ _ _ xi (cereg_shift _ _ Gr) (H2 sigma Hs)).
  - (* cper at the circle *)
    intros sigma; exact (cs1_ren xi _ _ (H sigma)).
Qed.
