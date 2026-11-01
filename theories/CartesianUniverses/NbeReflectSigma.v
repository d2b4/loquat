(** Reflection in C4's completeness model at [Σ] (C4's Norm, parts
    (n3d7b3c3c1) and (n3d7b3c4c2b1), docs/plans/c4-norm.md), from
    reflection at its domain and its family; the projections of
    neutral pairs are read in NbeNePair.v, and the neutral-pair clause
    of [teq_sigma] in NbeSigmaClause.v, and its conjunct on second
    projections at related first projections in NbeSigmaSndAt.v.

    Source: Written here, following C3's NbeGlueSigma.v
    (CartesianCircle), whose [crefl_sigma] it restates. Departure: C3's
    statements at a type take every closure equal to it; C4's are at a
    derivation of [teq_] at [Σ], from the statements at its premises,
    reflection at the family under every renaming and stage included,
    which the clause and the conjunct need. C3's relation at Σ asks no
    such conjunct (decision of 2026-11-01 on what [cagree] asks).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSigmaSndAt, CartesianUniverses.NbeRbSigma,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbePerCof, CartesianUniverses.NbeShiftLaws.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbePerExt NbePerSym NbePerCof NbeShiftLaws.
From Loquat.CartesianUniverses Require Export NbeSigmaSndAt NbeRbSigma.

Section Sigma.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

(** * Reflection at [Σ] *)

Lemma crefl_sigma A B rho delta A' B' rho' delta' (RA0 : crel) (RB0 : comp -> comp -> crel)
  (RA : (nat -> nat) -> stage -> crel) (RB : (nat -> nat) -> stage -> comp -> comp -> crel) R :
  cereg rho -> cereg rho' ->
  teq_ l U A rho delta A' rho' delta' RA0 ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
       B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta') (RB xi sigma a a')) ->
  releq R (fun c c' => creg c /\ creg c' /\ RA0 (cfst c) (cfst c') /\
    RB0 (cfst c) (cfst c') (csnd c) (csnd c') /\
    (forall d xi sigma m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
      d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
      forall a a', RA xi sigma a a' -> forall e', nterm e' ->
      RB xi sigma a a'
        (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) e')
        (creflect B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1 e')) /\
    forall d xi sigma a, d = c \/ d = c' ->
      RA xi sigma a (cfst (cren xi (comp_shift sigma d))) ->
      RB xi sigma a (cfst (cren xi (comp_shift sigma d)))
        (csnd_at (cren xi (comp_shift sigma d)) a) (csnd (cren xi (comp_shift sigma d)))) ->
  crefl_at l U A rho delta RA0 ->
  (forall a a', RA0 a a' -> crefl_at l U B (ccons a rho) delta (RB0 a a')) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     crefl_at l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a')) ->
  crefl_at l U (TSigma A B) rho delta R.
Proof.
  intros Gr Gr' DA0 DA DB HR FA0 FB0 FB c c' Rc Rc' H.
  assert (Gs : forall tau, cereg (cenv_shift tau rho)) by (intros; apply cereg_shift, Gr).
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DA0 (cereg_mono _ Gr) (cereg_mono _ Gr'))
    as (_ & Sy & Tr).
  assert (P1 : RA0 (cfst c) (cfst c')).
  { apply FA0; [apply creg_fst, Rc | apply creg_fst, Rc' |].
    intros tau; destruct (H tau) as [(e & _ & N & N') | (R2 & D2 & Q2)].
    - left; exists (fst e).
      split; [split; [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate] |].
      split; apply (cneu_fst l U _ B); assumption.
    - right; exact (teq_sigma_fst_self l U U_creg U_ext _ _ _ _ tau c c' _ Gr Rc Rc' D2 Q2). }
  pose proof (Tr _ _ _ P1 (Sy _ _ P1)) as P11.
  assert (P2 : RB0 (cfst c) (cfst c') (csnd c) (csnd c')).
  { apply (FB0 _ _ P1); [apply creg_snd, Rc | apply creg_snd, Rc' |].
    intros tau; destruct (H tau) as [(e & _ & N & N') | (R2 & D2 & Q2)].
    - left; exists (snd e).
      split; [split; [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate] |].
      assert (G0 : cereg (ccons (comp_shift tau (cfst c)) (cenv_shift tau rho)))
        by (apply cereg_ccons; [apply creg_shift, creg_fst, Rc | apply Gs]).
      assert (G1 : cereg (cenv_shift tau (ccons (cfst c) rho)))
        by (apply cereg_shift, cereg_ccons; [apply creg_fst, Rc | exact Gr]).
      split; refine (cneu_ext l U U_creg U_ext _ _ _ _ _ _ _ _ G0 G1 (ceenv_sym _ _ (ceenv_shift_ccons _ _ _))
                       (seq_refl _) _); apply (cneu_snd l U A); try assumption; intros Y rY dY RY DY MY.
      + exact (teq_rel_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ tau _ _ _ _ Gr Gr' DA0 P11 DY MY).
      + exact (teq_rel_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ tau _ _ _ _ Gr Gr' DA0 P1 DY MY).
    - right; exact (teq_sigma_snd_self l U U_creg U_per U_ext _ _ _ _ tau c c' _ Gr Rc Rc' D2 Q2). }
  apply HR; split; [exact Rc | split; [exact Rc' | split; [exact P1 | split; [exact P2 | split]]]].
  - intros dd xi sigma m A1 B1 rho1 delta1 e Hdd E a a' Ha e' He.
    assert (Rdd : creg dd) by (destruct Hdd as [-> | ->]; assumption).
    destruct (H sigma) as [(e0 & _ & N & N') | (R2 & D2 & Q2)].
    + destruct Hdd as [-> | ->];
        [exact (clause_cneu l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DA DB FB _ _ _ _ _ _ _ _ _ _ _ _ _ Rc N E Ha He)
        | exact (clause_cneu l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DA DB FB _ _ _ _ _ _ _ _ _ _ _ _ _ Rc' N' E Ha He)].
    + pose proof (cereg_mono _ (Gs sigma)) as Ms.
      destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 Ms Ms) as (_ & Sy2 & Tr2).
      assert (Qd : R2 (comp_shift sigma dd) (comp_shift sigma dd))
        by (destruct Hdd as [-> | ->]; [exact (Tr2 _ _ _ Q2 (Sy2 _ _ Q2)) | exact (Tr2 _ _ _ (Sy2 _ _ Q2) Q2)]).
      exact (clause_rcof l U U_creg U_ext U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DA DB _ _ _ _ _ _ _ _ _ _ _ _ _ _
               Rdd (creg_shift _ _ Rdd) D2 Qd (rcof_shift_id _ _ Rdd) E Ha He).
  - intros dd xi sigma a Hdd Ha.
    assert (Rdd : creg dd) by (destruct Hdd as [-> | ->]; assumption).
    assert (RD : creg (cren xi (comp_shift sigma dd))) by (apply creg_ren, creg_shift, Rdd).
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DA xi sigma) _ _ Ha) as (Ra & Rf).
    assert (Gx : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, Gr).
    assert (Gx' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, Gr').
    pose proof (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DA xi sigma) (cereg_mono _ Gx)
                         (cereg_mono _ Gx'))) as (SyA & TrA).
    pose proof (TrA _ _ _ Ha (SyA _ _ Ha)) as Haa.
    apply (FB xi sigma _ _ Ha); [apply creg_snd_at; [exact RD | exact Ra] | apply creg_snd, RD |].
    intros tau.
    pose proof (Gs (dcomp tau sigma)) as Gts.
    assert (Gs' : cereg (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))) by (apply cereg_ren, Gts).
    assert (G0 : cereg (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))))
      by (apply cereg_ccons; [apply creg_shift, Ra | exact Gs']).
    assert (G0' : cereg (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
      by (apply cereg_shift, cereg_ccons; [exact Ra | exact Gx]).
    assert (E : ceenv (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
                  (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
      by (intros [| k]; [apply comp_eq_refl | apply (ceenv_ren_shift xi tau sigma rho Gr)]).
    pose proof (dcomp_assoc tau sigma delta) as Hd.
    pose proof (cereg_mono _ (cereg_ren xi _ (cereg_shift (dcomp tau sigma) _ Gr'))) as Ms'.
    pose proof (teq_arg_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ xi sigma tau _ _ Gr Gr' DA Ha _ _ _ _
                  (DA xi (dcomp tau sigma)) Ms') as Hat.
    pose proof (teq_arg_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ xi sigma tau _ _ Gr Gr' DA Haa _ _ _ _
                  (DA xi (dcomp tau sigma)) Ms') as Haat.
    destruct (H (dcomp tau sigma)) as [(e & _ & N & N') | (R2 & D2 & Q2)].
    + (* The pair reads a neutral there: both second projections read
         the renamed neutral's. *)
      left; exists (snd (tm_ren xi e)).
      split; [split; [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate] |].
      assert (Nd : cneu l U (TSigma A B) (cenv_shift (dcomp tau sigma) rho) (dcomp (dcomp tau sigma) delta) dd
                     (dcomp tau sigma) e) by (destruct Hdd as [-> | ->]; assumption).
      split; refine (cneu_ext l U U_creg U_ext _ _ _ _ _ _ _ _ G0 G0' E Hd _).
      * exact (snd_at_cneu l U U_creg U_ext _ _ _ _ _ _ _ _ Gr DA sigma tau dd e xi a a Rdd Ra Haat Nd).
      * exact (snd_at_cneu l U U_creg U_ext _ _ _ _ _ _ _ _ Gr DA sigma tau dd e xi a _ Rdd (creg_fst _ RD)
                 Hat Nd).
    + (* The pair is related to itself there: so are its second projections. *)
      right.
      pose proof (cereg_mono _ Gts) as Ms.
      destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 Ms Ms) as (_ & Sy2 & Tr2).
      assert (Qd : R2 (comp_shift (dcomp tau sigma) dd) (comp_shift (dcomp tau sigma) dd))
        by (destruct Hdd as [-> | ->]; [exact (Tr2 _ _ _ Q2 (Sy2 _ _ Q2)) | exact (Tr2 _ _ _ (Sy2 _ _ Q2) Q2)]).
      destruct (snd_at_rel l U U_creg U_ext _ _ _ _ _ _ _ _ Gr DA sigma tau dd R2 xi a Rdd Ra D2 Qd Haat Hat)
        as (R' & D' & P').
      destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ D' G0 G0) as (Mv & X).
      exists R'; split; [apply Mv; first [exact G0' | exact E | exact Hd] |].
      refine (X _ _ _ _ P' (comp_eq_refl _) (comp_eq_refl _) _ _).
      * apply creg_shift, creg_snd_at; [exact RD | exact Ra].
      * apply creg_shift, creg_snd, RD.
Qed.

End Sigma.

(** * Examples *)

(** Reflection at a [Σ] type reads, with one unit of fuel, as the
    neutral pair at that closure. *)
Example reflect_sigma_one rho delta e :
  reflect 1 (TSigma TBool TBool) rho delta e = RNe (TSigma TBool TBool) rho delta e.
Proof. reflexivity. Qed.
