(** Gluing in C4's completeness model at [Σ] (C4's Norm, parts
    (n3d7b3c3c2a), (n3d7b3c3c2b), (n3d7b3c4c2b2a) and (n3d7b3c4c2b2b),
    docs/plans/c4-norm.md): the first projections of a computation
    glued at [Σ], and gluing at [Σ] ([cglue_sigma]), over the relation
    with its conjunct on second projections at related first
    projections, which NbeSigmaGlueSnd.v proves of the glued
    computation from gluing at the family under every renaming and
    stage.

    Source: Written here, following C3's NbeGlueSigma.v
    (CartesianCircle), whose [cglue_sigma] it restates. Departures:
    - C3's statements at a type take every closure equal to it; C4's
      are at a derivation of [teq_] at [Σ], from the statements at its
      domain and family. The family's relation at the glued first
      projection is moved to the one at the fixed computation's by
      [fam_irrel].
    - C3's gluing tells a related computation that reads a neutral pair
      from other readings, and relates the second projections of the
      first as neutrals at the families its clause holds. In C4, the
      second projection of the glued computation agrees at a stage
      with the witness's at the glued first projection ([csnd_at]),
      which the relation at [Σ] relates to the witness's own
      ([teq_sigma_snd_at_self]), so no case reads a neutral pair's
      family (decision of 2026-11-01 on what [cagree] asks).
    - C3's relation at Σ asks no conjunct on second projections at
      related first projections; the glued computation's is proved
      by gluing at the family under every renaming and stage
      ([cglue_sigma_snd_at]), so [cglue_sigma] asks that gluing, and
      the relation at the universes to respect renamings.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSigmaGlueSnd, CartesianUniverses.NbePerExt,
    CartesianUniverses.NbePerCof, CartesianUniverses.NbePerSym, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import NbePerExt NbePerCof NbePerSym.
From Loquat.CartesianUniverses Require Export NbeSigmaGlueSnd.

Section Sigma.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).
Hypothesis U_ren : forall j, j < l -> forall xi c c', U j c c' -> U j (cren xi c) (cren xi c').

(** * The first projections of a glued computation *)

(** A computation that agrees, at every stage, with one related to the
    shifted [d] at the [Σ] type has first projection related to [d]'s,
    by gluing at the domain. *)
Lemma cglue_sigma_fst A B rho delta (RA0 : crel) c d : cereg rho -> creg c -> creg d ->
  RA0 (cfst d) (cfst d) -> cglue_at l U A rho delta RA0 ->
  (forall sigma, exists x R',
     teq_ l U (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta)
       (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
     R' x (comp_shift sigma d) /\ cagree l U (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta) c sigma x) ->
  RA0 (cfst c) (cfst d).
Proof.
  intros Gr Rc Rd Hd GA H.
  apply GA; [apply creg_fst, Rc | exact Hd |].
  intros sigma; destruct (H sigma) as (x & R2 & D2 & Px & Ax).
  pose proof (cereg_shift sigma _ Gr) as Gs.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
  destruct (teq_sigma_rel l U _ _ _ _ _ _ _ _ _ D2) as (RA2 & RB2 & TA & _ & HP).
  exists (cfst x), RA2; split; [exact TA | split].
  - apply (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ TA Gs Gs) _ _ _ _ (proj1 (HP _ _ Px)));
      first [apply comp_eq_refl | apply comp_eq_sym, comp_eq_shift_fst
            | apply creg_fst, Rx | apply creg_shift, creg_fst, Rd].
  - destruct Ax as [Ax | (e & N & Nx)].
    + left; apply rcof_fst; [intros m m' Hl; apply (proj1 Rc), Hl
                            | intros m m' Hl; apply (proj1 Rx), Hl | exact Ax].
    + right; exists (fst e); split; apply (cneu_fst l U _ B); assumption.
Qed.

(** * Gluing at [Σ] *)

Lemma cglue_sigma A B rho delta A' B' rho' delta' (RA0 : crel) (RB0 : comp -> comp -> crel)
  (RA : (nat -> nat) -> stage -> crel) (RB : (nat -> nat) -> stage -> comp -> comp -> crel) R :
  cereg rho -> cereg rho' ->
  teq_ l U A rho delta A' rho' delta' RA0 ->
  (forall a a', RA0 a a' -> teq_ l U B (ccons a rho) delta B' (ccons a' rho') delta' (RB0 a a')) ->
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
  (forall xi sigma a a', RA xi sigma a a' ->
     crefl_at l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a')) ->
  cglue_at l U A rho delta RA0 ->
  (forall a a', RA0 a a' -> cglue_at l U B (ccons a rho) delta (RB0 a a')) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     cglue_at l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a')) ->
  cglue_at l U (TSigma A B) rho delta R.
Proof.
  intros Gr Gr' DA0 DB0 DA DB HR FB GA GB GBr c d Rc Hd H.
  pose proof Hd as Hd'; apply HR in Hd' as (_ & Rd & Hd1 & Hd2 & Hd3 & Hd4).
  assert (Gs : forall tau, cereg (cenv_shift tau rho)) by (intros; apply cereg_shift, Gr).
  pose proof (cereg_mono _ Gr) as Mr. pose proof (cereg_mono _ Gr') as Mr'.
  pose proof (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DA0 Mr Mr')) as PA0.
  assert (CA0 : forall a a', RA0 a a' -> creg a /\ creg a')
    by (intros a a' Ha; exact (teq_creg l U U_creg _ _ _ _ _ _ _ DA0 _ _ Ha)).
  assert (MB : forall a a', RA0 a a' -> cenv_mono (ccons a rho) /\ cenv_mono (ccons a' rho'))
    by (intros a a' Ha; destruct (CA0 _ _ Ha) as (Ca & Ca');
        split; apply cmono_ccons; (assumption || apply creg_mono; assumption)).
  pose proof (cglue_sigma_fst _ _ _ _ _ _ _ Gr Rc Rd Hd1 GA H) as P1.
  assert (P2 : RB0 (cfst c) (cfst d) (csnd c) (csnd d)).
  { apply (GB _ _ P1); [apply creg_snd, Rc | |].
    { refine (proj1 (fam_irrel l U U_creg _ _ _ _ _ _ _ _ PA0 CA0 Mr Mr' DB0 _ _ _ _ _ Hd1 P1
                       (proj1 PA0 _ _ P1) _ _) Hd2).
      intros a a' Ha; exact (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DB0 _ _ Ha)
                                      (proj1 (MB _ _ Ha)) (proj2 (MB _ _ Ha)))). }
    intros sigma; destruct (H sigma) as (x & R2 & D2 & Px & Ax).
    pose proof (Gs sigma) as Gs0. pose proof (cereg_mono _ Gs0) as Ms.
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
    destruct (teq_sigma_rel l U _ _ _ _ _ _ _ _ _ D2) as (RA2 & RB2 & TA & TB & HP).
    destruct (HP _ _ Px) as (Px1 & Px2).
    pose proof (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ TA Ms Ms)) as PA2.
    destruct PA2 as (Sy2 & Tr2).
    destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ TA Gs0 Gs0) as (_ & XA).
    set (a0 := comp_shift sigma (cfst c)).
    assert (Ra0 : creg a0) by (apply creg_shift, creg_fst, Rc).
    assert (Hc0 : RA2 a0 (comp_shift sigma (cfst d)))
      by exact (teq_rel_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ sigma _ _ _ _ Gr Gr' DA0 P1 TA Ms).
    pose proof (Tr2 _ _ _ Hc0 (Sy2 _ _ Hc0)) as Hcc.
    assert (Hxd : RA2 (cfst x) (comp_shift sigma (cfst d))).
    { apply (XA _ _ _ _ Px1); first [apply comp_eq_refl | apply comp_eq_sym, comp_eq_shift_fst
                                    | apply creg_fst, Rx | apply creg_shift, creg_fst, Rd]. }
    pose proof (Tr2 _ _ _ Hxd (Sy2 _ _ Hc0)) as Hxc.
    assert (Hcx : RA2 a0 (comp_shift dvar (cfst x))).
    { apply (XA _ _ _ _ (Sy2 _ _ Hxc)); first [apply comp_eq_refl | apply comp_eq_sym, comp_eq_shift_dvar, creg_fst, Rx
                                             | apply creg_shift, creg_fst, Rx | exact Ra0]. }
    (* The family at the shifted first projection of [c]. *)
    assert (MB2 : forall a a', RA2 a a' -> cenv_mono (ccons a (cenv_shift sigma rho)) /\
                                          cenv_mono (ccons a' (cenv_shift sigma rho))).
    { intros a a' Ha; destruct (teq_creg l U U_creg _ _ _ _ _ _ _ TA _ _ Ha) as (Ca & Ca').
      split; apply cmono_ccons; (assumption || apply creg_mono; assumption). }
    assert (G0 : cereg (ccons a0 (cenv_shift sigma rho))) by (apply cereg_ccons; assumption).
    assert (G1 : cereg (cenv_shift sigma (ccons (cfst c) rho)))
      by (apply cereg_shift, cereg_ccons; [apply creg_fst, Rc | exact Gr]).
    pose proof (ceenv_sym _ _ (ceenv_shift_ccons sigma (cfst c) rho)) as E.
    destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (TB _ _ Hcc) G0 G0) as (Mv & X).
    (* The second projection of [c] at [σ] agrees with [x]'s at [a0],
       which the conjunct of [teq_sigma] relates to [x]'s own. *)
    pose proof (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 Ms Ms)) as (SyS & TrS).
    pose proof (TrS _ _ _ Px (SyS _ _ Px)) as Pxx.
    assert (Hca : RA2 a0 (comp_shift dvar a0)).
    { apply (XA _ _ _ _ Hcc); first [apply comp_eq_refl | apply comp_eq_sym, comp_eq_shift_dvar, Ra0
                                    | apply creg_shift, Ra0 | exact Ra0]. }
    assert (HY : forall b, RA2 a0 b -> forall Y rY dY RY,
               teq_ l U A (cenv_shift sigma rho) (dcomp sigma delta) Y rY dY RY -> cenv_mono rY -> RY a0 b)
      by (intros b Hb Y rY dY RY DY MY;
          exact (proj1 (teq_irrel l U _ _ _ _ _ _ _ U_creg TA Ms l U _ _ _ _ DY MY
                          (fun j _ _ => releq_refl _) _ _) Hb)).
    destruct (teq_sigma_snd_at_self l U U_creg U_ext _ _ _ _ _ x a0 Gs0 Rx D2 Pxx (HY _ Hcc)
                (HY _ (Sy2 _ _ Hxc))) as (RB4 & DB4 & PB4).
    pose proof (MB2 _ _ Hcc) as (M0 & M0').
    pose proof (proj1 (teq_irrel l U _ _ _ _ _ _ _ U_creg DB4 M0 l U _ _ _ _ (TB _ _ Hcc) M0'
                         (fun j _ _ => releq_refl _) _ _) PB4) as PB5.
    pose proof (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (TB _ _ Hcc) M0 M0')) as (SyB & TrB).
    exists (csnd_at x a0), (RB2 a0 a0); split; [apply Mv; first [exact G1 | exact E | apply seq_refl] |].
    split.
    - apply (TrB _ _ _ PB5).
      refine (X _ _ _ _ (proj1 (fam_irrel l U U_creg _ _ _ _ _ _ _ _ (conj Sy2 Tr2)
                 (fun a a' Ha => teq_creg l U U_creg _ _ _ _ _ _ _ TA _ _ Ha) Ms Ms TB _
                 _ _ _ _ Px1 Hcc Hxc _ _) Px2) _ _ _ _).
      + intros a a' Ha; exact (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (TB _ _ Ha)
                                         (proj1 (MB2 _ _ Ha)) (proj2 (MB2 _ _ Ha)))).
      + apply comp_eq_refl.
      + apply comp_eq_sym, comp_eq_shift_snd, Rd.
      + apply creg_snd, Rx.
      + apply creg_shift, creg_snd, Rd.
    - refine (cagree_ext l U U_creg U_ext _ _ _ _ _ _ _ _ G0 G1 E (seq_refl _) _).
      pose proof (creg_fst _ Rc) as Rfc.
      destruct Ax as [Ax | (e & N & Nx)].
      + left; apply rcof_snd; [intros m m' Hl; apply (proj1 Rc), Hl
                              | intros m m' Hl; apply (proj1 Rx), Hl | | | exact Ax].
        * intros m m' Hl s; eapply rle_trans; [apply (proj1 Rfc), Hl |].
          apply (proj1 (rrel_req _ _ (proj2 Rfc m' _ _ (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_id_r s))
                                                          (seq_refl _))))).
        * intros m m' Hl s; eapply rle_trans; [apply (proj1 Rfc), Hl |].
          apply (proj1 (rrel_req _ _ (proj2 Rfc m' _ _ (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl _))))).
      + right; exists (snd e); split.
        * apply (cneu_snd l U A); [exact Rc | exact N | exact (HY _ Hcc)].
        * apply (cneu_snd_b l U A); [exact Rx | exact Ra0 | exact Nx | exact (HY _ Hca)]. }
  apply HR; split; [exact Rc | split; [exact Rd | split; [exact P1 | split; [exact P2 | split]]]].
  2:{ intros dd xi sigma a Hdd Ha.
      destruct Hdd as [-> | ->]; [| exact (Hd4 d xi sigma a (or_introl eq_refl) Ha)].
      refine (cglue_sigma_snd_at l U U_creg U_per U_ext U_shift U_ren _ _ _ _ _ _ _ _ _ _ Gr Gr' DA DB _ _ _ _
                xi sigma a DA0 DB0 Rc Rd P1 P2 (fun xi' s a0 => Hd4 d xi' s a0 (or_introl eq_refl)) H GBr Ha). }
  intros dd xi sigma m A1 B1 rho1 delta1 e Hdd E a a' Ha e' He.
  destruct Hdd as [-> | ->];
    [| exact (Hd3 d xi sigma m A1 B1 rho1 delta1 e (or_introl eq_refl) E a a' Ha e' He)].
  destruct (H sigma) as (x & R2 & D2 & Px & [Ax | (e0 & N & Nx)]).
  - destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
    pose proof (cereg_mono _ (Gs sigma)) as Ms.
    destruct (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 Ms Ms)) as (Sy2 & Tr2).
    exact (clause_rcof l U U_creg U_ext U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DA DB _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rc Rx D2
             (Tr2 _ _ _ Px (Sy2 _ _ Px)) Ax E Ha He).
  - exact (clause_cneu l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DA DB FB
             _ _ _ _ _ _ _ _ _ _ _ _ _ Rc N E Ha He).
Qed.

End Sigma.

(** * Examples *)

(** A regular computation agrees at a stage with itself shifted by it. *)
Example cagree_shift_refl l U A rho delta c sigma : creg c ->
  cagree l U A rho delta c sigma (comp_shift sigma c).
Proof. intros Rc; left; apply rcof_shift_id, Rc. Qed.
