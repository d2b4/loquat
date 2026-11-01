(** The motive of C4's completeness model at [Π] and [Σ] (C4's Norm,
    part (n3d7b3d3b), docs/plans/c4-norm.md): the statements at a
    [Π] or [Σ] type ([cstat]) from the statements at the premises of
    [teq_pi] or [teq_sigma]. Readback at a second derivation from the
    type takes the derivation's premises by inversion at its right
    closure's head, whose relations at the domain equal the first's by
    [teq_irrel].

    Source: Written here, after NbeStat.v; no external source.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeStat, CartesianUniverses.NbeReflectPi,
    CartesianUniverses.NbeReflectSigma, CartesianUniverses.NbeSigmaGlue,
    CartesianUniverses.NbePerIrrel, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbePerCof, Stdlib.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbePerIrrel NbePerSym NbePerExt NbePerCof NbeReflectPi NbeReflectSigma NbeSigmaGlue.
From Loquat.CartesianUniverses Require Export NbeStat.

Section StatPi.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).
Hypothesis U_ren : forall j, j < l -> forall xi c c', U j c c' -> U j (cren xi c) (cren xi c').

(** Reflection at a relation equal to one with reflection. *)
Lemma crefl_at_releq A rho delta R R' : releq R R' -> crefl_at l U A rho delta R -> crefl_at l U A rho delta R'.
Proof. intros E F c c' Rc Rc' H; apply E, F; assumption. Qed.

(** * The motive at [Π] *)

Lemma cstat_pi A B rho delta A' B' rho' delta' (RA : (nat -> nat) -> stage -> crel)
  (RB : (nat -> nat) -> stage -> comp -> comp -> crel) R : cereg rho -> cereg rho' ->
  (forall xi sigma,
     teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
       A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma)) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
       B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta') (RB xi sigma a a')) ->
  releq R (fun c c' => creg c /\ creg c' /\
    forall xi sigma a a', RA xi sigma a a' ->
      RB xi sigma a a' (capp (cren xi (comp_shift sigma c)) a)
        (capp (cren xi (comp_shift sigma c')) a')) ->
  (forall xi sigma, cstat l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     cstat l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a')) ->
  cstat l U (TPi A B) rho delta R.
Proof.
  intros Gr Gr' DA DB HR SA SB.
  assert (Gx : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma rho)))
    by (intros; apply cereg_ren, cereg_shift, Gr).
  assert (FA : forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma))
    by (intros xi sigma; exact (proj1 (SA xi sigma))).
  assert (BA : forall xi sigma, crb_every l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
    by (intros xi sigma; exact (proj2 (proj2 (proj2 (SA xi sigma))))).
  split; [refine (crefl_pi l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ RA RB R Gr Gr' DA HR _ _) |].
  { intros xi sigma Y rY dY RY D G; exact (proj1 (BA xi sigma _ _ _ _ D G)). }
  { intros xi sigma a a' Ha; exact (proj1 (SB xi sigma a a' Ha)). }
  split; [refine (cglue_pi l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ RA RB R Gr Gr' DA DB HR _ _) |].
  { intros xi sigma Y rY dY RY D G; exact (proj1 (BA xi sigma _ _ _ _ D G)). }
  { intros xi sigma a a' Ha; exact (proj1 (proj2 (SB xi sigma a a' Ha))). }
  split; [refine (cdef_pi l U U_creg U_per U_ext U_shift _ _ _ _ _ _ RA RB R Gr Gr' DA HR FA _) |].
  { intros xi sigma a a' Ha; exact (proj1 (proj2 (proj2 (SB xi sigma a a' Ha)))). }
  apply (crb_every_head l U U_creg); [exact I |]; intros Y rY dY RY D G Hh.
  destruct (teq_pi_head l U _ _ _ _ _ _ _ _ D Hh) as (A2 & B2 & ->).
  inversion D as [| | | ? ? ? ? ? ? ? ? RA2 RB2 ? DA2 DB2 HR2 | | | | | | | |]; subst.
  assert (Gy : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma rY)))
    by (intros; apply cereg_ren, cereg_shift, G).
  assert (EA : forall xi sigma, releq (RA xi sigma) (RA2 xi sigma)).
  { intros xi sigma.
    exact (teq_irrel l U _ _ _ _ _ _ _ U_creg (DA xi sigma) (cereg_mono _ (Gx xi sigma))
             l U _ _ _ _ (DA2 xi sigma) (cereg_mono _ (Gy xi sigma)) (fun j _ _ => releq_refl _)). }
  assert (FA2 : forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA2 xi sigma))
    by (intros xi sigma; exact (crefl_at_releq _ _ _ _ _ (EA xi sigma) (FA xi sigma))).
  assert (BB : forall xi sigma a a', RA2 xi sigma a a' ->
    crb_at B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
      B2 (ccons a' (cenv_ren xi (cenv_shift sigma rY))) (dcomp sigma dY) (RB2 xi sigma a a') /\
    crbty_at B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
      B2 (ccons a' (cenv_ren xi (cenv_shift sigma rY))) (dcomp sigma dY)).
  { intros xi sigma a a' Ha.
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DA2 xi sigma) _ _ Ha) as (_ & Ra').
    exact (proj2 (proj2 (proj2 (SB xi sigma a a' (proj2 (EA xi sigma _ _) Ha)))) _ _ _ _
             (DB2 xi sigma a a' Ha) (cereg_ccons _ _ Ra' (Gy xi sigma))). }
  split.
  - refine (crb_pi l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ RA2 RB2 RY Gr G DA2 HR2 FA2 _).
    intros xi sigma a a' Ha; exact (proj1 (BB xi sigma a a' Ha)).
  - refine (crbty_pi l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ RA2 Gr G DA2 FA2 _ _).
    + intros xi sigma; exact (proj2 (BA xi sigma _ _ _ _ (DA2 xi sigma) (Gy xi sigma))).
    + intros xi sigma a a' Ha; exact (proj2 (BB xi sigma a a' Ha)).
Qed.

(** * The motive at [Σ] *)

Lemma cstat_sigma A B rho delta A' B' rho' delta' (RA0 : crel) (RB0 : comp -> comp -> crel)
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
  cstat l U A rho delta RA0 ->
  (forall a a', RA0 a a' -> cstat l U B (ccons a rho) delta (RB0 a a')) ->
  (forall xi sigma, cstat l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma)) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     cstat l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a')) ->
  cstat l U (TSigma A B) rho delta R.
Proof.
  intros Gr Gr' DA0 DB0 DA DB HR (FA0 & GA0 & CA0 & BA0) SB0 SA SB.
  assert (Gx : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma rho)))
    by (intros; apply cereg_ren, cereg_shift, Gr).
  assert (FA : forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RA xi sigma))
    by (intros xi sigma; exact (proj1 (SA xi sigma))).
  assert (BA : forall xi sigma, crb_every l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
    by (intros xi sigma; exact (proj2 (proj2 (proj2 (SA xi sigma))))).
  split; [refine (crefl_sigma l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ RA0 RB0 RA RB R
                    Gr Gr' DA0 DA DB HR FA0 _ _) |].
  { intros a a' Ha; exact (proj1 (SB0 a a' Ha)). }
  { intros xi sigma a a' Ha; exact (proj1 (SB xi sigma a a' Ha)). }
  split; [refine (cglue_sigma l U U_creg U_per U_ext U_shift U_cof U_ren _ _ _ _ _ _ _ _ RA0 RB0 RA RB R
                    Gr Gr' DA0 DB0 DA DB HR _ GA0 _ _) |].
  { intros xi sigma a a' Ha; exact (proj1 (SB xi sigma a a' Ha)). }
  { intros a a' Ha; exact (proj1 (proj2 (SB0 a a' Ha))). }
  { intros xi sigma a a' Ha; exact (proj1 (proj2 (SB xi sigma a a' Ha))). }
  split; [exact (cdef_sigma RA0 RB0 R _ HR CA0) |].
  apply (crb_every_head l U U_creg); [exact I |]; intros Y rY dY RY D G Hh.
  destruct (teq_sigma_head l U _ _ _ _ _ _ _ _ D Hh) as (A2 & B2 & ->).
  inversion D as [| | | | ? ? ? ? ? ? ? ? RA2 RB2 RAr RBr ? DA2 DB2 DAr DBr _ HR2 | | | | | | |]; subst.
  assert (Gy : forall xi sigma, cereg (cenv_ren xi (cenv_shift sigma rY)))
    by (intros; apply cereg_ren, cereg_shift, G).
  assert (E0 : releq RA0 RA2)
    by exact (teq_irrel l U _ _ _ _ _ _ _ U_creg DA0 (cereg_mono _ Gr)
                l U _ _ _ _ DA2 (cereg_mono _ G) (fun j _ _ => releq_refl _)).
  assert (EA : forall xi sigma, releq (RA xi sigma) (RAr xi sigma)).
  { intros xi sigma.
    exact (teq_irrel l U _ _ _ _ _ _ _ U_creg (DA xi sigma) (cereg_mono _ (Gx xi sigma))
             l U _ _ _ _ (DAr xi sigma) (cereg_mono _ (Gy xi sigma)) (fun j _ _ => releq_refl _)). }
  assert (FAr : forall xi sigma, crefl_at l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) (RAr xi sigma))
    by (intros xi sigma; exact (crefl_at_releq _ _ _ _ _ (EA xi sigma) (FA xi sigma))).
  destruct (BA0 _ _ _ _ DA2 G) as (BA2 & TA2).
  split.
  - refine (crb_sigma _ _ _ _ _ _ _ _ RA2 RB2 RY _ Gr G HR2 BA2 _).
    intros a a' Ha.
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ DA2 _ _ Ha) as (_ & Ra').
    exact (proj1 (proj2 (proj2 (proj2 (SB0 a a' (proj2 (E0 _ _) Ha)))) _ _ _ _
             (DB2 a a' Ha) (cereg_ccons _ _ Ra' G))).
  - refine (crbty_sigma l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ RAr Gr G DAr FAr TA2 _).
    intros xi sigma a a' Ha.
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DAr xi sigma) _ _ Ha) as (_ & Ra').
    exact (proj2 (proj2 (proj2 (proj2 (SB xi sigma a a' (proj2 (EA xi sigma _ _) Ha)))) _ _ _ _
             (DBr xi sigma a a' Ha) (cereg_ccons _ _ Ra' (Gy xi sigma)))).
Qed.

End StatPi.
