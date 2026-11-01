(** Derivations at [Σ] in C4's completeness model (C4's Norm, part
    (n3d7b3c3c1), docs/plans/c4-norm.md): a derivation between [Σ]
    types read at its premises and at the projections of related
    computations, with its neutral-pair clause; a related pair moved to
    a later stage; and the first and second projections of computations
    related at a [Σ] type from a closure to itself.

    Source: Written here, following C3's NbeGlueSigma.v
    (CartesianCircle), whose [crefl_sigma] reads [cper] at [Σ] at the
    projections. Departure: C3's [cper] at [Σ] is a clause of a
    fixpoint on the type; C4's relation is the index of a derivation of
    [teq_], read here by inversion of [teq_sigma].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNePair, CartesianUniverses.NbePerExt,
    CartesianUniverses.NbePerShift, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbeShiftLaws.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbePerExt NbePerShift NbePerSym NbeShiftLaws.
From Loquat.CartesianUniverses Require Export NbeNePair.

Section Sigma.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').

(** * Derivations at [Σ] *)

(** A derivation between [Σ] types relates the projections of related
    computations, at its premises. *)
Lemma teq_sigma_rel A B rho delta A1 B1 rho1 delta1 R :
  teq_ l U (TSigma A B) rho delta (TSigma A1 B1) rho1 delta1 R ->
  exists RA0 RB0, teq_ l U A rho delta A1 rho1 delta1 RA0 /\
    (forall a a', RA0 a a' -> teq_ l U B (ccons a rho) delta B1 (ccons a' rho1) delta1 (RB0 a a')) /\
    forall c c', R c c' -> RA0 (cfst c) (cfst c') /\ RB0 (cfst c) (cfst c') (csnd c) (csnd c').
Proof.
  intros D; inversion D; subst.
  match goal with H : releq R _ |- _ => rename H into HR end.
  eexists; eexists; split; [eassumption | split; [eassumption |]].
  intros c c' Hc; apply HR in Hc; tauto.
Qed.

(** A derivation between [Σ] types relates its domains and its
    families' instances under every renaming and stage. *)
Lemma teq_sigma_fam A B rho delta A1 B1 rho1 delta1 R :
  teq_ l U (TSigma A B) rho delta (TSigma A1 B1) rho1 delta1 R ->
  exists (RA : (nat -> nat) -> stage -> crel) (RB : (nat -> nat) -> stage -> comp -> comp -> crel),
    (forall xi sigma,
       teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         A1 (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1) (RA xi sigma)) /\
    forall xi sigma a a', RA xi sigma a a' ->
      teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
        B1 (ccons a' (cenv_ren xi (cenv_shift sigma rho1))) (dcomp sigma delta1) (RB xi sigma a a').
Proof. intros D; inversion D; subst; eexists; eexists; split; eassumption. Qed.

(** A derivation between [Σ] types, with the neutral-pair clause of
    its relation. *)
Lemma teq_sigma_clause A B rho delta A1 B1 rho1 delta1 R :
  teq_ l U (TSigma A B) rho delta (TSigma A1 B1) rho1 delta1 R ->
  exists (RA : (nat -> nat) -> stage -> crel) (RB : (nat -> nat) -> stage -> comp -> comp -> crel),
    (forall xi sigma,
       teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         A1 (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1) (RA xi sigma)) /\
    (forall xi sigma a a', RA xi sigma a a' ->
      teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
        B1 (ccons a' (cenv_ren xi (cenv_shift sigma rho1))) (dcomp sigma delta1) (RB xi sigma a a')) /\
    forall c c', R c c' ->
      forall d xi sigma m A2 B2 rho2 delta2 e, d = c \/ d = c' ->
        d m sigma = RNe (TSigma A2 B2) rho2 delta2 e ->
        forall a a', RA xi sigma a a' -> forall e', nterm e' ->
        RB xi sigma a a'
          (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) e')
          (creflect B2 (ccons a' (cenv_ren xi (cne_env d sigma))) delta2 e').
Proof.
  intros D; inversion D; subst.
  match goal with H : releq R _ |- _ => rename H into HR end.
  eexists; eexists; split; [eassumption | split; [eassumption |]].
  intros c c' Hc; apply HR in Hc; tauto.
Qed.

(** A derivation between [Σ] types, with the conjunct of its relation
    on the second projections at related first projections. *)
Lemma teq_sigma_snd_at A B rho delta A1 B1 rho1 delta1 R :
  teq_ l U (TSigma A B) rho delta (TSigma A1 B1) rho1 delta1 R ->
  exists (RA : (nat -> nat) -> stage -> crel) (RB : (nat -> nat) -> stage -> comp -> comp -> crel),
    (forall xi sigma,
       teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
         A1 (cenv_ren xi (cenv_shift sigma rho1)) (dcomp sigma delta1) (RA xi sigma)) /\
    (forall xi sigma a a', RA xi sigma a a' ->
      teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
        B1 (ccons a' (cenv_ren xi (cenv_shift sigma rho1))) (dcomp sigma delta1) (RB xi sigma a a')) /\
    forall c c', R c c' ->
      forall d xi sigma a, d = c \/ d = c' ->
        RA xi sigma a (cfst (cren xi (comp_shift sigma d))) ->
        RB xi sigma a (cfst (cren xi (comp_shift sigma d)))
          (csnd_at (cren xi (comp_shift sigma d)) a) (csnd (cren xi (comp_shift sigma d))).
Proof.
  intros D; inversion D; subst.
  match goal with H : releq R _ |- _ => rename H into HR end.
  eexists; eexists; split; [eassumption | split; [eassumption |]].
  intros c c' Hc; apply HR in Hc; tauto.
Qed.

(** A related pair shifted by [τ] is related by every derivation from
    the shifted closure. *)
Lemma teq_rel_shift A rho delta A' rho' delta' R a a' tau Y rY dY RY :
  cereg rho -> cereg rho' -> teq_ l U A rho delta A' rho' delta' R -> R a a' ->
  teq_ l U A (cenv_shift tau rho) (dcomp tau delta) Y rY dY RY -> cenv_mono rY ->
  RY (comp_shift tau a) (comp_shift tau a').
Proof.
  intros Gr Gr' D Ha DY MY.
  destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ D Gr Gr' tau) as (Rs & Ds & Hs).
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg Ds (cereg_mono _ (cereg_shift _ _ Gr)) l U _ _ _ _ DY MY
           (fun j _ _ => releq_refl _)), Hs, Ha.
Qed.

(** Computations related at a [Σ] type from a closure to itself, at a
    stage [τ], have first projections related at its domain and second
    projections related at its family's instance at the first, both
    from that stage on. *)
Lemma teq_sigma_fst_self A B rho delta tau c c' R : cereg rho -> creg c -> creg c' ->
  teq_ l U (TSigma A B) (cenv_shift tau rho) (dcomp tau delta)
    (TSigma A B) (cenv_shift tau rho) (dcomp tau delta) R ->
  R (comp_shift tau c) (comp_shift tau c') ->
  exists R', teq_ l U A (cenv_shift tau rho) (dcomp tau delta) A (cenv_shift tau rho) (dcomp tau delta) R' /\
    R' (comp_shift tau (cfst c)) (comp_shift tau (cfst c')).
Proof.
  intros Gr Rc Rc' D P.
  destruct (teq_sigma_rel _ _ _ _ _ _ _ _ _ D) as (RA0 & RB0 & TA & _ & HP).
  pose proof (cereg_shift tau _ Gr) as Gs.
  exists RA0; split; [exact TA |].
  apply (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ TA Gs Gs) _ _ _ _ (proj1 (HP _ _ P)));
    first [apply comp_eq_sym, comp_eq_shift_fst | apply creg_shift, creg_fst; assumption].
Qed.

Lemma teq_sigma_snd_self A B rho delta tau c c' R : cereg rho -> creg c -> creg c' ->
  teq_ l U (TSigma A B) (cenv_shift tau rho) (dcomp tau delta)
    (TSigma A B) (cenv_shift tau rho) (dcomp tau delta) R ->
  R (comp_shift tau c) (comp_shift tau c') ->
  exists R', teq_ l U B (cenv_shift tau (ccons (cfst c) rho)) (dcomp tau delta)
               B (cenv_shift tau (ccons (cfst c) rho)) (dcomp tau delta) R' /\
    R' (comp_shift tau (csnd c)) (comp_shift tau (csnd c')).
Proof.
  intros Gr Rc Rc' D P.
  destruct (teq_sigma_rel _ _ _ _ _ _ _ _ _ D) as (RA0 & RB0 & TA & TB & HP).
  destruct (HP _ _ P) as (P1 & P2).
  pose proof (cereg_shift tau _ Gr) as Gs. pose proof (cereg_mono _ Gs) as Ms.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ TA Ms Ms) as (_ & Sy & Tr).
  pose proof (Tr _ _ _ P1 (Sy _ _ P1)) as P11.
  set (x := cfst (comp_shift tau c)) in *.
  assert (Rx : creg x) by (apply creg_fst, creg_shift, Rc).
  assert (G0 : cereg (ccons x (cenv_shift tau rho))) by (apply cereg_ccons; assumption).
  assert (G1 : cereg (cenv_shift tau (ccons (cfst c) rho)))
    by (apply cereg_shift, cereg_ccons; [apply creg_fst, Rc | exact Gr]).
  assert (E : ceenv (ccons x (cenv_shift tau rho)) (cenv_shift tau (ccons (cfst c) rho))).
  { intros [| k]; [apply comp_eq_sym, comp_eq_shift_fst | apply comp_eq_refl]. }
  pose proof (TB _ _ P11) as Dxx. pose proof (TB _ _ P1) as Dxy.
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ Dxx G0 G0) as (Mv & X).
  exists (RB0 x x); split; [apply Mv; first [exact G1 | exact E | apply seq_refl] |].
  refine (X _ _ _ _ _ _ _ _ _).
  - apply (teq_irrel l U _ _ _ _ _ _ _ U_creg Dxy (cereg_mono _ G0) l U _ _ _ _ Dxx (cereg_mono _ G0)
             (fun j _ _ => releq_refl _)), P2.
  - apply comp_eq_sym, comp_eq_shift_snd, Rc.
  - apply comp_eq_sym, comp_eq_shift_snd, Rc'.
  - apply creg_shift, creg_snd, Rc.
  - apply creg_shift, creg_snd, Rc'.
Qed.

End Sigma.

(** * Examples *)

(** A derivation between [Σ] types relates the projections of related
    computations at its domain. *)
Example teq_sigma_fst l U A B rho delta A1 B1 rho1 delta1 R c c' :
  teq_ l U (TSigma A B) rho delta (TSigma A1 B1) rho1 delta1 R -> R c c' ->
  exists RA0, teq_ l U A rho delta A1 rho1 delta1 RA0 /\ RA0 (cfst c) (cfst c').
Proof.
  intros D Hc; destruct (teq_sigma_rel l U _ _ _ _ _ _ _ _ _ D) as (RA0 & RB0 & TA & _ & HP).
  exists RA0; split; [exact TA | exact (proj1 (HP _ _ Hc))].
Qed.
