(** Gluing in C4's completeness model at [Σ] (C4's Norm, parts
    (n3d7b3c3c2a) and (n3d7b3c3c2b), docs/plans/c4-norm.md): the
    neutral-pair clause of [teq_sigma] for a computation cofinal, at a
    stage, with a related one, the first projections of a computation
    glued at [Σ], and gluing at [Σ] ([cglue_sigma]).

    Source: Written here, following C3's NbeNePair.v and NbeGlueSigma.v
    (CartesianCircle), whose [clause_rcof] and [cglue_sigma] it
    restates. Departures:
    - C3's clause asks the families of neutral pairs to be equal to the
      type's; C4's asks their reflections of each neutral to be related,
      so the clause is read from the related computation's and moved to
      the cofinal neutral's environment ([teq_cof]).
    - C3's statements at a type take every closure equal to it; C4's
      are at a derivation of [teq_] at [Σ], from the statements at its
      domain and family. The family's relation at the glued first
      projection is moved to the one at the fixed computation's by
      [fam_irrel].
    - C3's gluing tells a related computation that reads a neutral pair
      from other readings, and relates the second projections of the
      first as neutrals at the families its clause holds. C4's
      [cagree] asks uniform cofinality from the stage on, so the second
      projections are cofinal by [ccof_snd], and no case reads a
      neutral pair's family.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSigmaClause, CartesianUniverses.NbePerExt,
    CartesianUniverses.NbePerCof, CartesianUniverses.NbePerSym, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import NbePerExt NbePerCof NbePerSym.
From Loquat.CartesianUniverses Require Export NbeSigmaClause.

Section Sigma.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_cof : forall j, j < l -> ccofx (U j).

(** * The neutral-pair clause under cofinality *)

Section Clause.

Variables (A B : ty) (rho : cenv) (delta : stage) (A' B' : ty) (rho' : cenv) (delta' : stage)
  (RA : (nat -> nat) -> stage -> crel) (RB : (nat -> nat) -> stage -> comp -> comp -> crel).

Hypothesis Gr : cereg rho.
Hypothesis Gr' : cereg rho'.
Hypothesis DA : forall xi sigma,
  teq_ l U A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta') (RA xi sigma).
Hypothesis DB : forall xi sigma a a', RA xi sigma a a' ->
  teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
    B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta') (RB xi sigma a a').

(** From the clause of a computation related to itself at a derivation
    of the shifted [Σ] type to itself, whose readings at the identity
    stage are cofinal with the neutral pair's at its stage. *)
Lemma clause_rcof c x sigma R2 m A1 B1 rho1 delta1 e xi a a' e' :
  creg c -> creg x ->
  teq_ l U (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta)
    (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta) R2 ->
  R2 x x -> rcof (fun m => c m sigma) (fun m => x m dvar) ->
  c m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
  RA xi sigma a a' -> nterm e' ->
  RB xi sigma a a' (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) e')
    (creflect B1 (ccons a' (cenv_ren xi (cne_env c sigma))) delta1 e').
Proof.
  intros Rc Rx D2 P Ac E Ha He.
  pose proof (cereg_shift sigma _ Gr) as Gs.
  destruct (teq_sigma_clause l U _ _ _ _ _ _ _ _ _ D2) as (RA2 & RB2 & DA2 & DB2 & HC).
  pose proof (clause_arg l U U_creg U_ext _ _ _ _ _ _ _ Gr DA _ _ _ _ _ _ _ _ Ha DA2 Gs) as Ha2.
  destruct (teq_creg l U U_creg _ _ _ _ _ _ _ (DA xi sigma) _ _ Ha) as (Ra & Ra').
  destruct (proj1 Ac m) as (m' & L); rewrite E in L.
  destruct (rle_ne_inv _ _ _ _ _ L) as (rho1' & delta1' & E' & Hd).
  pose proof (HC _ _ P x xi dvar m' A1 B1 rho1' delta1' e (or_introl eq_refl) E' a a' Ha2 e' He) as Q.
  assert (G0 : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho))))
    by (apply cereg_ccons; [exact Ra | apply cereg_ren, Gs]).
  assert (G1 : cereg (ccons a (cenv_ren xi (cenv_shift dvar (cenv_shift sigma rho)))))
    by (apply cereg_ccons; [exact Ra | apply cereg_ren, cereg_shift, Gs]).
  assert (G1' : cereg (ccons a' (cenv_ren xi (cenv_shift dvar (cenv_shift sigma rho)))))
    by (apply cereg_ccons; [exact Ra' | apply cereg_ren, cereg_shift, Gs]).
  assert (Gc : cereg (ccons a' (cenv_ren xi (cne_env c sigma))))
    by (apply cereg_ccons; [exact Ra' | apply cereg_ren, cereg_cne, Rc]).
  assert (Gx : cereg (ccons a' (cenv_ren xi (cne_env x dvar))))
    by (apply cereg_ccons; [exact Ra' | apply cereg_ren, cereg_cne, Rx]).
  assert (E0 : ceenv (ccons a (cenv_ren xi (cenv_shift dvar (cenv_shift sigma rho))))
                 (ccons a (cenv_ren xi (cenv_shift sigma rho))))
    by (apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_dvar, Gs]).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB2 xi dvar a a' Ha2) G1 G1') as (Mv & X).
  destruct (teq_cof l U U_creg U_ext U_cof _ _ _ _ _ _ _ (DB2 xi dvar a a' Ha2) G1 G1') as (_ & Y).
  assert (DB3 : teq_ l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
                  B (ccons a' (cenv_ren xi (cenv_shift dvar (cenv_shift sigma rho))))
                  (dcomp dvar (dcomp sigma delta)) (RB2 xi dvar a a'))
    by (apply Mv; first [exact G0 | exact G1' | exact E0 | apply dcomp_id_l | apply ceenv_refl
                        | apply seq_refl]).
  assert (M2 : cenv_mono (ccons a' (cenv_ren xi (cenv_shift sigma rho'))))
    by (apply cereg_mono, cereg_ccons; [exact Ra' | apply cereg_ren, cereg_shift, Gr']).
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg DB3 (cereg_mono _ G0) l U _ _ _ _ (DB xi sigma a a' Ha) M2
           (fun j _ _ => releq_refl _)).
  (* The neutral's environment moved to the cofinal one of [c]. *)
  refine (X _ _ _ _ (Y _ _ _ _ Q (ccof_refl _)
           (ccof_reflect B1 _ _ _ _ e' Gx Gc
              (cenv_cof_ccons _ _ _ _ Ra' Ra' (cereg_ren _ _ (cereg_cne _ _ Rx))
                 (cereg_ren _ _ (cereg_cne _ _ Rc)) (ccof_refl _)
                 (cenv_cof_ren _ _ _ (cenv_cof_sym _ _ (rcof_env _ _ Ac))))
              (seq_sym _ _ Hd))
           (creg_reflect _ _ _ _ G1) (creg_reflect _ _ _ _ Gc)) _ _ _ _).
  - apply creflect_ext; [exact E0 | apply dcomp_id_l].
  - apply comp_eq_refl.
  - apply creg_reflect, G0.
  - apply creg_reflect, Gc.
Qed.

End Clause.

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
    + left; exact (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_shift_fst _ _))
                     (ccof_fst _ _ (creg_shift _ _ Rc) Rx Ax)).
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
    forall d xi sigma m A1 B1 rho1 delta1 e, d = c \/ d = c' ->
      d m sigma = RNe (TSigma A1 B1) rho1 delta1 e ->
      forall a a', RA xi sigma a a' -> forall e', nterm e' ->
      RB xi sigma a a'
        (creflect B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) e')
        (creflect B1 (ccons a' (cenv_ren xi (cne_env d sigma))) delta1 e')) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     crefl_at l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a')) ->
  cglue_at l U A rho delta RA0 ->
  (forall a a', RA0 a a' -> cglue_at l U B (ccons a rho) delta (RB0 a a')) ->
  cglue_at l U (TSigma A B) rho delta R.
Proof.
  intros Gr Gr' DA0 DB0 DA DB HR FB GA GB c d Rc Hd H.
  pose proof Hd as Hd'; apply HR in Hd' as (_ & Rd & Hd1 & Hd2 & Hd3).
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
    exists (csnd x), (RB2 a0 a0); split; [apply Mv; first [exact G1 | exact E | apply seq_refl] |].
    split.
    - refine (X _ _ _ _ (proj1 (fam_irrel l U U_creg _ _ _ _ _ _ _ _ (conj Sy2 Tr2)
                 (fun a a' Ha => teq_creg l U U_creg _ _ _ _ _ _ _ TA _ _ Ha) Ms Ms TB _
                 _ _ _ _ Px1 Hcc Hxc _ _) Px2) _ _ _ _).
      + intros a a' Ha; exact (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (TB _ _ Ha)
                                         (proj1 (MB2 _ _ Ha)) (proj2 (MB2 _ _ Ha)))).
      + apply comp_eq_refl.
      + apply comp_eq_sym, comp_eq_shift_snd, Rd.
      + apply creg_snd, Rx.
      + apply creg_shift, creg_snd, Rd.
    - refine (cagree_ext l U U_creg U_ext _ _ _ _ _ _ _ _ G0 G1 E (seq_refl _) _).
      destruct Ax as [Ax | (e & N & Nx)].
      + left; exact (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_shift_snd _ _ Rc))
                       (ccof_snd _ _ (creg_shift _ _ Rc) Rx Ax)).
      + right; exists (snd e); split; apply (cneu_snd l U A); try assumption; intros Y rY dY RY DY MY;
          apply (teq_irrel l U _ _ _ _ _ _ _ U_creg TA Ms l U _ _ _ _ DY MY (fun j _ _ => releq_refl _));
          assumption. }
  apply HR; split; [exact Rc | split; [exact Rd | split; [exact P1 | split; [exact P2 |]]]].
  intros dd xi sigma m A1 B1 rho1 delta1 e Hdd E a a' Ha e' He.
  destruct Hdd as [-> | ->];
    [| exact (Hd3 d xi sigma m A1 B1 rho1 delta1 e (or_introl eq_refl) E a a' Ha e' He)].
  destruct (H sigma) as (x & R2 & D2 & Px & [Ax | (e0 & N & Nx)]).
  - destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
    pose proof (cereg_mono _ (Gs sigma)) as Ms.
    destruct (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 Ms Ms)) as (Sy2 & Tr2).
    exact (clause_rcof _ _ _ _ _ _ _ _ _ _ Gr Gr' DA DB _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rc Rx D2
             (Tr2 _ _ _ Px (Sy2 _ _ Px)) (cagree_rcof _ _ _ Rc Ax) E Ha He).
  - exact (clause_cneu l U U_creg U_per U_ext U_shift U_cof _ _ _ _ _ _ _ _ _ _ Gr Gr' DA DB FB
             _ _ _ _ _ _ _ _ _ _ _ _ _ Rc N E Ha He).
Qed.

End Sigma.

(** * Examples *)

(** Uniform cofinality from a stage on gives agreement there. *)
Example cagree_shift_refl l U A rho delta c sigma :
  cagree l U A rho delta c sigma (comp_shift sigma c).
Proof. left; apply ccof_refl. Qed.
