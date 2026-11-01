(** Toward gluing in C4's completeness model at [Σ] (C4's Norm, part
    (n3d7b3c3c2a), docs/plans/c4-norm.md): the neutral-pair clause of
    [teq_sigma] for a computation cofinal, at a stage, with a related
    one, and the first projections of a computation glued at [Σ].

    Source: Written here, following C3's NbeNePair.v and NbeGlueSigma.v
    (CartesianCircle), whose [clause_rcof] and the first-projection step
    of [cglue_sigma] it restates. Departures:
    - C3's clause asks the families of neutral pairs to be equal to the
      type's; C4's asks their reflections of each neutral to be related,
      so the clause is read from the related computation's and moved to
      the cofinal neutral's environment ([teq_cof]).
    - C3's statements at a type take every closure equal to it; C4's
      are at a derivation of [teq_] at [Σ], from the statements at its
      domain.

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
    + left; apply rcof_fst; [intros m m' Hl; apply (proj1 Rc), Hl
                            | intros m m' Hl; apply (proj1 Rx), Hl | exact Ax].
    + right; exists (fst e); split; apply (cneu_fst l U _ B); assumption.
Qed.

(** * Second projections of readings that are not neutral pairs *)

(** Computations whose readings, at [σ] and at the identity stage, are
    cofinal, and the second of which reads, at some fuel, something
    defined other than a neutral pair, have cofinal second projections
    there: neither second projection reads its first. *)
Lemma rcof_snd_nsig c x sigma m0 : creg c -> creg x ->
  rcof (fun m => c m sigma) (fun m => x m dvar) -> x m0 dvar <> RBot -> ~ rsig (x m0 dvar) ->
  rcof (fun m => csnd c m sigma) (fun m => csnd x m dvar).
Proof.
  intros Rc Rx Ac Hx0 NS; split; intros m.
  - destruct (proj1 Ac m) as (m' & Hl).
    exists (Nat.max m (Nat.max m' m0)); apply rle_snd_nsig; [lia | |].
    + eapply rle_trans; [exact Hl | apply (proj1 Rx); lia].
    + intros S; apply NS, (rle_rsig _ _ (proj1 Rx m0 (Nat.max m (Nat.max m' m0)) ltac:(lia) dvar) Hx0 S).
  - destruct (proj2 Ac m) as (m' & Hl). destruct (proj2 Ac m0) as (m1 & Hl1).
    exists (Nat.max m (Nat.max m' m1)); apply rle_snd_nsig; [lia | |].
    + eapply rle_trans; [exact Hl | apply (proj1 Rc); lia].
    + intros S; apply NS.
      exact (rle_rsig _ _ (rle_trans _ _ _ Hl1 (proj1 Rc m1 (Nat.max m (Nat.max m' m1)) ltac:(lia) sigma)) Hx0 S).
Qed.

End Sigma.

(** * Examples *)

(** A neutral at a [Π] type is not a neutral pair, so [rcof_snd_nsig]
    applies to readings defined as one. *)
Example rsig_ne_pi rho delta e : ~ rsig (RNe (TPi TBool TBool) rho delta e).
Proof. intros []. Qed.
