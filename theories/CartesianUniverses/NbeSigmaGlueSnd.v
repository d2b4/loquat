(** The second projections of a computation glued at [Σ] in C4's
    completeness model (C4's Norm, part (n3d7b3c4c2b2b),
    docs/plans/c4-norm.md): the conjunct of [teq_sigma] on second
    projections at related first projections holds of a glued
    computation ([cglue_sigma_snd_at]), by gluing at the family under
    every renaming and stage, from the agreement of second projections
    at one argument ([cagree_snd_at]) and the pairs of NbeSigmaRen.v.

    Source: Written here, following NbeReflectPi.v's [cglue_pi], whose
    case of the applications of a glued function to related arguments
    it restates at the second projection at an argument. Departure:
    the glued computation's second projection at [a] is related to the
    witness's at [a] by gluing, as [cglue_pi]'s applications are; it
    is related to its own second projection through the witness's, by
    the witness's conjunct and the second projections moved to the
    renaming and the stage (NbeSigmaRen.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSigmaRen, CartesianUniverses.NbePerExt,
    CartesianUniverses.NbePerSym, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeRenLaws.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbePerExt NbePerSym NbeShiftLaws NbeRenLaws.
From Loquat.CartesianUniverses Require Export NbeSigmaRen.

Section Sigma.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_ren : forall j, j < l -> forall xi c c', U j c c' -> U j (cren xi c) (cren xi c').


Section Glue.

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

(** * The glued computation's conjunct *)

(** A computation that agrees at [τ ∘ σ] with [x] at the [Σ] type has,
    shifted by [σ] and renamed by [ξ], its second projection at [a]
    agreeing at [τ] with [x]'s at the shifted [a], at the family's
    instance. *)
Lemma cagree_snd_at c x xi sigma tau a : creg c -> creg x -> creg a ->
  RA xi (dcomp tau sigma) (comp_shift tau a) (comp_shift tau a) ->
  cagree l U (TSigma A B) (cenv_shift (dcomp tau sigma) rho) (dcomp (dcomp tau sigma) delta) c (dcomp tau sigma) x ->
  cagree l U B (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
    (dcomp (dcomp tau sigma) delta)
    (csnd_at (cren xi (comp_shift sigma c)) a) tau (csnd_at (cren xi x) (comp_shift tau a)).
Proof.
  intros Rc Rx Ra Haa Ax.
  destruct Ax as [Ax | (e & N & Nx)].
  - left; apply rcof_snd; [intros m m' Hl; apply rle_ren, (proj1 Rc), Hl
                          | intros m m' Hl; apply rle_ren, (proj1 Rx), Hl | | | apply rcof_ren, Ax].
    + intros m m' Hl s; eapply rle_trans; [apply (proj1 Ra), Hl |].
      apply (proj1 (rrel_req _ _ (proj2 Ra m' _ _ (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_id_r s)) (seq_refl _))))).
    + intros m m' Hl s; eapply rle_trans; [apply (proj1 Ra), Hl |].
      apply (proj1 (rrel_req _ _ (proj2 Ra m' _ _ (dcomp_seq _ _ _ _ (dcomp_id_r s) (seq_refl _))))).
  - right; exists (snd (tm_ren xi e)); split.
    + exact (snd_at_cneu l U U_creg U_ext _ _ _ _ _ _ _ _ Gr DA sigma tau c e xi a a Rc Ra Haa N).
    + (* [x] reads the neutral pair at the identity stage: its family's
         instance is taken at the identity stage of the closure's premise. *)
      destruct (cneu_head l U _ _ _ _ _ _ (I : lhead (TSigma A B) _ _) Nx)
        as (A2' & rho1 & delta1 & R1 & G1 & Hh & T1 & C1).
      destruct (teq_sigma_head l U _ _ _ _ _ _ _ _ T1 Hh) as (A1 & B1 & ->).
      pose proof (rcof_trans _ _ _ C1 (rcof_reflect_sigma _ _ _ _ _ (cereg_mono _ G1))) as C.
      pose proof (cereg_shift (dcomp tau sigma) _ Gr) as Gs.
      destruct (teq_sigma_fam l U _ _ _ _ _ _ _ _ _ T1) as (RA2 & RB2 & DA2 & DB2).
      pose proof (clause_arg l U U_creg U_ext A rho delta A' rho' delta' RA Gr DA _ _ _ _ _ _ _ _ Haa DA2 G1) as Hb2.
      assert (G2 : cereg (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho))))
        by (apply cereg_ren, cereg_shift, Gs).
      assert (G2' : cereg (cenv_ren xi (cenv_shift dvar rho1))) by (apply cereg_ren, cereg_shift, G1).
      destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA2 xi dvar) G2 G2') as (_ & XA2).
      assert (Ra' : creg (comp_shift tau a)) by (apply creg_shift, Ra).
      assert (Hb3 : RA2 xi dvar (comp_shift tau a) (comp_shift dvar (comp_shift tau a))).
      { refine (XA2 _ _ _ _ Hb2 (comp_eq_refl _) _ Ra' (creg_shift _ _ Ra')).
        apply comp_eq_sym, comp_eq_shift_dvar, Ra'. }
      assert (G3 : cereg (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift dvar (cenv_shift (dcomp tau sigma) rho)))))
        by (apply cereg_ccons; assumption).
      assert (G3' : cereg (ccons (comp_shift dvar (comp_shift tau a)) (cenv_ren xi (cenv_shift dvar rho1))))
        by (apply cereg_ccons; [apply creg_shift, Ra' | exact G2']).
      destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB2 _ _ _ _ Hb3) G3 G3') as (Mv & _).
      assert (DB3 : teq_ l U B (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
                      (dcomp (dcomp tau sigma) delta)
                      B1 (ccons (comp_shift dvar (comp_shift tau a)) (cenv_ren xi rho1)) delta1
                      (RB2 xi dvar (comp_shift tau a) (comp_shift dvar (comp_shift tau a)))).
      { apply Mv; first [apply cereg_ccons; [exact Ra' | apply cereg_ren, Gs]
                        | apply cereg_ccons; [apply creg_shift, Ra' | apply cereg_ren, G1]
                        | apply ceenv_ccons; [apply comp_eq_refl | apply ceenv_ren, ceenv_shift_dvar; assumption]
                        | apply dcomp_id_l]. }
      exact (cneu_csnd_at l U B _ _ (cren xi x) (comp_shift tau a) dvar A1 B1 (cenv_ren xi rho1) delta1
               (tm_ren xi e) _ _ (creg_ren _ _ Rx) Ra' (cereg_ren _ _ G1) (rcof_ren xi _ _ C) DB3).
Qed.

(** A computation glued at [Σ] against [d], with first and second
    projections related to [d]'s, has the conjunct on second
    projections at related first projections, given it of [d] and
    gluing at the family under every renaming and stage. *)
Lemma cglue_sigma_snd_at (RA0 : crel) (RB0 : comp -> comp -> crel) c d xi sigma a :
  teq_ l U A rho delta A' rho' delta' RA0 ->
  (forall a a', RA0 a a' -> teq_ l U B (ccons a rho) delta B' (ccons a' rho') delta' (RB0 a a')) ->
  creg c -> creg d -> RA0 (cfst c) (cfst d) -> RB0 (cfst c) (cfst d) (csnd c) (csnd d) ->
  (forall xi sigma a, RA xi sigma a (cfst (cren xi (comp_shift sigma d))) ->
     RB xi sigma a (cfst (cren xi (comp_shift sigma d)))
       (csnd_at (cren xi (comp_shift sigma d)) a) (csnd (cren xi (comp_shift sigma d)))) ->
  (forall sigma, exists x R',
     teq_ l U (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta)
       (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta) R' /\
     R' x (comp_shift sigma d) /\ cagree l U (TSigma A B) (cenv_shift sigma rho) (dcomp sigma delta) c sigma x) ->
  (forall xi sigma a a', RA xi sigma a a' ->
     cglue_at l U B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta) (RB xi sigma a a')) ->
  RA xi sigma a (cfst (cren xi (comp_shift sigma c))) ->
  RB xi sigma a (cfst (cren xi (comp_shift sigma c)))
    (csnd_at (cren xi (comp_shift sigma c)) a) (csnd (cren xi (comp_shift sigma c))).
Proof.
  intros DA0 DB0 Rc Rd P1 P2 Hd H GB Ha.
  assert (Gx : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, Gr).
  assert (Gx' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by (apply cereg_ren, cereg_shift, Gr').
  pose proof (cereg_mono _ Gx) as Mx. pose proof (cereg_mono _ Gx') as Mx'.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DA xi sigma) Mx Mx') as (_ & Sy & Tr).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DA xi sigma) Gx Gx') as (_ & XA).
  assert (Rc' : creg (cren xi (comp_shift sigma c))) by (apply creg_ren, creg_shift, Rc).
  assert (Rd' : creg (cren xi (comp_shift sigma d))) by (apply creg_ren, creg_shift, Rd).
  assert (Ef : forall z, comp_eq (cren xi (comp_shift sigma (cfst z))) (cfst (cren xi (comp_shift sigma z))))
    by (intros z; eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_shift_fst | apply comp_eq_ren_fst]).
  (* The first projections, under the renaming and the stage. *)
  assert (Hcd : RA xi sigma (cfst (cren xi (comp_shift sigma c))) (cfst (cren xi (comp_shift sigma d)))).
  { refine (XA _ _ _ _ (teq_rel_ren l U U_creg U_per U_ext U_shift U_ren _ _ _ _ _ _ _ xi sigma _ _ _ _ _ _ Gr Gr' DA0 P1 (DA xi sigma) Gx')
              (Ef c) (Ef d) _ _);
      apply creg_fst; assumption. }
  pose proof (Tr _ _ _ Ha Hcd) as Had.
  pose proof (Tr _ _ _ Ha (Sy _ _ Ha)) as Haa.
  pose proof (Hd xi sigma a Had) as Q2.
  (* The second projections, under the renaming and the stage. *)
  assert (Gc : cereg (ccons (cfst (cren xi (comp_shift sigma c))) (cenv_ren xi (cenv_shift sigma rho))))
    by (apply cereg_ccons; [apply creg_fst, Rc' | exact Gx]).
  assert (Gd : cereg (ccons (cfst (cren xi (comp_shift sigma d))) (cenv_ren xi (cenv_shift sigma rho'))))
    by (apply cereg_ccons; [apply creg_fst, Rd' | exact Gx']).
  destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ (DB _ _ _ _ Hcd) Gc Gd) as (MvB & XB).
  assert (DBc : teq_ l U B (cenv_ren xi (cenv_shift sigma (ccons (cfst c) rho))) (dcomp sigma delta)
                  B' (ccons (cfst (cren xi (comp_shift sigma d))) (cenv_ren xi (cenv_shift sigma rho')))
                  (dcomp sigma delta')
                  (RB xi sigma (cfst (cren xi (comp_shift sigma c))) (cfst (cren xi (comp_shift sigma d))))).
  { apply MvB; first [exact Gd | apply ceenv_refl | apply seq_refl
                    | apply cereg_ren, cereg_shift, cereg_ccons; [apply creg_fst, Rc | exact Gr]
                    | intros [| k]; cbn; [apply comp_eq_sym, Ef | apply comp_eq_refl]]. }
  assert (Q3 : RB xi sigma (cfst (cren xi (comp_shift sigma c))) (cfst (cren xi (comp_shift sigma d)))
                 (csnd (cren xi (comp_shift sigma c))) (csnd (cren xi (comp_shift sigma d)))).
  { refine (XB _ _ _ _ (teq_rel_ren l U U_creg U_per U_ext U_shift U_ren _ _ _ _ _ _ _ xi sigma _ _ _ _ _ _ (cereg_ccons _ _ (creg_fst _ Rc) Gr)
                          (cereg_ccons _ _ (creg_fst _ Rd) Gr') (DB0 _ _ P1) P2 DBc Gd) _ _
                  (creg_snd _ Rc') (creg_snd _ Rd'));
      (eapply comp_eq_trans; [apply comp_eq_ren, comp_eq_shift_snd; assumption | apply comp_eq_ren_snd]). }
  (* The family's relations at arguments related to [a] are one, by irrelevance. *)
  assert (CA : forall a a', RA xi sigma a a' -> creg a /\ creg a')
    by (intros a0 a' Ha0; exact (teq_creg l U U_creg _ _ _ _ _ _ _ (DA xi sigma) _ _ Ha0)).
  assert (FI := fam_irrel l U U_creg (RA xi sigma) (RB xi sigma) B _ _ B' _ _
           (proj2 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DA xi sigma) Mx Mx'))
           CA Mx Mx' (DB xi sigma)
           (fun a0 a' Ha0 => proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DB _ _ _ _ Ha0)
                                    (cereg_mono _ (cereg_ccons _ _ (proj1 (CA _ _ Ha0)) Gx))
                                    (cereg_mono _ (cereg_ccons _ _ (proj2 (CA _ _ Ha0)) Gx'))))).
  destruct (CA _ _ Ha) as (Ra & _).
  assert (G0 : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho)))) by (apply cereg_ccons; assumption).
  assert (G0' : cereg (ccons a (cenv_ren xi (cenv_shift sigma rho')))) by (apply cereg_ccons; assumption).
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DB _ _ _ _ Haa) (cereg_mono _ G0) (cereg_mono _ G0'))
    as (_ & SyB & TrB).
  pose proof (proj1 (FI _ _ _ _ Had Haa Haa _ _) Q2) as Q2'.
  (* The second projections at [a] of [c] and [d], by gluing at the
     family: at each stage, [c]'s agrees with the witness's at [a]. *)
  assert (Q4 : RB xi sigma a a (csnd_at (cren xi (comp_shift sigma c)) a)
                 (csnd_at (cren xi (comp_shift sigma d)) a)).
  { apply (GB xi sigma a a Haa); [apply creg_snd_at; assumption | exact (TrB _ _ _ Q2' (SyB _ _ Q2')) |].
    intros tau.
    destruct (H (dcomp tau sigma)) as (x & R2 & D2 & Px & Ax).
    destruct (teq_creg l U U_creg _ _ _ _ _ _ _ D2 _ _ Px) as (Rx & _).
    pose proof (cereg_shift (dcomp tau sigma) _ Gr) as Gs.
    assert (Gs' : cereg (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))) by (apply cereg_ren, Gs).
    pose proof (teq_arg_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ xi sigma tau _ _ Gr Gr' DA Haa) as Haat.
    pose proof (teq_arg_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ xi sigma tau _ _ Gr Gr' DA Had) as Hadt.
    assert (Ra' : creg (comp_shift tau a)) by (apply creg_shift, Ra).
    assert (Ed : comp_eq (comp_shift tau (cren xi (comp_shift sigma d))) (cren xi (comp_shift (dcomp tau sigma) d)))
      by (apply comp_eq_ren, comp_eq_shift_comp, Rd).
    destruct (teq_sigma_snd_at_pair l U U_creg U_per U_ext U_ren _ _ _ _ _ xi x (comp_shift (dcomp tau sigma) d) (comp_shift tau a) Gs Rx
                (creg_shift _ _ Rd) Ra' D2 Px (fun Y rY dY RY DY GY => Haat Y rY dY RY DY (cereg_mono _ GY)))
      as (RB4 & DB4 & PB4).
    { intros Y rY dY RY DY GY.
      refine (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ DY Gs' GY) _ _ _ _ (Hadt _ _ _ _ DY (cereg_mono _ GY))
                (comp_eq_refl _) _ Ra' _).
      - eapply comp_eq_trans; [apply comp_eq_shift_fst | apply comp_eq_fst, Ed].
      - apply creg_fst, creg_ren, creg_shift, Rd. }
    assert (G4 : cereg (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho))))
      by (apply cereg_ccons; assumption).
    assert (G4' : cereg (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho))))) by (apply cereg_shift, G0).
    assert (E : ceenv (ccons (comp_shift tau a) (cenv_ren xi (cenv_shift (dcomp tau sigma) rho)))
                  (cenv_shift tau (ccons a (cenv_ren xi (cenv_shift sigma rho)))))
      by (intros [| k]; [apply comp_eq_refl | apply (ceenv_ren_shift xi tau sigma rho Gr)]).
    pose proof (dcomp_assoc tau sigma delta) as Hd0.
    destruct (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ DB4 G4 G4) as (Mv & X).
    exists (csnd_at (cren xi x) (comp_shift tau a)), RB4.
    split; [apply Mv; first [exact G4' | exact E | exact Hd0] |].
    split.
    - refine (X _ _ _ _ PB4 (comp_eq_refl _) _ _ _).
      + apply comp_eq_sym; eapply comp_eq_trans; [apply comp_eq_shift_snd_at; [exact Rd' | exact Ra] |].
        apply comp_eq_snd_at; [exact Ed | apply comp_eq_refl].
      + apply creg_snd_at; [apply creg_ren, Rx | exact Ra'].
      + apply creg_shift, creg_snd_at; [exact Rd' | exact Ra].
    - refine (cagree_ext l U U_creg U_ext _ _ _ _ _ _ _ _ G4 G4' E Hd0 _).
      apply cagree_snd_at; [exact Rc | exact Rx | exact Ra | | exact Ax].
      apply (Haat _ _ _ _ (DA xi (dcomp tau sigma))), cereg_mono, cereg_ren, cereg_shift, Gr'. }
  (* [c]'s second projection at [a] is related to [d]'s, which is related
     to [d]'s own, and so to [c]'s own. *)
  pose proof (proj1 (FI _ _ _ _ Haa Ha Haa _ _) Q4) as Q4'.
  pose proof (proj1 (FI _ _ _ _ Had Ha Haa _ _) Q2) as Q2''.
  pose proof (proj1 (FI _ _ _ _ Hcd Ha (Sy _ _ Ha) _ _) Q3) as Q3'.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (DB _ _ _ _ Ha) (cereg_mono _ G0)
              (cereg_mono _ (cereg_ccons _ _ (creg_fst _ Rc') Gx'))) as (_ & SyP & TrP).
  exact (TrP _ _ _ (TrP _ _ _ Q4' Q2'') (SyP _ _ Q3')).
Qed.

End Glue.

End Sigma.

(** * Examples *)

(** The second projection of a computation at its own first projection
    is its second projection, so the conjunct at a computation's own
    first projection relates its second projection to itself. *)
Example csnd_at_fst c : csnd_at c (cfst c) = csnd c.
Proof. reflexivity. Qed.
