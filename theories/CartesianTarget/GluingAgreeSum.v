(** The cases at sums of the agreement of C5's gluing family
    (GluingAgreeFamily.v): two derivations at sums related in the
    completeness model define the same relation on types and agree on
    related computations. Related computations read, at the identity
    stage, injections on one side with related payloads, or one
    neutral; an injection excludes the other and a neutral on a
    monotone computation (NbeSumIdLaws.v). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following the case at Π of C4's
    GluingAgreeFamily.v (CartesianUniverses), for the clause of
    GluingClauses.v at sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingAgreeParts GluingTieMove.
From Loquat.CartesianTarget Require Import NbeRbSum NbeGlueCodes.
Import ListNotations.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

  (** A computation at a later stage is equal to its renamed move there. *)
  Lemma comp_eq_later_move tau c : creg c ->
    comp_eq (comp_shift tau c) (cren (fun n => n) (comp_shift (dcomp tau dvar) c)).
  Proof.
    intros Rc; refine (comp_eq_trans _ _ _ (comp_eq_shift tau _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rc))) _).
    exact (comp_eq_trans _ _ _ (comp_eq_shift_comp _ _ _ Rc) (comp_eq_sym _ _ (comp_eq_ren_id _))).
  Qed.

  (** A part's relations agree, at a later stage, on a pair related at the
      identity renaming and that stage, read along the move of a
      computation there. *)
  Lemma gpart_agree_later A rho delta A' rho' delta' (PA PA' : (nat -> nat) -> stage -> gtype)
      (EA EA' : (nat -> nat) -> stage -> gterm) (RA : (nat -> nat) -> stage -> crel) (f : comp -> comp) c c' tau :
    cereg rho -> cereg rho' ->
    glu_ l G A (cenv_ren (fun n => n) (cenv_shift (dcomp tau dvar) rho)) (dcomp (dcomp tau dvar) delta)
      (PA (fun n => n) (dcomp tau dvar)) (EA (fun n => n) (dcomp tau dvar)) ->
    glu_ l G A' (cenv_ren (fun n => n) (cenv_shift (dcomp tau dvar) rho')) (dcomp (dcomp tau dvar) delta')
      (PA' (fun n => n) (dcomp tau dvar)) (EA' (fun n => n) (dcomp tau dvar)) ->
    gagree (RA (fun n => n) (dcomp tau dvar)) (PA (fun n => n) (dcomp tau dvar)) (EA (fun n => n) (dcomp tau dvar))
      (PA' (fun n => n) (dcomp tau dvar)) (EA' (fun n => n) (dcomp tau dvar)) ->
    (forall d, creg d -> creg (f d)) -> (forall d d', comp_eq d d' -> comp_eq (f d) (f d')) ->
    creg c -> creg c' ->
    RA (fun n => n) (dcomp tau dvar) (f (cren (fun n => n) (comp_shift (dcomp tau dvar) c)))
      (f (cren (fun n => n) (comp_shift (dcomp tau dvar) c'))) ->
    forall Delta X v, EA (fun n => n) (dcomp tau dvar) Delta X v (f (comp_shift tau c)) <->
      EA' (fun n => n) (dcomp tau dvar) Delta X v (f (comp_shift tau c')).
  Proof.
    intros Gr Gr' D D' S Rf Ef Rc Rc' Ro Delta X v.
    exact (gagree_along l G Gext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Delta X v D D'
      (cereg_ren _ _ (cereg_shift _ _ Gr)) (cereg_ren _ _ (cereg_shift _ _ Gr')) S Ro
      (Rf _ (creg_shift _ _ Rc)) (Rf _ (creg_shift _ _ Rc'))
      (Rf _ (creg_ren _ _ (creg_shift _ _ Rc))) (Rf _ (creg_ren _ _ (creg_shift _ _ Rc')))
      (Ef _ _ (comp_eq_later_move _ _ Rc)) (Ef _ _ (comp_eq_later_move _ _ Rc'))).
  Qed.

  (** * Sums *)

  Lemma gsum_family_agree A B rho delta A' B' rho' delta' RA RB R PA EA PB EB PA' EA' PB' EB' :
    cereg rho -> cereg rho' ->
    (forall xi s, glu_ l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
    (forall xi s, glu_ l G A' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') (PA' xi s) (EA' xi s)) ->
    (forall xi s, glu_ l G B (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PB xi s) (EB xi s)) ->
    (forall xi s, glu_ l G B' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') (PB' xi s) (EB' xi s)) ->
    (forall xi s, gagree (RA xi s) (PA xi s) (EA xi s) (PA' xi s) (EA' xi s)) ->
    (forall xi s, gagree (RB xi s) (PB xi s) (EB xi s) (PB' xi s) (EB' xi s)) ->
    (forall Gamma T, gty_rel Gamma T A rho delta <-> gty_rel Gamma T A' rho' delta') ->
    (forall Gamma T, gty_rel Gamma T B rho delta <-> gty_rel Gamma T B' rho' delta') ->
    gty_same (tyof (TSum A B) rho delta) (tyof (TSum A' B') rho' delta') ->
    (forall c c', R c c' -> creg c /\ creg c' /\ forall s,
       sum_at (RA (fun n => n) s) (RB (fun n => n) s)
         (cren (fun n => n) (comp_shift s c)) (cren (fun n => n) (comp_shift s c'))) ->
    gagree R (gsum_ty A B rho delta PA PB) (gsum_tm A B rho delta PA EA PB EB)
      (gsum_ty A' B' rho' delta' PA' PB') (gsum_tm A' B' rho' delta' PA' EA' PB' EB').
  Proof.
    intros Gr Gr' DA DA' DB DB' SA SB GA GB St HR.
    assert (Sp : forall Gamma T1 T2,
      gsum_parts A B rho delta PA PB Gamma T1 T2 <-> gsum_parts A' B' rho' delta' PA' PB' Gamma T1 T2).
    { intros Gamma T1 T2; split; intros (G1 & G2 & H);
        (split; [apply GA; exact G1 | split; [apply GB; exact G2 |]]);
        intros s xi Delta Hxi HD; destruct (H s xi Delta Hxi HD) as [H1 H2].
      - exact (Logic.conj (proj1 (proj1 (SA xi s) _ _) H1) (proj1 (proj1 (SB xi s) _ _) H2)).
      - exact (Logic.conj (proj2 (proj1 (SA xi s) _ _) H1) (proj2 (proj1 (SB xi s) _ _) H2)). }
    split.
    - intros Gamma T; split; intros (Ht & T1 & T2 & E1 & Hp);
        (split; [apply St; exact Ht | exists T1, T2; split; [exact E1 | apply Sp; exact Hp]]).
    - intros Gamma T u c c' Hc; destruct (HR c c' Hc) as (Rc & Rc' & Hs).
      assert (Mc := creg_mono _ Rc); assert (Mc' := creg_mono _ Rc').
      assert (Ex := comp_eq_ren_id_dvar _ Rc); assert (Ex' := comp_eq_ren_id_dvar _ Rc').
      assert (Ms := fun s => creg_mono _ (creg_ren (fun n => n) _ (creg_shift s _ Rc))).
      destruct (Hs dvar) as (Sc & _ & Hs0); apply (cstab_ext _ _ Ex) in Sc.
      (* At a later stage, the computation still reads the injection, and
         the payloads are related there. *)
      assert (Pa : cinl c -> forall tau Delta X v,
          EA (fun n => n) (dcomp tau dvar) Delta X v (cout (comp_shift tau c)) <->
          EA' (fun n => n) (dcomp tau dvar) Delta X v (cout (comp_shift tau c'))).
      { intros L tau; apply (gpart_agree_later _ _ _ _ _ _ _ _ _ _ _ cout c c' tau Gr Gr' (DA _ _) (DA' _ _)
          (SA _ _) creg_out comp_eq_out Rc Rc').
        pose proof (cinl_ext _ _ (comp_eq_sym _ _ (comp_eq_ren_id _)) (proj1 (Sc (dcomp tau dvar)) L)) as L2.
        destruct (Hs (dcomp tau dvar)) as (_ & _ & [(_ & _ & Ro) | [(R2 & _) | (e & N & _)]]); [exact Ro | |].
        - destruct (cinl_cinr _ (Ms _) L2 R2).
        - destruct (cinl_cneut _ (Ms _) _ L2 (cneut_sum_cneut _ _ N)). }
      assert (Pb : cinr c -> forall tau Delta X v,
          EB (fun n => n) (dcomp tau dvar) Delta X v (cout (comp_shift tau c)) <->
          EB' (fun n => n) (dcomp tau dvar) Delta X v (cout (comp_shift tau c'))).
      { intros L tau; apply (gpart_agree_later _ _ _ _ _ _ _ _ _ _ _ cout c c' tau Gr Gr' (DB _ _) (DB' _ _)
          (SB _ _) creg_out comp_eq_out Rc Rc').
        pose proof (cinr_ext _ _ (comp_eq_sym _ _ (comp_eq_ren_id _)) (proj1 (proj2 (Sc (dcomp tau dvar))) L)) as L2.
        destruct (Hs (dcomp tau dvar)) as (_ & _ & [(R2 & _) | [(_ & _ & Ro) | (e & N & _)]]); [| exact Ro |].
        - destruct (cinl_cinr _ (Ms _) R2 L2).
        - destruct (cinr_cneut _ (Ms _) _ L2 (cneut_sum_cneut _ _ N)). }
      assert (Hs2 : (cinl c /\ cinl c' /\ forall tau Delta X v,
          EA (fun n => n) (dcomp tau dvar) Delta X v (cout (comp_shift tau c)) <->
          EA' (fun n => n) (dcomp tau dvar) Delta X v (cout (comp_shift tau c'))) \/
        (cinr c /\ cinr c' /\ forall tau Delta X v,
          EB (fun n => n) (dcomp tau dvar) Delta X v (cout (comp_shift tau c)) <->
          EB' (fun n => n) (dcomp tau dvar) Delta X v (cout (comp_shift tau c'))) \/
        (exists e, cneut_sum c e /\ cneut_sum c' e)).
      { destruct Hs0 as [(L & L' & _) | [(L & L' & _) | (e & N & N')]].
        - apply (cinl_ext _ _ Ex) in L; apply (cinl_ext _ _ Ex') in L'.
          left; exact (Logic.conj L (Logic.conj L' (Pa L))).
        - apply (cinr_ext _ _ Ex) in L; apply (cinr_ext _ _ Ex') in L'.
          right; left; exact (Logic.conj L (Logic.conj L' (Pb L))).
        - right; right; exists e; exact (Logic.conj (cneut_sum_ext _ _ _ Ex N) (cneut_sum_ext _ _ _ Ex' N')). }
      clear Hs Hs0 Pa Pb.
      split; intros (Hb & T1 & T2 & E1 & Hp & H);
        (split; [first [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb)
                       | exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb)] |]);
        exists T1, T2; (split; [exact E1 | split; [apply Sp; exact Hp |]]);
        destruct H as [(Hl & v & Ev & Hv) | [(Hl & v & Ev & Hv) | (e & Hn & Hf)]];
        destruct Hs2 as [(L & L' & Q) | [(L & L' & Q) | (e' & N & N')]].
      (* from the left *)
      + left; split; [exact L' |]; exists v; exact (Logic.conj Ev (fun tau => proj1 (Q tau _ _ _) (Hv tau))).
      + destruct (cinl_cinr _ Mc Hl L).
      + destruct (cinl_cneut _ Mc _ Hl (cneut_sum_cneut _ _ N)).
      + destruct (cinl_cinr _ Mc L Hl).
      + right; left; split; [exact L' |]; exists v; exact (Logic.conj Ev (fun tau => proj1 (Q tau _ _ _) (Hv tau))).
      + destruct (cinr_cneut _ Mc _ Hl (cneut_sum_cneut _ _ N)).
      + destruct (cinl_cneut _ Mc _ L (cneut_sum_cneut _ _ Hn)).
      + destruct (cinr_cneut _ Mc _ L (cneut_sum_cneut _ _ Hn)).
      + right; right; exists e; split; [| exact Hf].
        rewrite (cneut_unique _ Mc _ _ (cneut_sum_cneut _ _ Hn) (cneut_sum_cneut _ _ N)); exact N'.
      (* from the right *)
      + left; split; [exact L |]; exists v; exact (Logic.conj Ev (fun tau => proj2 (Q tau _ _ _) (Hv tau))).
      + destruct (cinl_cinr _ Mc' Hl L').
      + destruct (cinl_cneut _ Mc' _ Hl (cneut_sum_cneut _ _ N')).
      + destruct (cinl_cinr _ Mc' L' Hl).
      + right; left; split; [exact L |]; exists v; exact (Logic.conj Ev (fun tau => proj2 (Q tau _ _ _) (Hv tau))).
      + destruct (cinr_cneut _ Mc' _ Hl (cneut_sum_cneut _ _ N')).
      + destruct (cinl_cneut _ Mc' _ L' (cneut_sum_cneut _ _ Hn)).
      + destruct (cinr_cneut _ Mc' _ L' (cneut_sum_cneut _ _ Hn)).
      + right; right; exists e; split; [| exact Hf].
        rewrite (cneut_unique _ Mc' _ _ (cneut_sum_cneut _ _ Hn) (cneut_sum_cneut _ _ N')); exact N.
  Qed.

  (** * At the derivations *)

  Lemma glu_sum_agree A B rho delta A' B' rho' delta' RA RB R P E P' E' : cereg rho -> cereg rho' ->
    (forall xi s P E P' E', glu_ l G A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) P E ->
       glu_ l G A' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') P' E' -> gagree (RA xi s) P E P' E') ->
    (forall xi s P E P' E', glu_ l G B (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) P E ->
       glu_ l G B' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') P' E' -> gagree (RB xi s) P E P' E') ->
    (forall Gamma T, gty_rel Gamma T A rho delta <-> gty_rel Gamma T A' rho' delta') ->
    (forall Gamma T, gty_rel Gamma T B rho delta <-> gty_rel Gamma T B' rho' delta') ->
    gty_same (tyof (TSum A B) rho delta) (tyof (TSum A' B') rho' delta') ->
    (forall c c', R c c' -> creg c /\ creg c' /\ forall s,
       sum_at (RA (fun n => n) s) (RB (fun n => n) s)
         (cren (fun n => n) (comp_shift s c)) (cren (fun n => n) (comp_shift s c'))) ->
    glu_ l G (TSum A B) rho delta P E -> glu_ l G (TSum A' B') rho' delta' P' E' -> gagree R P E P' E'.
  Proof.
    intros Gr Gr' IA IB GA GB St HR D1 D2.
    destruct (glu_sum_inv _ _ _ _ _ _ _ _ D1) as (PA & EA & PB & EB & DA & DB & HP1 & HE1).
    destruct (glu_sum_inv _ _ _ _ _ _ _ _ D2) as (PA' & EA' & PB' & EB' & DA' & DB' & HP2 & HE2).
    destruct (gsum_family_agree _ _ _ _ _ _ _ _ _ _ R _ _ _ _ _ _ _ _ Gr Gr' DA DA' DB DB'
      (fun xi s => IA _ _ _ _ _ _ (DA xi s) (DA' xi s)) (fun xi s => IB _ _ _ _ _ _ (DB xi s) (DB' xi s))
      GA GB St HR) as [S1 S2].
    exact (gagree_by _ _ _ _ _ _ _ _ _ HP1 HE1 HP2 HE2 S1 S2).
  Qed.

End Family.

(** * Examples *)

(** A computation reading a left injection reads no neutral. *)
Example cinl_no_cneut_sum c e : creg c -> cinl c -> cneut_sum c e -> False.
Proof. intros Rc L N; exact (cinl_cneut _ (creg_mono _ Rc) _ L (cneut_sum_cneut _ _ N)). Qed.
