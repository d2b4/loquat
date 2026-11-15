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
From Loquat.CartesianTarget Require Import NbeRbSum.
Import ListNotations.

Section Family.
  Variables (l : nat) (G : nat -> ty -> cenv -> stage -> gtype).
  Hypothesis Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T.

  (** A part's relations agree on a pair related at the identity renaming
      and stage, read along the move of a computation to that stage. *)
  Lemma gpart_agree_dvar A rho delta A' rho' delta' (PA PA' : (nat -> nat) -> stage -> gtype)
      (EA EA' : (nat -> nat) -> stage -> gterm) (RA : (nat -> nat) -> stage -> crel) (f : comp -> comp) c c' :
    cereg rho -> cereg rho' ->
    glu_ l G A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta)
      (PA (fun n => n) dvar) (EA (fun n => n) dvar) ->
    glu_ l G A' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta')
      (PA' (fun n => n) dvar) (EA' (fun n => n) dvar) ->
    gagree (RA (fun n => n) dvar) (PA (fun n => n) dvar) (EA (fun n => n) dvar)
      (PA' (fun n => n) dvar) (EA' (fun n => n) dvar) ->
    (forall d, creg d -> creg (f d)) -> (forall d d', comp_eq d d' -> comp_eq (f d) (f d')) ->
    creg c -> creg c' ->
    RA (fun n => n) dvar (f (cren (fun n => n) (comp_shift dvar c))) (f (cren (fun n => n) (comp_shift dvar c'))) ->
    forall Delta X v, EA (fun n => n) dvar Delta X v (f c) <-> EA' (fun n => n) dvar Delta X v (f c').
  Proof.
    intros Gr Gr' D D' S Rf Ef Rc Rc' Ro Delta X v.
    exact (gagree_along l G Gext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Delta X v D D'
      (cereg_ren _ _ (cereg_shift _ _ Gr)) (cereg_ren _ _ (cereg_shift _ _ Gr')) S Ro
      (Rf _ Rc) (Rf _ Rc') (Rf _ (creg_ren _ _ (creg_shift _ _ Rc))) (Rf _ (creg_ren _ _ (creg_shift _ _ Rc')))
      (Ef _ _ (comp_eq_sym _ _ (comp_eq_ren_id_dvar _ Rc))) (Ef _ _ (comp_eq_sym _ _ (comp_eq_ren_id_dvar _ Rc')))).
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
    (forall c c', R c c' -> creg c /\ creg c' /\
       sum_at (RA (fun n => n) dvar) (RB (fun n => n) dvar)
         (cren (fun n => n) (comp_shift dvar c)) (cren (fun n => n) (comp_shift dvar c'))) ->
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
    - intros Gamma T u c c' Hc; destruct (HR c c' Hc) as (Rc & Rc' & _ & _ & Hs).
      assert (Mc := creg_mono _ Rc); assert (Mc' := creg_mono _ Rc').
      assert (Ex := comp_eq_ren_id_dvar _ Rc); assert (Ex' := comp_eq_ren_id_dvar _ Rc').
      assert (Pa := gpart_agree_dvar _ _ _ _ _ _ _ _ _ _ _ cout c c' Gr Gr' (DA _ _) (DA' _ _) (SA _ _)
        creg_out comp_eq_out Rc Rc').
      assert (Pb := gpart_agree_dvar _ _ _ _ _ _ _ _ _ _ _ cout c c' Gr Gr' (DB _ _) (DB' _ _) (SB _ _)
        creg_out comp_eq_out Rc Rc').
      assert (Hs2 : (cinl c /\ cinl c' /\ forall Delta X v,
          EA (fun n => n) dvar Delta X v (cout c) <-> EA' (fun n => n) dvar Delta X v (cout c')) \/
        (cinr c /\ cinr c' /\ forall Delta X v,
          EB (fun n => n) dvar Delta X v (cout c) <-> EB' (fun n => n) dvar Delta X v (cout c')) \/
        (exists e, cneut_sum c e /\ cneut_sum c' e)).
      { destruct Hs as [(L & L' & Ro) | [(L & L' & Ro) | (e & N & N')]].
        - left; exact (Logic.conj (cinl_ext _ _ Ex L) (Logic.conj (cinl_ext _ _ Ex' L') (Pa Ro))).
        - right; left; exact (Logic.conj (cinr_ext _ _ Ex L) (Logic.conj (cinr_ext _ _ Ex' L') (Pb Ro))).
        - right; right; exists e; exact (Logic.conj (cneut_sum_ext _ _ _ Ex N) (cneut_sum_ext _ _ _ Ex' N')). }
      clear Hs Pa Pb.
      split; intros (Hb & T1 & T2 & E1 & Hp & H);
        (split; [first [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb)
                       | exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb)] |]);
        exists T1, T2; (split; [exact E1 | split; [apply Sp; exact Hp |]]);
        destruct H as [(Hl & v & Ev & Hv) | [(Hl & v & Ev & Hv) | (e & Hn & Hf)]];
        destruct Hs2 as [(L & L' & Q) | [(L & L' & Q) | (e' & N & N')]].
      (* from the left *)
      + left; split; [exact L' |]; exists v; exact (Logic.conj Ev (proj1 (Q _ _ _) Hv)).
      + destruct (cinl_cinr _ Mc Hl L).
      + destruct (cinl_cneut _ Mc _ Hl (cneut_sum_cneut _ _ N)).
      + destruct (cinl_cinr _ Mc L Hl).
      + right; left; split; [exact L' |]; exists v; exact (Logic.conj Ev (proj1 (Q _ _ _) Hv)).
      + destruct (cinr_cneut _ Mc _ Hl (cneut_sum_cneut _ _ N)).
      + destruct (cinl_cneut _ Mc _ L (cneut_sum_cneut _ _ Hn)).
      + destruct (cinr_cneut _ Mc _ L (cneut_sum_cneut _ _ Hn)).
      + right; right; exists e; split; [| exact Hf].
        rewrite (cneut_unique _ Mc _ _ (cneut_sum_cneut _ _ Hn) (cneut_sum_cneut _ _ N)); exact N'.
      (* from the right *)
      + left; split; [exact L |]; exists v; exact (Logic.conj Ev (proj2 (Q _ _ _) Hv)).
      + destruct (cinl_cinr _ Mc' Hl L').
      + destruct (cinl_cneut _ Mc' _ Hl (cneut_sum_cneut _ _ N')).
      + destruct (cinl_cinr _ Mc' L' Hl).
      + right; left; split; [exact L |]; exists v; exact (Logic.conj Ev (proj2 (Q _ _ _) Hv)).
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
    (forall c c', R c c' -> creg c /\ creg c' /\
       sum_at (RA (fun n => n) dvar) (RB (fun n => n) dvar)
         (cren (fun n => n) (comp_shift dvar c)) (cren (fun n => n) (comp_shift dvar c'))) ->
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
