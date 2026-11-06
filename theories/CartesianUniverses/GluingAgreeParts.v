(** What the agreement of C4's gluing family (GluingAgree.v) asks of the
    derivation it goes by: the clauses at the base types and at the
    universe, the relations of a derivation at moved closures, and the
    agreement at a Π or Σ type's parts. Part (n4c3) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, for the clauses of GluingClauses.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingAgreePair,
    CartesianUniverses.GluingExt, CartesianUniverses.GluingLevels,
    CartesianUniverses.GluingS1Per, CartesianUniverses.NbeAgree,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeKanBool, CartesianUniverses.NbeNeApp, CartesianUniverses.NbePer,
    CartesianUniverses.NbePerIrrel, CartesianUniverses.NbePerLaws,
    CartesianUniverses.NbePerLevels, CartesianUniverses.NbePerRen,
    CartesianUniverses.NbePerTrans, CartesianUniverses.NbeRbPi,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeShiftLaws,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export GluingAgreePair GluingExt GluingLevels GluingS1Per.
From Loquat.CartesianUniverses Require Import NbeAgree NbeCperStat NbeCtx NbeKanBool NbeNeApp NbePer NbePerIrrel
  NbePerLaws NbePerLevels NbePerRen NbePerTrans NbeRbPi NbeRegular NbeSemDsubst NbeSubstWk NbeShiftLaws.
Import ListNotations.

(** * The clauses at normal forms *)

Lemma gbase_gnf_agree A rho delta A' rho' delta' Gamma T X u c c' x :
  gty_same (tyof A rho delta) (tyof A' rho' delta') -> creg c -> creg c' -> cnf c dvar x -> cnf c' dvar x ->
  (gbase A rho delta Gamma T u c /\ gnf Gamma X u c) <-> (gbase A' rho' delta' Gamma T u c' /\ gnf Gamma X u c').
Proof.
  intros St Rc Rc' Hx Hx'; split; intros [Hb Hn]; split.
  - exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ St Rc' Hb).
  - exact (gnf_cnf _ _ _ _ _ _ (proj1 Rc') Hx Hx' Hn).
  - exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (gty_same_sym _ _ St) Rc Hb).
  - exact (gnf_cnf _ _ _ _ _ _ (proj1 Rc) Hx' Hx Hn).
Qed.

(** * Relations at moved closures *)

Section Moved.
  Variable l : nat.

  Lemma cper_iff_r A rho delta A' rho' delta' R c c' : cereg rho -> cereg rho' ->
    teq l A rho delta A' rho' delta' R -> cper A' rho' delta' c c' <-> R c c'.
  Proof.
    intros Gr Gr' D.
    exact (cper_iff l _ _ _ _ _ _ _ _ _ Gr' Gr (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ Gr) (cereg_mono _ Gr')))).
  Qed.

  (** Two derivations at pointwise equal closures relate the same pairs. *)
  Lemma teq_rel_move X r1 d1 X' r1' d1' R1 r2 d2 r2' d2' R2 x y :
    teq l X r1 d1 X' r1' d1' R1 -> teq l X r2 d2 X' r2' d2' R2 ->
    cereg r1 -> cereg r1' -> cereg r2 -> cereg r2' -> ceenv r1 r2 -> seq d1 d2 -> R1 x y -> R2 x y.
  Proof.
    intros D1 D2 G1 G1' G2 G2' Er Ed H.
    apply (proj1 (cper_iff l _ _ _ _ _ _ _ _ _ G2 G2' D2)).
    exact (cper_eenv _ _ _ _ _ _ _ G1 G2 Er Ed (proj2 (cper_iff l _ _ _ _ _ _ _ _ _ G1 G1' D1) H)).
  Qed.

  (** A derivation's relation, renamed, is that of a derivation at the
      renamed closures. *)
  Lemma teq_rel_ren_move X r1 d1 X' r1' d1' R1 xi r2 d2 r2' d2' R2 x y :
    teq l X r1 d1 X' r1' d1' R1 -> teq l X r2 d2 X' r2' d2' R2 ->
    cereg r1 -> cereg r1' -> cereg r2 -> cereg r2' ->
    ceenv (cenv_ren xi r1) r2 -> seq d1 d2 -> ceenv (cenv_ren xi r1') r2' -> seq d1' d2' ->
    R1 x y -> R2 (cren xi x) (cren xi y).
  Proof.
    intros D1 D2 G1 G1' G2 G2' Er Ed Er' Ed' H.
    destruct (cteq_eenv l _ _ _ _ _ _ _ _ _ _ G2 G2' (cereg_ren _ _ G1) (cereg_ren _ _ G1') (ceenv_sym _ _ Er) (seq_sym _ _ Ed)
                (ceenv_sym _ _ Er') (seq_sym _ _ Ed') (ex_intro _ _ D2)) as (R3 & D3).
    exact (teq_rel_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ D3 D2 (cereg_ren _ _ G1) (cereg_ren _ _ G1') G2 G2' Er Ed
      (teq_ren_lvl l _ _ _ _ _ _ _ D1 G1 G1' xi _ _ _ _ D3 (cereg_ren _ _ G1') _ _ H)).
  Qed.

  (** A Σ type's guard: the first projection under every renaming, from
      the relation of the type's first part. *)
  Lemma cper_renamed A rho delta Y rhoY deltaY R A2 rho2 delta2 (R2 : (nat -> nat) -> crel) x :
    cereg rho -> cereg rhoY -> cereg rho2 -> teq l A rho delta Y rhoY deltaY R ->
    (forall xi, teq l A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta)
                  A2 (cenv_ren xi (cenv_shift dvar rho2)) (dcomp dvar delta2) (R2 xi)) ->
    R x x -> forall xi,
    cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) (cren xi x) (cren xi x).
  Proof.
    intros Gr GY G2 D DS Hx xi.
    assert (Rr := cereg_ren xi _ (cereg_shift dvar _ Gr)); assert (Rr2 := cereg_ren xi _ (cereg_shift dvar _ G2)).
    assert (Er : ceenv (cenv_ren xi (cenv_shift dvar rho)) (cenv_ren xi rho))
      by exact (ceenv_ren _ _ _ (ceenv_shift_dvar _ Gr)).
    assert (Er2 : ceenv (cenv_ren xi (cenv_shift dvar rho2)) (cenv_ren xi rho2))
      by exact (ceenv_ren _ _ _ (ceenv_shift_dvar _ G2)).
    destruct (cteq_eenv l _ _ _ _ _ _ _ _ _ _ Rr Rr2 (cereg_ren _ _ Gr) (cereg_ren _ _ G2) Er (dcomp_id_l _) Er2 (dcomp_id_l _)
                (ex_intro _ _ (DS xi))) as (R3 & D3).
    pose proof (teq_ren_lvl l _ _ _ _ _ _ _ D Gr GY xi _ _ _ _ D3 (cereg_ren _ _ G2) _ _ Hx) as H3.
    refine (cper_eenv _ _ _ _ _ _ _ (cereg_ren _ _ Gr) Rr (ceenv_sym _ _ Er) (seq_sym _ _ (dcomp_id_l _))
              (proj2 (cper_iff l _ _ _ _ _ _ _ _ _ (cereg_ren _ _ Gr) (cereg_ren _ _ G2) D3) H3)).
  Qed.
End Moved.

(** * Terms along equal computations *)

Lemma gagree_along l G (Gext : forall j, j < l -> forall A rho rho' delta delta' Gamma T,
    cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
    G j A rho delta Gamma T -> G j A rho' delta' Gamma T)
  A rho delta P E A' rho' delta' P' E' R c c' d d' Gamma T u :
  glu_ l G A rho delta P E -> glu_ l G A' rho' delta' P' E' -> cereg rho -> cereg rho' ->
  gagree R P E P' E' -> R d d' -> creg c -> creg c' -> creg d -> creg d' -> comp_eq c d -> comp_eq c' d' ->
  E Gamma T u c <-> E' Gamma T u c'.
Proof.
  intros D D' Gr Gr' S Hd Rc Rc' Rd Rd' Ec Ec'; split; intros H.
  - apply (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ D' Gr' Rc' (comp_eq_sym _ _ Ec')).
    apply (proj1 (proj2 S _ _ _ _ _ Hd)).
    exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ D Gr Rd Ec H).
  - apply (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ D Gr Rc (comp_eq_sym _ _ Ec)).
    apply (proj2 (proj2 S _ _ _ _ _ Hd)).
    exact (glu_tm_eq l G Gext _ _ _ _ _ _ _ _ _ _ D' Gr' Rd' Ec' H).
Qed.

(** * The universe *)

Section Universe.
  Variable l : nat.
  Hypothesis Gagree : forall j, j < l -> forall A rho delta A' rho' delta' R,
    teq j A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
    forall Gamma T, gels l j A rho delta Gamma T <-> gels l j A' rho' delta' Gamma T.

  Lemma guniv_dir j rho delta rho' delta' R Gamma T u c c' : j < l ->
    teq l (TU j) rho delta (TU j) rho' delta' R -> releq R (uels l j) -> cereg rho -> cereg rho' -> R c c' ->
    guniv_tm (gels l) j rho delta Gamma T u c -> guniv_tm (gels l) j rho' delta' Gamma T u c'.
  Proof.
    intros Hj D ER Gr Gr' Hc (Hb0 & H1 & H2 & H3).
    destruct (proj1 (uels_lt l j Hj _ _) (proj1 (ER _ _) Hc)) as ((Rc & Rc' & Hr) & _).
    destruct (cper_crb l _ _ _ _ _ _ c c' Gr Gr' (ex_intro _ _ D) (proj2 (cper_iff l _ _ _ _ _ _ _ _ _ Gr Gr' D) Hc))
      as (t0 & (m0 & H0) & H0').
    split; [exact (gbase_dir _ _ _ _ _ _ _ _ _ _ _ (tyof_teq l _ _ _ _ _ _ Gr Gr' (ex_intro _ _ D)) Rc' Hb0) | split; [| split]].
    - intros m t Hm; rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr') (proj1 Rc') (ex_intro _ m Hm) H0').
      exact (H1 m0 _ H0).
    - intros A1 d1 Hcode; destruct (Hr (fun n => n) dvar) as [(e & _ & He') | (A2 & d2 & A3 & d3 & R3 & Hc2 & Hc3 & D3)].
      + exfalso; exact (ccne_ccode _ _ _ _ _ (proj1 Rc') He' Hcode).
      + destruct (ccode_unique _ _ _ _ _ _ (proj1 Rc') Hc3 Hcode) as [-> Sd].
        assert (Gl := cereg_code c dvar Rc); assert (Gl' := cereg_code c' dvar Rc').
        refine (gels_ext l j _ _ _ _ _ _ _ (cereg_ren _ _ Gl') Gl' (ceenv_ren_id _) Sd _).
        refine (proj1 (Gagree j Hj _ _ _ _ _ _ _ D3 (cereg_ren _ _ Gl) (cereg_ren _ _ Gl') _ _) _).
        exact (gels_ext l j _ _ _ _ _ _ _ Gl (cereg_ren _ _ Gl) (ceenv_sym _ _ (ceenv_ren_id _)) (seq_refl _) (H2 _ _ Hc2)).
    - intros e He; destruct (Hr (fun n => n) dvar) as [(e0 & He0 & He0') | (A2 & d2 & A3 & d3 & R3 & Hc2 & Hc3 & _)].
      + rewrite (ccne_unique _ _ _ _ (proj1 Rc') He He0'); exact (H3 _ He0).
      + exfalso; exact (ccne_ccode _ _ _ _ _ (proj1 Rc') He Hc3).
  Qed.
End Universe.

(** * A Π or Σ type's parts *)

Section Parts.
  Variables (l : nat) (A A' B B' : ty) (rho rho' : cenv) (delta delta' : stage)
    (PA PA' : (nat -> nat) -> stage -> gtype) (EA EA' : (nat -> nat) -> stage -> gterm)
    (PB PB' : (nat -> nat) -> stage -> comp -> gtype) (EB EB' : (nat -> nat) -> stage -> comp -> gterm)
    (RA : (nat -> nat) -> stage -> crel) (RB : (nat -> nat) -> stage -> comp -> comp -> crel).
  Hypothesis Gr : cereg rho.
  Hypothesis Gr' : cereg rho'.
  Hypothesis HA : forall xi s, teq l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta)
    A' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') (RA xi s).

  Let Rr xi s := cereg_ren xi _ (cereg_shift s _ Gr).
  Let Rr' xi s := cereg_ren xi _ (cereg_shift s _ Gr').

  Lemma parts_cl xi s x : RA xi s x x <-> cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x.
  Proof. exact (iff_sym (cper_iff l _ _ _ _ _ _ _ _ _ (Rr xi s) (Rr' xi s) (HA xi s))). Qed.

  Lemma parts_cr xi s x : RA xi s x x <-> cper A' (cenv_ren xi (cenv_shift s rho')) (dcomp s delta') x x.
  Proof. exact (iff_sym (cper_iff_r l _ _ _ _ _ _ _ _ _ (Rr xi s) (Rr' xi s) (HA xi s))). Qed.

  Lemma parts_refl xi s a a' : RA xi s a a' -> RA xi s a a /\ RA xi s a' a'.
  Proof.
    intros Ra; destruct (proj2 (teq_sym_lvl _ _ _ _ _ _ _ _ (HA xi s) (cereg_mono _ (Rr xi s)) (cereg_mono _ (Rr' xi s)))) as [Hs Ht].
    exact (conj (Ht _ _ _ Ra (Hs _ _ Ra)) (Ht _ _ _ (Hs _ _ Ra) Ra)).
  Qed.

  Lemma parts_agree :
    (forall xi s x, RA xi s x x -> glu_ l (gels l) B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
    (forall xi s x, RA xi s x x -> glu_ l (gels l) B' (ccons x (cenv_ren xi (cenv_shift s rho'))) (dcomp s delta') (PB' xi s x) (EB' xi s x)) ->
    (forall xi s a a', RA xi s a a' -> cereg (ccons a (cenv_ren xi (cenv_shift s rho))) ->
       cereg (ccons a' (cenv_ren xi (cenv_shift s rho'))) ->
       forall P E P' E', glu_ l (gels l) B (ccons a (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) P E ->
       glu_ l (gels l) B' (ccons a' (cenv_ren xi (cenv_shift s rho'))) (dcomp s delta') P' E' -> gagree (RB xi s a a') P E P' E') ->
    forall xi s a a', RA xi s a a' ->
      gagree (RB xi s a a') (PB xi s a) (EB xi s a) (PB' xi s a') (EB' xi s a').
  Proof.
    intros DB DB' IH xi s a a' Ra; destruct (parts_refl _ _ _ _ Ra) as [Ral Rar].
    assert (Rx := proj1 (cper_reg _ _ _ _ _ (proj1 (parts_cl _ _ _) Ral))).
    assert (Rx' := proj1 (cper_reg _ _ _ _ _ (proj1 (parts_cr _ _ _) Rar))).
    exact (IH _ _ _ _ Ra (cereg_ccons _ _ Rx (Rr _ _)) (cereg_ccons _ _ Rx' (Rr' _ _)) _ _ _ _ (DB _ _ _ Ral) (DB' _ _ _ Rar)).
  Qed.
End Parts.
