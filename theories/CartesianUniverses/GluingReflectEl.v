(** Reflection and reification for C4's gluing family (GluingReflectBase.v),
    at a neutral code, whose neutrals read as normal forms ([gnf] at [TEl]
    reads them through [T]'s being the decoding of a neutral), and at a
    decoded code and a Glue type whose cofibration holds, which unfold. Part
    (n4c5a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReflection.v (CartesianCircle)
    for a Glue type whose cofibration holds, and C4-SNe's ComputabilityLaws.v
    (CartesianUniverses_SNe) for neutral codes. Departure: a closure's
    unfolding moves the readback by the model's readback and [crb_unique].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingReflectBase,
    CartesianUniverses.GluingAgree, CartesianUniverses.GluingAgreeFamily,
    CartesianUniverses.GluingLevels, CartesianUniverses.GluingTeq,
    CartesianUniverses.GluingUnglue, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbePerUnfold, CartesianUniverses.NbeRbEl,
    CartesianUniverses.NbeReflectBool, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeUnglueCross, CartesianUniverses.NfOfInv,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingReflectBase.
From Loquat.CartesianUniverses Require Import GluingAgree GluingAgreeFamily GluingLevels GluingTeq GluingUnglue NbeCperStat NbePerUnfold NbeRbEl NbeReflectBool
  NbeSubstWk NbeUnglueCross NfOfInv.
Import ListNotations.

(** * A neutral code *)

Lemma eval_ne_reads t rho delta e n : cereg rho -> ccne (ceval t rho delta) dvar e ->
  eval n t (cat rho (S n)) delta dvar = RBot \/ eval n t (cat rho (S n)) delta dvar = RNf e.
Proof.
  intros Gr He; destruct (eval_ne_above _ _ _ _ Gr He) as (m1 & E).
  pose proof (eval_le n (Nat.max n m1) t (cat rho (S n)) (cat rho (S (Nat.max n m1))) delta dvar
    (Nat.le_max_l _ _) (fun k => cereg_mono _ Gr k _ _ (le_n_S _ _ (Nat.le_max_l _ _)))) as L.
  rewrite (E _ (Nat.le_max_r _ _)) in L; exact (rle_nf_inv _ _ L).
Qed.

(** A type read as the decoding of a neutral equals a decoding. *)
Lemma tyof_ne t rho delta e Gamma T : cereg rho -> ccne (ceval t rho delta) dvar e ->
  tyof (TEl t) rho delta Gamma T -> exists c, ty_eq [] Gamma (TEl c) T.
Proof.
  intros Gr He (N & Rd & Hn & _).
  rewrite (crbty_unique _ _ _ _ _ Gr Rd (crbty_ne_of _ _ _ _ Gr He)) in Hn.
  destruct (nfty_of_inv _ _ _ Hn) as (C0 & (l & c & -> & _) & Eq); exists c; exact Eq.
Qed.

Lemma grr_ne t rho delta e0 : cereg rho -> ccne (ceval t rho delta) dvar e0 ->
  grr (TEl t) rho delta (tyof (TEl t) rho delta)
    (fun Gamma T u c => gbase (TEl t) rho delta Gamma T u c /\ gnf Gamma T u c).
Proof.
  intros Gr He0; split.
  - intros Gamma T u e c Hp He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    assert (Hg : forall m, reflect m (TEl t) (cat rho m) delta e = RBot \/ reflect m (TEl t) (cat rho m) delta e = RNf e).
    { intros [| m]; [now left |]; rewrite reflect_el.
      destruct (eval_ne_reads t rho delta e0 m Gr He0) as [E | E]; rewrite E; [now left | now right]. }
    assert (Hx : exists m, reflect m (TEl t) (cat rho m) delta e = RNf e).
    { destruct (eval_ne_above _ _ _ _ Gr He0) as (m1 & E); exists (S m1); rewrite reflect_el, (E _ (le_n _)); reflexivity. }
    destruct (rcof_nf_reads _ _ _ (proj1 Rc) Hg Hx Hq) as [Hd _].
    destruct (tyof_ne _ _ _ _ _ _ Gr He0 Hp) as (c0 & Eq).
    split; [exact (conj Rc (conj (ne_of_typed _ _ _ _ He) Hp)) |].
    intros m; destruct (Hd m) as [E | E]; rewrite E; (split; [exact I |]); intros t0 Ht; [discriminate |].
    injection Ht as <-.
    exact (nf_of_ty _ _ _ _ _ (nf_ne_el _ _ _ _ (ne_of_ty _ _ _ _ _ He (TE_sym _ _ _ _ Eq))) Eq).
  - intros _ Gamma T u c t0 [_ Hg] _ _ Hc ([| m] & Hr); [discriminate |]; rewrite readback_el in Hr.
    destruct (eval_ne_reads t rho delta e0 m Gr He0) as [E | E]; rewrite E in Hr; [discriminate |].
    exact (proj2 (Hg (S m)) t0 Hr).
Qed.

(** * The clauses that unfold *)

(** The relation of a closure reads back. *)
Lemma cper_crb_self A rho delta c : cereg rho -> cper A rho delta c c -> exists t, crb A rho delta c t.
Proof.
  intros Gr (l & R & D & H).
  destruct (cper_crb l _ _ _ _ _ _ c c Gr Gr (ex_intro _ R D) (ex_intro _ l (ex_intro _ R (conj D H))))
    as (t & Ht & _); exists t; exact Ht.
Qed.

Lemma grr_glue_on a T f B rho delta P E : cereg rho -> decide [] (csubst delta a) = true ->
  grr T rho delta P E -> grr (TGlue a T f B) rho delta P E.
Proof.
  intros Gr Ha [Hr Hb]; split.
  - intros Gamma X u e c Hp He Hc Hq.
    refine (Hr _ _ _ e _ Hp He (proj1 (cper_glue_on _ _ _ _ _ _ _ _ Gr Ha) Hc) _).
    exact (rcof_trans _ _ _ Hq (rcof_reflect_glue_on _ _ _ _ _ _ e (cereg_mono _ Gr) Ha)).
  - intros l Gamma X u c t He Gc Hy Hc Hd.
    pose proof (proj1 (cper_glue_on _ _ _ _ _ _ _ _ Gr Ha) Hc) as Hc'.
    pose proof (proj1 (proj1 (cper_reg _ _ _ _ _ Hc))) as Mc.
    destruct (cper_crb_self _ _ _ _ Gr Hc') as (t' & Ht).
    pose proof (crb_glue_on a T f B _ _ _ _ (cereg_mono _ Gr) Mc Ha Ht) as Ht'.
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) Mc Hd Ht').
    exact (Hb _ _ _ _ _ _ He (gl_glue_on _ _ _ _ _ _ _ _ _ _ _ Ha Gc) Hy Hc' Ht).
Qed.

(** The relation at [TEl t], where [t] reads a code, is at the code's
    decoding. *)
Lemma cper_el_code t rho delta A1 delta1 c c' : cereg rho -> ccode (ceval t rho delta) dvar A1 delta1 ->
  cper (TEl t) rho delta c c' -> cper A1 (ccode_env (ceval t rho delta) dvar) delta1 c c'.
Proof.
  intros Gr Hc (l & R & D & H).
  pose proof (teq_el_l_inv l (uels l) _ _ _ _ _ _ _ _ _ (cereg_mono _ Gr) Hc D) as D'.
  exact (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr D') H).
Qed.

(** A term glued at one side of a derivation, and related to itself by it,
    is glued at the other: at each stage the derivation, shifted, relates the
    two sides' relations. *)
Lemma gl_teq l X r d Y r' d' R Gamma T u c : cereg r -> cereg r' -> teq l X r d Y r' d' R -> R c c ->
  gl l X r d Gamma T u c -> gl l Y r' d' Gamma T u c.
Proof.
  intros Gr Gr' D Hc H s.
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D Gr Gr' s) as (Rs & Ds & Hs).
  pose proof (cereg_shift s _ Gr) as G1; pose proof (cereg_shift s _ Gr') as G2.
  destruct (H s) as (P & E & D1 & He).
  destruct (glu_of_teq _ _ _ _ _ _ _ _ (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ Ds (cereg_mono _ G1) (cereg_mono _ G2))) G2 G1)
    as (P' & E' & D2).
  exists P', E'; split; [exact D2 |].
  exact (proj1 (proj2 (glu_agree _ _ _ _ _ _ _ _ _ _ _ _ Ds G1 G2 D1 D2) _ _ _ _ _ (Hs _ _ Hc)) He).
Qed.

(** A term glued at [TEl t] and in its relation is glued at the decoding of
    the code [t] reads, at some level. *)
Lemma gl_el l t rho delta A1 delta1 Gamma X u c : cereg rho -> ccode (ceval t rho delta) dvar A1 delta1 ->
  cper (TEl t) rho delta c c -> gl l (TEl t) rho delta Gamma X u c ->
  exists l', gl l' A1 (ccode_env (ceval t rho delta) dvar) delta1 Gamma X u c.
Proof.
  intros Gr Hk (k & R & D & Hc) H.
  assert (Ge : cereg (ccode_env (ceval t rho delta) dvar)) by exact (cereg_code _ _ (creg_eval _ _ _ Gr)).
  pose proof (teq_el_l_inv k (uels k) _ _ _ _ _ _ _ _ _ (cereg_mono _ Gr) Hk D) as D'.
  pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D' (cereg_mono _ Ge) (cereg_mono _ Gr))) as Ds.
  exists (max k l); refine (gl_teq _ _ _ _ _ _ _ _ _ _ _ _ Gr Ge (teq_cumu_max_l _ l _ _ _ _ _ _ _ Ds) Hc _).
  exact (gl_cumu l _ _ _ _ _ _ _ _ (Nat.le_max_r k l) H).
Qed.

Lemma grr_el t rho delta A1 delta1 P E : cereg rho -> ccode (ceval t rho delta) dvar A1 delta1 ->
  grr A1 (ccode_env (ceval t rho delta) dvar) delta1 P E -> grr (TEl t) rho delta P E.
Proof.
  intros Gr Hk [Hr Hb]; split.
  - intros Gamma X u e c Hp He Hc Hq.
    refine (Hr _ _ _ e _ Hp He (cper_el_code _ _ _ _ _ _ _ Gr Hk Hc) _).
    exact (rcof_trans _ _ _ Hq (rcof_reflect_el _ _ _ _ _ e (cereg_mono _ Gr) Hk)).
  - intros l Gamma X u c t0 He Gc Hy Hc Hd.
    destruct (gl_el _ _ _ _ _ _ _ _ _ _ Gr Hk Hc Gc) as (l' & Gc').
    pose proof (cper_el_code _ _ _ _ _ _ _ Gr Hk Hc) as Hc'.
    pose proof (proj1 (proj1 (cper_reg _ _ _ _ _ Hc))) as Mc.
    destruct (cper_crb_self _ _ _ _ (cereg_code _ _ (creg_eval _ _ _ Gr)) Hc') as (t' & Ht).
    pose proof (crb_el _ _ _ _ _ _ _ (cereg_mono _ Gr) Mc Hk Ht) as Ht'.
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) Mc Hd Ht'); exact (Hb _ _ _ _ _ _ He Gc' Hy Hc' Ht).
Qed.

(** * Examples *)

(** At a Glue type whose cofibration always holds, reflection is at its [T]. *)
Example grr_glue_top f B rho delta P E : cereg rho -> grr TBool rho delta P E ->
  grr (TGlue (ceq d0 d0) TBool f B) rho delta P E.
Proof. intros Gr; apply grr_glue_on; [exact Gr | reflexivity]. Qed.
