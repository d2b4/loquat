(** The parts of the closure of C5's gluing family (Gluing.v) under judgmental
    equality (GluingConv.v): the parts its clauses share at equal types and
    terms, the type that a closed head reads as, and that a glued term is
    typed. Part (n5d2) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingConvParts.v
    (CartesianUniverses), with the readings [tyof_nat], [tyof_empty] and
    [tyof_unit] and the cases of C5's new clauses.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export Gluing.
From Loquat.CartesianTarget Require Import NbeCompleteness NfOfInv NfOfNbe Presupposition.
Import ListNotations.

(** * The clauses' parts *)

Lemma tyof_conv A rho delta Gamma T T' : tyof A rho delta Gamma T -> ty_eq [] Gamma T T' ->
  tyof A rho delta Gamma T'.
Proof.
  intros (N & Hr & Hn & Hb) E; exists N; split; [exact Hr | split; [exact (nt_conv _ _ _ _ Hn E) |]].
  destruct (nbe_complete_ty _ _ _ E) as (X & HX & HX').
  rewrite (nbety_fun _ _ _ _ Hb HX); exact HX'.
Qed.

Lemma tm_eq_conv_typed Gamma T T' u u' : ty_eq [] Gamma T T' -> tm_eq [] Gamma u u' T ->
  has_ty [] Gamma u' T'.
Proof. intros E Eu; exact (T_conv _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ Eu)) E). Qed.

Lemma gbase_conv A rho delta Gamma T T' u u' c : gbase A rho delta Gamma T u c ->
  ty_eq [] Gamma T T' -> tm_eq [] Gamma u u' T -> gbase A rho delta Gamma T' u' c.
Proof.
  intros (Rc & _ & Ht) E Eu; split; [exact Rc | split; [exact (tm_eq_conv_typed _ _ _ _ _ E Eu) |]].
  exact (tyof_conv _ _ _ _ _ _ Ht E).
Qed.

Lemma gnf_conv Gamma T T' u u' c : gnf Gamma T u c -> ty_eq [] Gamma T T' -> tm_eq [] Gamma u u' T ->
  gnf Gamma T' u' c.
Proof.
  intros H E Eu m; destruct (H m) as [Hn Hf]; split; [exact Hn |].
  intros t Ht; exact (nf_conv _ _ _ _ _ _ (Hf t Ht) Eu E).
Qed.

(** A term judgmentally equal to one glued at the circle is glued. *)
Lemma gs1_tm_eq Delta u u' c : gs1 Delta u c -> tm_eq [] Delta u u' TS1 -> gs1 Delta u' c.
Proof.
  destruct 1 as [Delta u c t Hc Hh Hu | Delta u c r r' a a0 t' b Hc Ha E1 E2 Hu Ht Hw]; intros Huu.
  - pose proof (has_ty_wf_ty _ _ _ _ (nf_of_typed _ _ _ _ Hu)) as HW.
    exact (gs1_nf _ _ _ _ Hc Hh (nf_conv _ _ _ _ _ _ Hu Huu (TE_refl _ _ _ HW))).
  - exact (gs1_hcom _ _ _ _ _ _ _ _ _ Hc Ha E1 E2 (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Huu) Hu) Ht Hw).
Qed.

(** A type read as a closed head equals that head. *)
Lemma tyof_bool rho delta Gamma T : tyof TBool rho delta Gamma T -> ty_eq [] Gamma T TBool.
Proof.
  intros (N & (m & Hr) & Hn & _); destruct m; cbn in Hr; [discriminate |]; injection Hr as <-.
  destruct (nfty_of_inv _ _ _ Hn) as (C0 & [-> _] & E); exact (TE_sym _ _ _ _ E).
Qed.

Lemma tyof_s1 rho delta Gamma T : tyof TS1 rho delta Gamma T -> ty_eq [] Gamma T TS1.
Proof.
  intros (N & (m & Hr) & Hn & _); destruct m; cbn in Hr; [discriminate |]; injection Hr as <-.
  destruct (nfty_of_inv _ _ _ Hn) as (C0 & [-> _] & E); exact (TE_sym _ _ _ _ E).
Qed.

Lemma tyof_nat rho delta Gamma T : tyof TNat rho delta Gamma T -> ty_eq [] Gamma T TNat.
Proof.
  intros (N & (m & Hr) & Hn & _); destruct m; cbn in Hr; [discriminate |]; injection Hr as <-.
  destruct (nfty_of_inv _ _ _ Hn) as (C0 & [-> _] & E); exact (TE_sym _ _ _ _ E).
Qed.

Lemma tyof_empty rho delta Gamma T : tyof TEmpty rho delta Gamma T -> ty_eq [] Gamma T TEmpty.
Proof.
  intros (N & (m & Hr) & Hn & _); destruct m; cbn in Hr; [discriminate |]; injection Hr as <-.
  destruct (nfty_of_inv _ _ _ Hn) as (C0 & [-> _] & E); exact (TE_sym _ _ _ _ E).
Qed.

Lemma tyof_unit rho delta Gamma T : tyof TUnit rho delta Gamma T -> ty_eq [] Gamma T TUnit.
Proof.
  intros (N & (m & Hr) & Hn & _); destruct m; cbn in Hr; [discriminate |]; injection Hr as <-.
  destruct (nfty_of_inv _ _ _ Hn) as (C0 & [-> _] & E); exact (TE_sym _ _ _ _ E).
Qed.

Lemma tyof_univ j rho delta Gamma T : tyof (TU j) rho delta Gamma T -> ty_eq [] Gamma T (TU j).
Proof.
  intros (N & (m & Hr) & Hn & _); destruct m; cbn in Hr; [discriminate |]; injection Hr as <-.
  destruct (nfty_of_inv _ _ _ Hn) as (C0 & [-> _] & E); exact (TE_sym _ _ _ _ E).
Qed.

(** The type of an equality is well formed. *)
Lemma tm_eq_ty_refl Gamma u u' T : tm_eq [] Gamma u u' T -> ty_eq [] Gamma T T.
Proof.
  intros E; exact (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ E)))).
Qed.

(** * A glued term is typed *)

Lemma glu_tm_typed l G A rho delta P E : glu_ l G A rho delta P E ->
  forall Gamma T u c, E Gamma T u c -> has_ty [] Gamma u T.
Proof.
  induction 1 as
    [ rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE | rho delta P E HP HE
    | rho delta P E HP HE | j rho delta P E Hj HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A a0 a1 rho delta PA EA P E HA IHA HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A a0 a1 rho delta PA EA PP EP P E HA IHA HPP IHP HP HE
    | a T f B rho delta PB EB PT ET PF EF P E Hoff HB IHB HT IHT HF IHF HP HE
    | a T f B rho delta P E Hon HT IHT | t rho delta A1 delta1 P E Hc HD IHD
    | t rho delta e P E Hn HP HE ]; intros Gamma X u c H;
    try (apply HE in H; exact (proj1 (proj2 (proj1 H)))).
  - exact (IHT _ _ _ _ H).
  - exact (IHD _ _ _ _ H).
Qed.

(** * Examples *)

(** Equal types read the same, so [bool]'s reading at [bool] is one at the
    decoding of its code. *)
Example tyof_bool_el rho delta j :
  tyof TBool rho delta [] TBool -> tyof TBool rho delta [] (TEl (cbool j)).
Proof.
  intros H; exact (tyof_conv _ _ _ _ _ _ H (TE_sym _ _ _ _ (TE_El_bool _ _ _ (C_nil _)))).
Qed.
