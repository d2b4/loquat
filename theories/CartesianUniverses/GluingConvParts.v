(** The parts of the closure of C4's gluing family (Gluing.v) under
    judgmental equality (GluingConv.v): the parts its clauses share at equal
    types and terms, the type that a closed head reads as, and that a glued
    term is typed. Part (n4c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingConv.v (CartesianCircle) for
    [gs1_tm_eq], over the clauses of GluingClauses.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Gluing, CartesianUniverses.NbeCompleteness,
    CartesianUniverses.NfOfInv, CartesianUniverses.NfOfNbe,
    CartesianUniverses.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export Gluing.
From Loquat.CartesianUniverses Require Import NbeCompleteness NfOfInv NfOfNbe Presupposition.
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
Lemma gs1_tm_eq Delta u u' a : gs1 Delta u a -> tm_eq [] Delta u u' TS1 -> gs1 Delta u' a.
Proof.
  destruct 1 as [Delta u Hu | Delta u t Hh Hu | Delta u r r' c t w t' b Hc Hu Ht Hw]; intros Huu.
  - exact (gs1_bot _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ Huu))).
  - pose proof (has_ty_wf_ty _ _ _ _ (nf_of_typed _ _ _ _ Hu)) as HW.
    exact (gs1_nf _ _ _ Hh (nf_conv _ _ _ _ _ _ Hu Huu (TE_refl _ _ _ HW))).
  - exact (gs1_hcom _ _ _ _ _ _ _ _ _ Hc (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ Huu) Hu) Ht Hw).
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
    [ rho delta P E HP HE | rho delta P E HP HE | j rho delta P E Hj HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A B rho delta PA EA PB EB P E HA IHA HB IHB HP HE
    | A a0 a1 rho delta PA EA P E HA IHA HP HE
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
