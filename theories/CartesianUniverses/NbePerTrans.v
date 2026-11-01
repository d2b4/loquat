(** Toward the transitivity of C4's equality of type closures
    (NbePer.v), at environments monotone in the fuel, given that the
    relations at the universes below the level are regular, symmetric
    and transitive: left irrelevance, the relation of a derivation
    determined by its right closure; cross irrelevance, the relations of
    two derivations that meet at a closure equal; the uniqueness of a
    monotone computation's neutral code; and the folding of a right
    closure back from its head ([teq_fold_r]), by which transitivity,
    part (n3d4d2), inverts the second derivation at a right closure at
    its head. Part (n3d4d1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following McTT,
    theories/Core/Semantic/PER/Lemmas.v at commit 2643df3 (MIT), whose
    [per_univ_elem_left_irrel] and [per_univ_elem_cross_irrel] follow
    from symmetry and right irrelevance, as here, and whose
    [per_univ_elem_trans] compares the relations at the meeting closure
    by cross irrelevance. Departure: [teq_] unfolds right closures only
    against a left closure at its head, so [teq_fold_r], which McTT does
    not need, carries a derivation to every right closure at its head
    through the unfoldings, with NbePerUnfold.v's lemmas.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerSym, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbePerSym.

(** A monotone computation reads at most one neutral code at a stage. *)
Lemma ccne_unique c sigma e e' : cmono c -> ccne c sigma e -> ccne c sigma e' -> e = e'.
Proof.
  intros Hc (m & E) (m' & E').
  pose proof (Hc m (max m m') (Nat.le_max_l _ _) sigma) as H1.
  pose proof (Hc m' (max m m') (Nat.le_max_r _ _) sigma) as H2.
  rewrite E in H1; rewrite E' in H2; cbn in H1, H2; rewrite H1 in H2; congruence.
Qed.

Section Trans.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).

(** * Left and cross irrelevance *)

(** The relation of a derivation is determined by its right closure. *)
Lemma teq_irrel_l A rho delta A2 rho2 delta2 Y rhoY deltaY R R2 :
  cenv_mono rho -> cenv_mono rho2 -> cenv_mono rhoY ->
  teq_ l U A rho delta Y rhoY deltaY R -> teq_ l U A2 rho2 delta2 Y rhoY deltaY R2 -> releq R R2.
Proof.
  intros Hr Hr2 HY H H2.
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ H Hr HY)) HY
           l U _ _ _ _ (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ H2 Hr2 HY)) Hr2).
  intros; apply releq_refl.
Qed.

(** The relations of two derivations that meet at a closure are equal. *)
Lemma teq_irrel_x A rho delta Y rhoY deltaY Z rhoZ deltaZ R R2 :
  cenv_mono rho -> cenv_mono rhoY -> cenv_mono rhoZ ->
  teq_ l U A rho delta Y rhoY deltaY R -> teq_ l U Y rhoY deltaY Z rhoZ deltaZ R2 -> releq R R2.
Proof.
  intros Hr HY HZ H H2.
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ H Hr HY)) HY
           l U _ _ _ _ H2 HZ).
  intros; apply releq_refl.
Qed.

(** * Folding a right closure back from its head *)

(** A derivation [K] from a closure at its head reaches its right
    closure from a right closure at its head by unfolding, so a
    derivation from [A] to every closure at its head that [K]'s left
    closure reaches, unfolded alike, reaches [K]'s right closure. *)
Lemma teq_fold_r A rho delta Y0 rho0 delta0 R0 R :
  cenv_mono rho -> teq_ l U A rho delta Y0 rho0 delta0 R0 ->
  forall A' rho' delta' A'' rho'' delta'' R',
  teq_ l U A' rho' delta' A'' rho'' delta'' R' -> lhead A' rho' delta' -> cenv_mono rho'' ->
  (forall A2 rho2 delta2, lhead A2 rho2 delta2 -> cenv_mono rho2 ->
     teq_ l U A' rho' delta' A2 rho2 delta2 R' -> teq_ l U A rho delta A2 rho2 delta2 R) ->
  teq_ l U A rho delta A'' rho'' delta'' R.
Proof.
  intros Hr D0 A' rho' delta' A'' rho'' delta'' R' K; pose proof K as K'; revert K'.
  induction K; intros K' Hl Hr2 F.
  all: try solve [apply F; [first [exact I | assumption] | exact Hr2 | exact K']].
  - unfold lhead in Hl; congruence.
  - apply teq_glue_r_any; [apply IHK; assumption | exact Hr | exact H0].
  - destruct H as (A1 & d1 & Hc); destruct (Hl _ _ Hc).
  - apply (teq_el_r_any _ _ _ _ _ _ _ _ _ D0 Hr _ _ _ _ H0).
    intros A1 d1 Hc; apply H2; [exact Hc | apply H1, Hc | exact Hl | apply cenv_mono_code, cmono_eval, Hr2 | exact F].
  - pose proof H as (e & e' & _ & He' & _).
    apply F; [exact (lhead_ne _ _ _ e' Hr2 He') | exact Hr2 | exact K'].
Qed.

End Trans.

(** * Examples *)

(** Every derivation into [bool], at monotone environments, has the
    relation at [bool]; at the level [0] no universe is related. *)
Example teq_bool_rel_r A rho delta rho' delta' R :
  cenv_mono rho -> cenv_mono rho' -> teq 0 A rho delta TBool rho' delta' R -> releq R bool_rel.
Proof.
  intros Hr Hr' H.
  exact (teq_irrel_l 0 (uels 0) (fun j Hj => ltac:(lia)) (fun j Hj => ltac:(lia)) _ _ _ _ _ _ _ _ _ _ _
    Hr Hr' Hr' H (teq_bool_any 0 rho' delta' rho' delta')).
Qed.
