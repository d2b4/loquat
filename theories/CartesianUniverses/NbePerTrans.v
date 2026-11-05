(** Toward the transitivity of C4's equality of type closures
    (NbePer.v), at environments monotone in the fuel, given that the
    relations at the universes below the level are regular, symmetric
    and transitive: left irrelevance, the relation of a derivation
    determined by its right closure; cross irrelevance, the relations of
    two derivations that meet at a closure equal; the uniqueness of a
    monotone computation's neutral code; and the folding of a right
    closure back from its head ([teq_fold_r]), by which transitivity,
    part (n3d4d2) (NbePerTransitivity.v), inverts the second derivation
    at a right closure at its head; and the composition of the ungluing
    premises of [teq_glue], which transitivity takes at a Glue type off
    its cofibration. Part (n3d4d1) of C4's Norm (docs/plans/c4-norm.md),
    with the ungluings from part (n3d4d2), and the move of a derivation
    along an equal relation ([teq_releq]), from NbePerLeft.v in part
    (n3d8g7c4a2b1c2b2), for NbeElUniv.v.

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

(** * Ungluings *)

(** The ungluing premises of [teq_glue] compose: [u], [u'] and [u'']
    unglue at the three closures, [P] and [P'] are the cofibrations of
    the first two, and [R0] and [T0] are the first derivation's
    relations at the base and the parts, [R1] and [T1] the second's. *)
Lemma unglue_trans_l (R0 R1 : crel) (T0 T1 : stage -> crel) (P P' : stage -> Prop)
    (sh : stage -> comp -> comp) (u u' u'' : comp -> comp) :
  per R0 -> releq R0 R1 -> (forall s, P s -> per (T0 s)) -> (forall s, P s -> releq (T0 s) (T1 s)) ->
  (forall s, P' s -> P s) ->
  (forall c c', creg c -> creg c' -> R0 (u c) (u c') ->
     (forall s, P s -> T0 s (sh s c) (sh s c')) -> R0 (u c) (u' c')) ->
  (forall c c', creg c -> creg c' -> R1 (u' c) (u' c') ->
     (forall s, P' s -> T1 s (sh s c) (sh s c')) -> R1 (u' c) (u'' c')) ->
  forall c c', creg c -> creg c' -> R0 (u c) (u c') ->
  (forall s, P s -> T0 s (sh s c) (sh s c')) -> R0 (u c) (u'' c').
Proof.
  intros [S T] E PT ET HP F G c c' Cc Cc' Hb Ht.
  pose proof (F c c' Cc Cc' Hb Ht) as X.
  assert (Y : R0 (u' c') (u' c')) by (eapply T; [apply S, X | exact X]).
  assert (Z : forall s, P' s -> T1 s (sh s c') (sh s c')).
  { intros s Hs; apply HP in Hs; apply (ET s Hs); destruct (PT s Hs) as [S' T'].
    eapply T'; [apply S', Ht, Hs | apply Ht, Hs]. }
  eapply T; [exact X | apply E, (G c' c' Cc' Cc' (proj1 (E _ _) Y) Z)].
Qed.

Lemma unglue_trans_r (R0 R1 : crel) (T0 T1 : stage -> crel) (P P' : stage -> Prop)
    (sh : stage -> comp -> comp) (u u' u'' : comp -> comp) :
  per R0 -> releq R0 R1 -> (forall s, P s -> per (T0 s)) -> (forall s, P s -> releq (T0 s) (T1 s)) ->
  (forall s, P' s -> P s) ->
  (forall c c', creg c -> creg c' -> R0 (u' c) (u' c') ->
     (forall s, P s -> T0 s (sh s c) (sh s c')) -> R0 (u c) (u' c')) ->
  (forall c c', creg c -> creg c' -> R1 (u'' c) (u'' c') ->
     (forall s, P' s -> T1 s (sh s c) (sh s c')) -> R1 (u' c) (u'' c')) ->
  forall c c', creg c -> creg c' -> R0 (u'' c) (u'' c') ->
  (forall s, P s -> T0 s (sh s c) (sh s c')) -> R0 (u c) (u'' c').
Proof.
  intros [S T] E PT ET HP F G c c' Cc Cc' Hb Ht.
  assert (X : R0 (u' c) (u'' c')).
  { apply E, G; [exact Cc | exact Cc' | apply E, Hb |].
    intros s Hs; apply HP in Hs; apply (ET s Hs), Ht, Hs. }
  assert (Y : R0 (u' c) (u' c)) by (eapply T; [exact X | apply S, X]).
  assert (Z : forall s, P s -> T0 s (sh s c) (sh s c)).
  { intros s Hs; destruct (PT s Hs) as [S' T']. eapply T'; [apply Ht, Hs | apply S', Ht, Hs]. }
  eapply T; [exact (F c c Cc Cc Y Z) | exact X].
Qed.

(** A derivation moves along an equal relation. *)
Lemma teq_releq l U A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> forall R', releq R' R ->
  teq_ l U A rho delta A' rho' delta' R'.
Proof.
  induction 1; intros R2 E.
  all: try (econstructor; solve [eassumption | eapply releq_trans; eassumption | eauto]).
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
  - destruct (proj1 H) as (A1 & d1 & Hc); destruct (Hl _ _ Hc).
  - apply (teq_el_r_any _ _ _ _ _ _ _ _ _ D0 Hr _ _ _ Rn _ H0); [| exact H3 | exact H5 | exact H7].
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
