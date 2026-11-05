(** The irrelevance of C4's equality of type closures (NbePer.v): the
    relation of a derivation of [teq_] is determined, up to [releq], by
    its left closure, at environments monotone in the fuel, whatever
    the right closure, the level and the relations at the universes,
    where these agree below both levels. With it, the facts it rests
    on: the relations of [teq_] hold of regular computations only; a
    monotone computation that reads a neutral code reads no code; the
    environment of a monotone computation's codes is monotone; and a
    derivation whose left closure is at its head may be taken with its
    right closure at its head too. Part (n3d4a) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following McTT,
    theories/Core/Semantic/PER/Lemmas.v at commit 2643df3 (MIT), whose
    [per_univ_elem_right_irrel] proves the same by induction on the
    first derivation and inversion of the second. Departures: [teq_]
    unfolds Glue types whose cofibration holds and the decodings of
    codes, on the right only against a left closure at its head, so
    the second derivation is first moved to a right closure at its
    head ([teq_rhead]); and which shape a closure [TEl t] takes depends
    on what [t] reads, so the environments are asked monotone in the
    fuel.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerLevels, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbePerLevels.

(** * Readings of codes *)

(** A monotone computation that reads a neutral code at a stage reads
    no code there. *)
Lemma ccne_ccode c sigma e A delta : cmono c -> ccne c sigma e -> ~ ccode c sigma A delta.
Proof.
  intros Hc (m & E) (m' & rho & E').
  pose proof (Hc m (max m m') (Nat.le_max_l _ _) sigma) as H1.
  pose proof (Hc m' (max m m') (Nat.le_max_r _ _) sigma) as H2.
  rewrite E in H1; rewrite E' in H2; cbn in H1; rewrite H1 in H2; exact H2.
Qed.
(** A computation that reads a code at every stage reads no neutral
    code, so it meets the last premise of [teq_el_l] and [teq_el_r]
    at once. *)
Lemma ccode_all_ne c sigma e : cmono c ->
  (forall sigma, exists A1 delta1, ccode c sigma A1 delta1) -> ~ ccne c sigma e.
Proof. intros M H He; destruct (H sigma) as (A1 & d1 & Hc); exact (ccne_ccode _ _ _ _ _ M He Hc). Qed.


(** The environment of a monotone computation's codes is monotone. *)
Lemma cenv_mono_code c sigma : cmono c -> cenv_mono (ccode_env c sigma).
Proof.
  intros Hc k m m' Hm tau; unfold ccode_env, rd_cenv.
  pose proof (Hc m m' Hm sigma) as H.
  destruct (c m sigma); try exact I.
  destruct (c m' sigma); try contradiction.
  apply H.
Qed.

(** A regular computation is monotone. *)
Lemma creg_mono c : creg c -> cmono c.
Proof. intros [H _]; exact H. Qed.

(** [TEl t] is not at its head where [t] reads a code. *)
Lemma lhead_el t rho delta A1 delta1 :
  ccode (ceval t rho delta) dvar A1 delta1 -> ~ lhead (TEl t) rho delta.
Proof. intros H H'; exact (H' _ _ H). Qed.

(** [TEl t] is at its head where [t] reads a neutral code. *)
Lemma lhead_ne t rho delta e :
  cenv_mono rho -> ccne (ceval t rho delta) dvar e -> lhead (TEl t) rho delta.
Proof. intros Hr H A1 delta1; apply (ccne_ccode _ _ e); [apply cmono_eval |]; assumption. Qed.

(** * Regularity of the relations *)

Section Laws.

Variables (l : nat) (U : nat -> crel).

(** The relations at the universes below the level hold of regular
    computations only. *)
Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.

Lemma teq_creg A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> forall c c', R c c' -> creg c /\ creg c'.
Proof.
  induction 1; intros c c' Hc;
    try match goal with H : releq _ _ |- _ => apply H in Hc end;
    unfold bool_rel, s1_rel in Hc; try tauto.
  - eapply U_creg; eassumption.
  - eauto.
  - eauto.
  - destruct (H dvar) as (A1 & delta1 & Hc0); eauto.
  - destruct (H0 dvar) as (A1 & delta1 & Hc0); eauto.
Qed.

(** * Moving a right closure to its head *)

(** A derivation whose left closure is at its head relates it to a
    closure at its head, by unfolding the right closure. *)
Lemma teq_rhead A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cenv_mono rho' -> lhead A rho delta ->
  exists A2 rho2 delta2, cenv_mono rho2 /\ lhead A2 rho2 delta2 /\
    teq_ l U A rho delta A2 rho2 delta2 R.
Proof.
  induction 1; intros Hr' Hl.
  all: try solve [eexists; exists rho', delta'; split; [eassumption | split; [| econstructor; eassumption]];
                  (exact I || assumption)].
  - unfold lhead in Hl; congruence.
  - exact (IHteq_ Hr' Hl).
  - destruct (H dvar) as (A1 & delta1 & Hc0); destruct (Hl _ _ Hc0).
  - destruct (H0 dvar) as (A1 & delta1 & Hc0).
    exact (H2 _ _ Hc0 (cenv_mono_code _ _ (cmono_eval _ _ _ Hr')) Hl).
  - exists (TEl t'), rho', delta'; split; [exact Hr' | split; [| eapply teq_ne; eassumption]].
    destruct H as (e & e' & _ & He' & _).
    apply (lhead_ne _ _ _ e' Hr' He').
Qed.

End Laws.

(** * Irrelevance *)

(** Monotonicity of the environments of the parts of a derivation. *)
Ltac mono := repeat first [assumption | apply cenv_mono_ren | apply cenv_mono_shift |
  apply cmono_ccons | apply cenv_mono_code | apply cmono_eval | apply creg_mono].

(** Moves [K] to a right closure at its head, by [Hl], and inverts it,
    dismissing the constructors that need a right closure off its
    head. *)
Ltac irrel_head K Hr2 Hl :=
  let Hh3 := fresh "Hh3" in let K3 := fresh "K3" in
  destruct (teq_rhead _ _ _ _ _ _ _ _ _ K Hr2 Hl) as (? & ? & ? & ? & Hh3 & K3); clear K;
  inversion K3; subst;
  try (unfold lhead in Hh3; congruence);
  try (match goal with H : forall _, exists _ _, ccode _ _ _ _ |- _ =>
         let Hc := fresh in destruct (H dvar) as (? & ? & Hc); destruct (Hh3 _ _ Hc) end).

(** Two relations equal to a third. *)
Ltac releq_by := eapply releq_trans; [eassumption | apply releq_sym; eassumption].

(** The relation of a derivation is determined by its left closure. *)
Theorem teq_irrel l U A rho delta A' rho' delta' R :
  (forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c') ->
  teq_ l U A rho delta A' rho' delta' R -> cenv_mono rho ->
  forall l' U' A'' rho'' delta'' R',
  teq_ l' U' A rho delta A'' rho'' delta'' R' -> cenv_mono rho'' ->
  (forall j, j < l -> j < l' -> releq (U j) (U' j)) -> releq R R'.
Proof.
  intros HU H1; induction H1; intros Hr l2 U2 A2 r2 d2 R2 K Hr2 HUU.
  - irrel_head K Hr2 I. releq_by.
  - irrel_head K Hr2 I. releq_by.
  - irrel_head K Hr2 I. eapply releq_trans; [eassumption |].
    eapply releq_trans; [apply HUU; eassumption | apply releq_sym; eassumption].
  - (* Π *)
    irrel_head K Hr2 I.
    assert (EA : forall xi sigma, releq (RA xi sigma) (RA0 xi sigma))
      by (intros xi sigma; eapply H0; [mono | apply H7 | mono | exact HUU]).
    assert (EB : forall xi sigma a a', RA xi sigma a a' -> releq (RB xi sigma a a') (RB0 xi sigma a a')).
    { intros xi sigma a a' Ha.
      destruct (teq_creg _ _ HU _ _ _ _ _ _ _ (H xi sigma) _ _ Ha) as [Ca Ca'].
      eapply H2; [exact Ha | mono | apply H8, EA, Ha | mono | exact HUU]. }
    intros c c'; rewrite (H3 c c'), (H15 c c').
    split; intros (Cc & Cc' & Hf); split; [exact Cc | split; [exact Cc' |] | exact Cc | split; [exact Cc' |]];
      intros xi sigma a a' Ha.
    + pose proof (proj2 (EA xi sigma a a') Ha) as Ha'. apply (EB _ _ _ _ Ha'), Hf, Ha'.
    + apply (EB _ _ _ _ Ha), Hf, EA, Ha.
  - (* Σ *)
    irrel_head K Hr2 I.
    assert (EA0 : releq RA0 RA1) by (eapply IHteq_; [exact Hr | exact H11 | exact H8 | exact HUU]).
    assert (EB0 : forall a a', RA0 a a' -> releq (RB0 a a') (RB1 a a')).
    { intros a a' Ha. destruct (teq_creg _ _ HU _ _ _ _ _ _ _ H1 _ _ Ha) as [Ca Ca'].
      eapply H0; [exact Ha | mono | apply H12, EA0, Ha | mono | exact HUU]. }
    assert (EA : forall xi sigma, releq (RA xi sigma) (RA2 xi sigma))
      by (intros xi sigma; eapply H3; [mono | apply H13 | mono | exact HUU]).
    assert (EB : forall xi sigma a a', RA xi sigma a a' -> releq (RB xi sigma a a') (RB2 xi sigma a a')).
    { intros xi sigma a a' Ha.
      destruct (teq_creg _ _ HU _ _ _ _ _ _ _ (H2 xi sigma) _ _ Ha) as [Ca Ca'].
      eapply H5; [exact Ha | mono | apply H14, EA, Ha | mono | exact HUU]. }
    intros c c'; rewrite (H7 c c'), (H22 c c').
    split; intros (Cc & Cc' & Ha & Hb & Hn & Hs);
      (split; [exact Cc | split; [exact Cc' | split; [| split; [| split]]]]).
    + apply EA0, Ha.
    + apply (EB0 _ _ Ha), Hb.
    + intros d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha2 e' He'.
      pose proof (proj2 (EA xi sigma a a') Ha2) as Ha3.
      apply (EB _ _ _ _ Ha3), (Hn d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha3 e' He').
    + intros d xi sigma a Hd Ha2.
      pose proof (proj2 (EA xi sigma _ _) Ha2) as Ha3.
      apply (EB _ _ _ _ Ha3), (Hs d xi sigma a Hd Ha3).
    + apply EA0, Ha.
    + pose proof (proj2 (EA0 _ _) Ha) as Ha'. apply (EB0 _ _ Ha'), Hb.
    + intros d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' Ha2 e' He'.
      apply (EB _ _ _ _ Ha2), (Hn d xi sigma m A1 B1 rho1 delta1 e Hd Hm a a' (proj1 (EA _ _ _ _) Ha2) e' He').
    + intros d xi sigma a Hd Ha2.
      apply (EB _ _ _ _ Ha2), (Hs d xi sigma a Hd (proj1 (EA _ _ _ _) Ha2)).
  - (* paths *)
    irrel_head K Hr2 I.
    clear H H1 H2 K3.
    assert (E : forall sigma r, releq (RA sigma r) (RA2 sigma r))
      by (intros sigma r; eapply H0; [mono | apply H8 | mono | exact HUU]).
    assert (E0 : releq RA0 RA3) by (eapply IHteq_1; [exact Hr | exact H9 | exact H4 | exact HUU]).
    assert (E1 : releq RA1 RA4) by (eapply IHteq_2; [exact Hr | exact H10 | exact H4 | exact HUU]).
    intros c c'; rewrite (H3 c c'), (H19 c c').
    split; intros (Cc & Cc' & Hp & P0 & P0' & P1 & P1'); (split; [exact Cc | split; [exact Cc' |]]);
      (split; [intros sigma r; apply E, Hp |
        split; [apply E0, P0 | split; [apply E0, P0' | split; [apply E1, P1 | apply E1, P1']]]]).
  - (* Glue types off their cofibration *)
    irrel_head K Hr2 H.
    assert (EB0 : releq RB0 RB1) by (eapply IHteq_; [exact Hr | exact H23 | exact H15 | exact HUU]).
    assert (ET : forall sigma, Decision.decide nil (csubst (dcomp sigma delta) a) = true ->
                   releq (RT sigma) (RT0 sigma))
      by (intros sigma Hs; eapply H6; [exact Hs | mono | apply H25, Hs | mono | exact HUU]).
    intros c c'; rewrite (H14 c c'); match goal with HR : releq R2 _ |- _ => rewrite (HR c c') end.
    split; intros (Cc & Cc' & Hb & Ht); (split; [exact Cc | split; [exact Cc' | split]]).
    + apply EB0, Hb.
    + intros sigma Hs; apply (ET _ Hs), Ht, Hs.
    + apply EB0, Hb.
    + intros sigma Hs; apply (ET _ Hs), Ht, Hs.
  - (* Glue types on their cofibration *)
    inversion K; subst.
    all: try (unfold lhead in *; congruence).
    eapply IHteq_; eassumption.
  - eapply IHteq_; eassumption.
  - (* decodings *)
    inversion K; subst.
    all: destruct (H dvar) as (A1 & d1 & Hc).
    all: try (match goal with Hl : lhead (TEl _) _ _ |- _ => destruct (Hl _ _ Hc) end).
    all: try (match goal with He : exists e e', ccne _ dvar e /\ _ |- _ =>
                destruct He as (e & ? & He & _);
                destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr) He Hc) end).
    eapply (H1 _ _ Hc); [mono | match goal with HK : forall _ _, ccode _ dvar _ _ -> _ |- _ => apply HK, Hc end
      | exact Hr2 | exact HUU].
  - destruct (H0 dvar) as (A1 & d1 & Hc).
    eapply (H2 _ _ Hc); [exact Hr | exact K | mono | exact HUU].
  - (* neutral codes *)
    pose proof H as H'; destruct H' as (e & e' & He & _ & _).
    irrel_head K Hr2 (lhead_ne _ _ _ e Hr He).
    all: try (match goal with Hx : forall _, exists _ _, ccode _ _ _ _ |- _ =>
                let Hc := fresh in destruct (Hx dvar) as (? & ? & Hc);
                destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr) He Hc) end).
    assert (ES : forall sigma A1 d1, ccode (ceval t rho delta) sigma A1 d1 -> releq (Rs sigma) (Rs0 sigma)).
    { intros sigma A1 d1 Hc.
      destruct (H0 sigma) as [(e1 & ? & He1 & _) | (A3 & d3 & A1' & d1' & _ & Hc')];
        [destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr) He1 Hc) |].
      destruct (H13 sigma) as [(e1 & ? & He1 & _) | (A4 & d4 & A2' & d2' & _ & Hc'')];
        [destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr) He1 Hc) |].
      eapply (H2 sigma A1 d1 A1' d1' Hc Hc'); [mono | apply (H14 _ _ _ _ _ Hc Hc'') | mono | exact HUU]. }
    intros c c'; rewrite (H3 c c'), (H15 c c').
    split; intros (Cc & Cc' & Hs); (split; [exact Cc | split; [exact Cc' |]]); intros sigma;
      destruct (Hs sigma) as [Hn Hcd]; (split; [exact Hn | intros (A1 & d1 & Hc)]).
    + apply (ES _ _ _ Hc), Hcd; exists A1, d1; exact Hc.
    + apply (ES _ _ _ Hc), Hcd; exists A1, d1; exact Hc.
Qed.

(** * At the levels *)

(** The relations at the universes hold of regular computations only. *)
Lemma uels_creg l j c c' : uels l j c c' -> creg c /\ creg c'.
Proof.
  intros H; destruct (Nat.lt_ge_cases j l) as [Hj | Hj]; [| destruct (uels_ge _ _ _ _ Hj H)].
  apply (uels_lt _ _ Hj) in H; destruct H as ((Hc & Hc' & _) & _); split; assumption.
Qed.

(** The relation of a derivation of [teq] at any level is determined
    by its left closure. *)
Corollary teq_irrel_lvl l l' A rho delta A' rho' delta' A'' rho'' delta'' R R' :
  cenv_mono rho -> cenv_mono rho'' ->
  teq l A rho delta A' rho' delta' R -> teq l' A rho delta A'' rho'' delta'' R' -> releq R R'.
Proof.
  intros Hr Hr'' H H'.
  apply (teq_irrel l (uels l) _ _ _ _ _ _ _ (fun j _ => uels_creg l j) H Hr _ _ _ _ _ _ H' Hr'').
  intros j Hj Hj'; eapply releq_trans; [apply uels_lt, Hj | apply releq_sym, uels_lt, Hj'].
Qed.

(** * Examples *)

(** Every derivation from [bool], at a monotone environment, has the
    relation at [bool]. *)
Example teq_bool_rel l A' rho delta rho' delta' R :
  cenv_mono rho -> cenv_mono rho' -> teq l TBool rho delta A' rho' delta' R -> releq R bool_rel.
Proof.
  intros Hr Hr' H.
  exact (teq_irrel_lvl _ 0 _ _ _ _ _ _ _ _ _ _ _ Hr Hr H (teq_bool_any 0 rho delta rho delta)).
Qed.
