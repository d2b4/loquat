(** Transitivity of C5's equality of type closures (NbePer.v): two
    derivations of [teq_] that meet at a closure compose into one with
    the first's relation, at environments monotone in the fuel, given
    that the relations at the universes below the level are regular,
    symmetric and transitive. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbePerTransitivity.v
    (CartesianUniverses), whose header gives the source and departures.
    The cases of C5's new types are new.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Export NbePerTrans.
Import ListNotations.

Section TransThm.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).

(** Applies [teq_fold_r] to the first derivation [D0] and the second
    [K], from a right closure [Hl] at its head, and inverts the second
    derivation at a right closure at its head, dismissing the
    constructors that need a closure off its head. *)
Ltac fold_head D0 Hr K Hl Hr2 :=
  let A3 := fresh "A3" in let r3 := fresh "r3" in let d3 := fresh "d3" in
  let Hl3 := fresh "Hl3" in let Hr3 := fresh "Hr3" in let K3 := fresh "K3" in
  apply (teq_fold_r l U _ _ _ _ _ _ _ _ Hr D0 _ _ _ _ _ _ _ K Hl Hr2); clear K;
  intros A3 r3 d3 Hl3 Hr3 K3; inversion K3; subst; clear K3;
  try (unfold lhead in Hl3; congruence);
  try (match goal with H : ccodes _ |- _ =>
         let Hc := fresh in destruct (proj1 H) as (? & ? & Hc); destruct (Hl3 _ _ Hc) end).

(** [E]: the relations of the derivations [D] and [D'], which meet at a
    closure, are equal. *)
Ltac xirrel D D' E :=
  assert (E := fun h1 h2 h3 => teq_irrel_x l U U_creg U_per _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 D D');
  specialize (E ltac:(mono) ltac:(mono) ltac:(mono)).

(** A family's derivations compose: at arguments [a] and [a'] related
    by the first domain's relation [RA], by [IH], the induction
    hypothesis at the first family, through the second family's
    derivation at [a'] and [a'], which [RA] relates as a PER. *)
Lemma teq_trans_fam (RA RA' : crel) (RB RB' : comp -> comp -> crel) B E delta B' E' delta' B'' E''
    delta'' :
  per RA -> (forall a a', RA a a' -> creg a /\ creg a') -> releq RA RA' ->
  cenv_mono E -> cenv_mono E' -> cenv_mono E'' ->
  (forall a a', RA a a' -> teq_ l U B (ccons a E) delta B' (ccons a' E') delta' (RB a a')) ->
  (forall a a', RA a a' -> teq_ l U B (ccons a E) delta B' (ccons a' E') delta' (RB a a') ->
     cenv_mono (ccons a E) -> cenv_mono (ccons a' E') ->
     forall A2 rho2 delta2 R2, teq_ l U B' (ccons a' E') delta' A2 rho2 delta2 R2 -> cenv_mono rho2 ->
     teq_ l U B (ccons a E) delta A2 rho2 delta2 (RB a a')) ->
  (forall a a', RA' a a' -> teq_ l U B' (ccons a E') delta' B'' (ccons a' E'') delta'' (RB' a a')) ->
  forall a a', RA a a' -> teq_ l U B (ccons a E) delta B'' (ccons a' E'') delta'' (RB a a').
Proof.
  intros [S T] C Eq HE HE' HE'' F IH G a a2 Ha.
  assert (Ha2 : RA a2 a2) by (eapply T; [apply S, Ha | exact Ha]).
  destruct (C _ _ Ha) as [Ca Ca2].
  exact (IH a a2 Ha (F _ _ Ha) ltac:(mono) ltac:(mono) _ _ _ _ (G _ _ (proj1 (Eq _ _) Ha2)) ltac:(mono)).
Qed.

(** The premises of [teq_trans_fam] at the domain derivations [D] and
    [D']. *)
Ltac fam_prem D D' :=
  let P := fresh "P" in let C := fresh "C" in let E := fresh "E" in
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D ltac:(mono) ltac:(mono)) as [_ P];
  pose proof (teq_creg l U U_creg _ _ _ _ _ _ _ D) as C;
  xirrel D D' E.

(** * Transitivity *)

(** Two derivations that meet at a closure compose into one with the
    first's relation. *)
Theorem teq_trans A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cenv_mono rho -> cenv_mono rho' ->
  forall A'' rho'' delta'' R', teq_ l U A' rho' delta' A'' rho'' delta'' R' -> cenv_mono rho'' ->
  teq_ l U A rho delta A'' rho'' delta'' R.
Proof.
  intros D; pose proof D as D0; revert D0.
  induction D; intros D0 Hr Hr' A2 r2 d2 R2 K Hr2.
  - fold_head D0 Hr K I Hr2. apply teq_bool, H.
  - fold_head D0 Hr K I Hr2. apply teq_s1, H.
  - fold_head D0 Hr K I Hr2. apply teq_nat, H.
  - fold_head D0 Hr K I Hr2. apply teq_empty, H.
  - fold_head D0 Hr K I Hr2. apply teq_unit, H.
  - fold_head D0 Hr K I Hr2. apply teq_univ; assumption.
  - (* Π *)
    fold_head D0 Hr K I Hr2.
    apply (teq_pi _ _ _ _ _ _ _ _ _ _ RA RB); [| | exact H3].
    + intros xi sigma; exact (H0 xi sigma (H xi sigma) ltac:(mono) ltac:(mono) _ _ _ _ (H6 xi sigma) ltac:(mono)).
    + intros xi sigma; pose proof (H xi sigma) as K; pose proof (H6 xi sigma) as K'; fam_prem K K'.
      refine (teq_trans_fam _ _ _ _ _ _ _ _ _ _ _ _ _ P C E _ _ _ (H1 xi sigma) (H2 xi sigma)
        (H7 xi sigma)); mono.
  - (* Σ *)
    rename D into KA; fold_head D0 Hr K I Hr2.
    apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB); [| | | | | exact H6].
    + exact (IHD KA Hr Hr' _ _ _ _ H9 Hr3).
    + fam_prem KA H9. refine (teq_trans_fam _ _ _ _ _ _ _ _ _ _ _ _ _ P C E _ _ _ H H0 H10); mono.
    + intros xi sigma; exact (H2 xi sigma (H1 xi sigma) ltac:(mono) ltac:(mono) _ _ _ _ (H11 xi sigma) ltac:(mono)).
    + intros xi sigma; pose proof (H1 xi sigma) as K; pose proof (H11 xi sigma) as K'; fam_prem K K'.
      refine (teq_trans_fam _ _ _ _ _ _ _ _ _ _ _ _ _ P C E _ _ _ (H3 xi sigma) (H4 xi sigma)
        (H12 xi sigma)); mono.
    + intros xi sigma a a2 Ha e He.
      pose proof (H1 xi sigma) as K; pose proof (H11 xi sigma) as K'; fam_prem K K'.
      destruct P as [S T].
      assert (Ha2 : RA xi sigma a2 a2) by (eapply T; [apply S, Ha | exact Ha]).
      destruct (C _ _ Ha) as [Ca Ca2].
      pose proof (H3 xi sigma a a2 Ha) as KB; pose proof (H12 xi sigma a2 a2 (proj1 (E _ _) Ha2)) as KB'.
      xirrel KB KB' EB.
      destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ KB ltac:(mono) ltac:(mono)) as [_ [_ TB]].
      eapply TB; [apply H5; assumption | apply EB, H13; [apply E, Ha2 | exact He]].
  - (* paths *)
    fold_head D0 Hr K I Hr2.
    apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1); [| | | | | exact H3].
    + intros sigma r; exact (H0 sigma r (H sigma r) ltac:(mono) ltac:(mono) _ _ _ _ (H7 sigma r) ltac:(mono)).
    + exact (IHD1 D1 Hr Hr' _ _ _ _ H8 Hr3).
    + exact (IHD2 D2 Hr Hr' _ _ _ _ H9 Hr3).
    + xirrel D1 H8 E; destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D1 Hr Hr') as [_ [_ T]].
      eapply T; [exact H1 | apply E, H10].
    + xirrel D2 H9 E; destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 Hr Hr') as [_ [_ T]].
      eapply T; [exact H2 | apply E, H17].
  - (* sums *)
    fold_head D0 Hr K I Hr2.
    apply (teq_sum _ _ _ _ _ _ _ _ _ _ RA RB); [| | exact H3 | |].
    + intros xi sigma; exact (H0 xi sigma (H xi sigma) ltac:(mono) ltac:(mono) _ _ _ _ (H8 xi sigma) ltac:(mono)).
    + intros xi sigma; exact (H2 xi sigma (H1 xi sigma) ltac:(mono) ltac:(mono) _ _ _ _ (H9 xi sigma) ltac:(mono)).
    + intros xi sigma e' He'; pose proof (H xi sigma) as K; pose proof (H8 xi sigma) as K'; xirrel K K' E.
      destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ K ltac:(mono) ltac:(mono)) as [_ [_ T]].
      eapply T; [apply H4, He' | apply E, H11, He'].
    + intros xi sigma e' He'; pose proof (H1 xi sigma) as K; pose proof (H9 xi sigma) as K'; xirrel K K' E.
      destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ K ltac:(mono) ltac:(mono)) as [_ [_ T]].
      eapply T; [apply H5, He' | apply E, H18, He'].
  - (* identity types *)
    fold_head D0 Hr K I Hr2.
    apply (teq_id _ _ _ _ _ _ _ _ _ _ _ _ RA RP); [| | exact H3 | | |].
    + intros xi sigma; exact (H0 xi sigma (H xi sigma) ltac:(mono) ltac:(mono) _ _ _ _ (H10 xi sigma) ltac:(mono)).
    + intros xi sigma; exact (H2 xi sigma (H1 xi sigma) ltac:(mono) ltac:(mono) _ _ _ _ (H11 xi sigma) ltac:(mono)).
    + intros xi sigma; pose proof (H xi sigma) as K; pose proof (H10 xi sigma) as K'; xirrel K K' E.
      destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ K ltac:(mono) ltac:(mono)) as [_ [_ T]].
      eapply T; [apply H4 | apply E, H13].
    + intros xi sigma; pose proof (H xi sigma) as K; pose proof (H10 xi sigma) as K'; xirrel K K' E.
      destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ K ltac:(mono) ltac:(mono)) as [_ [_ T]].
      eapply T; [apply H5 | apply E, H20].
    + intros xi sigma e' He'; pose proof (H xi sigma) as K; pose proof (H10 xi sigma) as K'; xirrel K K' E.
      destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ K ltac:(mono) ltac:(mono)) as [_ [_ T]].
      eapply T; [apply H6, He' | apply E, H21, He'].
  - (* Glue types off their cofibration *)
    fold_head D0 Hr K H0 Hr2.
    assert (H1' : forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a)
                                  = decide [] (csubst (dcomp s (dcomp sigma delta')) a')).
    { intros sigma s; rewrite <- !(csubst_ext _ _ _ (dcomp_assoc s sigma _)); apply H1. }
    xirrel D H24 EB0; destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D Hr Hr') as [_ PB0].
    assert (EB : forall sigma, releq (RB sigma) (RB2 sigma))
      by (intros sigma; pose proof (H2 sigma) as K; pose proof (H25 sigma) as K'; xirrel K K' E; exact E).
    assert (PB : forall sigma, per (RB sigma))
      by (intros sigma; apply (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (H2 sigma)); mono).
    assert (ET : forall sigma (Hs : decide [] (csubst (dcomp sigma delta) a) = true),
      releq (RT sigma) (RT0 sigma)).
    { intros sigma Hs; pose proof (H4 sigma Hs) as K.
      pose proof (H26 sigma ltac:(rewrite <- H1; exact Hs)) as K'; xirrel K K' E; exact E. }
    assert (PT : forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> per (RT sigma))
      by (intros sigma Hs; apply (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (H4 sigma Hs)); mono).
    assert (ET2 : forall sigma s (Hs : decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true),
      releq (RT2 sigma s) (RT1 sigma s)).
    { intros sigma s Hs; pose proof (H6 sigma s Hs) as K.
      pose proof (H27 sigma s ltac:(rewrite <- H1'; exact Hs)) as K'; xirrel K K' E; exact E. }
    assert (PT2 : forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a) = true ->
      per (RT2 sigma s))
      by (intros sigma s Hs; apply (teq_sym l U U_creg U_per _ _ _ _ _ _ _ (H6 sigma s Hs)); mono).
    apply (teq_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ RB0 RB RT RT2 _ RE); [exact H | exact H22 | | | | | | | | | | |
      exact H13 | |].
    + intros sigma; rewrite H1; apply H23.
    + exact (IHD D Hr Hr' _ _ _ _ H24 Hr3).
    + intros sigma; exact (H3 sigma (H2 sigma) ltac:(mono) ltac:(mono) _ _ _ _ (H25 sigma) ltac:(mono)).
    + intros sigma Hs; refine (H5 sigma Hs (H4 sigma Hs) _ _ _ _ _ _ (H26 sigma _) _);
        [mono | mono | rewrite <- H1; exact Hs | mono].
    + intros sigma s Hs; refine (H7 sigma s Hs (H6 sigma s Hs) _ _ _ _ _ _ (H27 sigma s _) _);
        [mono | mono | rewrite <- H1'; exact Hs | mono].
    + intros sigma Hs x x2 Hx; destruct (PB sigma) as [_ TB]; destruct (PT sigma Hs) as [ST TT].
      eapply TB; [apply H8; [exact Hs | exact Hx] |].
      apply EB, H28; [rewrite <- H1; exact Hs | apply ET; [exact Hs |]].
      eapply TT; [apply ST, Hx | exact Hx].
    + eapply (unglue_trans_l _ _ _ _ _ _ _ _ _ _ PB0 EB0 PT ET (fun s Hs => eq_trans (H1 s) Hs) H9 H29).
    + eapply (unglue_trans_r _ _ _ _ _ _ _ _ _ _ PB0 EB0 PT ET (fun s Hs => eq_trans (H1 s) Hs) H10 H30).
    + intros sigma c c' Hs; revert c c'; pose proof Hs as Hs'; rewrite H1 in Hs'.
      eapply (unglue_trans_l _ _ _ _ _ _ _ _ _ _ (PB sigma) (EB sigma) (PT2 sigma) (ET2 sigma)
        (fun s Hs2 => eq_trans (H1' sigma s) Hs2)
        (fun c c' => H11 sigma c c' Hs) (fun c c' => H31 sigma c c' Hs')).
    + intros sigma c c' Hs; revert c c'; pose proof Hs as Hs'; rewrite H1 in Hs'.
      eapply (unglue_trans_r _ _ _ _ _ _ _ _ _ _ (PB sigma) (EB sigma) (PT2 sigma) (ET2 sigma)
        (fun s Hs2 => eq_trans (H1' sigma s) Hs2)
        (fun c c' => H12 sigma c c' Hs) (fun c c' => H32 sigma c c' Hs')).
    + intros sigma Hs; refine (H15 sigma Hs (H14 sigma Hs) _ _ _ _ _ _ (H40 sigma _) _);
        [mono | mono | rewrite <- H1; exact Hs | mono].
    + intros sigma Hs; pose proof (H14 sigma Hs) as K; pose proof (H40 sigma ltac:(rewrite <- H1; exact Hs)) as K'.
      xirrel K K' EE; destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ K ltac:(mono) ltac:(mono)) as [_ [_ TE]].
      eapply TE; [apply H16, Hs | apply EE, H41; rewrite <- H1; exact Hs].
  - (* unfoldings *)
    apply teq_glue_l; [exact H | exact (IHD D Hr Hr' _ _ _ _ K Hr2)].
  - exact (IHD D Hr Hr' _ _ _ _ (teq_glue_l_inv l U _ _ _ _ _ _ _ _ _ _ H0 K) Hr2).
  - apply (teq_el_l _ _ _ _ _ _ _ _ Rn); [exact H | | exact H2 | exact H4 | exact H6]. intros A1 d1 Hc.
    exact (H1 A1 d1 Hc (H0 _ _ Hc) ltac:(mono) Hr' _ _ _ _ K Hr2).
  - destruct (proj1 H0) as (A1 & d1 & Hc).
    exact (H2 A1 d1 Hc (H1 _ _ Hc) Hr ltac:(mono) _ _ _ _ (teq_el_l_inv l U _ _ _ _ _ _ _ _ _ Hr' Hc K) Hr2).
  - (* neutral codes *)
    pose proof H as (e & e' & He & He' & Ee).
    fold_head D0 Hr K (lhead_ne _ _ _ _ Hr' He') Hr2.
    all: try (match goal with Hx : ccodes _ |- _ =>
      let Hc := fresh in destruct (proj1 Hx) as (? & ? & Hc); destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr') He' Hc) end).
    apply (teq_ne _ _ _ _ _ _ _ _ Rs _ Rq Rq'0); [| | | exact H3 | exact H4 | exact H5 | exact H23 | exact H24 | exact H10 | exact H26 | assumption | assumption].
    + destruct H17 as (f & f' & Hf & Hf' & Ef); exists e, f'; split; [exact He | split; [exact Hf' |]].
      rewrite Ee, (ccne_unique _ _ _ _ (cmono_eval _ _ _ Hr') He' Hf); exact Ef.
    + intros sigma; destruct (H0 sigma) as [(g & g' & Hg & Hg' & Eg) | (B1 & b1 & B1' & b1' & Hc & Hc')];
        destruct (H18 sigma) as [(k & k' & Hk & Hk' & Ek) | (C1 & c1 & C1' & c1' & Kc & Kc')].
      * left; exists g, k'; split; [exact Hg | split; [exact Hk' |]].
        rewrite Eg, (ccne_unique _ _ _ _ (cmono_eval _ _ _ Hr') Hg' Hk); exact Ek.
      * destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr') Hg' Kc).
      * destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr') Hk Hc').
      * right; exists B1, b1, C1', c1'; split; assumption.
    + intros sigma A1 d1 A3 d4 Hc Hc3.
      destruct (H18 sigma) as [(k & k' & Hk & Hk' & _) | (C1 & c1 & C1' & c1' & Kc & Kc')];
        [destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ Hr3) Hk' Hc3) |].
      exact (H2 sigma A1 d1 C1 c1 Hc Kc (H1 _ _ _ _ _ Hc Kc) ltac:(mono) ltac:(mono) _ _ _ _
        (H19 _ _ _ _ _ Kc Hc3) ltac:(mono)).
Qed.

End TransThm.

(** * Examples *)

(** [bool] is equal to itself through a Glue type over [bool] on the
    true cofibration, composing NbePerUnfold.v's and NbePerSym.v's
    examples; at the level [0] no universe is related. *)
Example teq_bool_glue_bool rho delta (rho' : cenv) (delta' : stage) (f : tm) (B : ty) :
  cenv_mono rho -> cenv_mono rho' -> teq 0 TBool rho delta TBool rho delta bool_rel.
Proof.
  intros Hr Hr'.
  exact (teq_trans 0 (uels 0) (fun j Hj => ltac:(lia)) (fun j Hj => ltac:(lia)) _ _ _ _ _ _ _
    (teq_bool_glue_top 0 rho delta rho' delta' f B Hr) Hr Hr' _ _ _ _
    (teq_glue_top_bool rho delta rho' delta' f B Hr Hr') Hr).
Qed.
