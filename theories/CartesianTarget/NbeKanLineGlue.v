(** The Kan predicate of C5's completeness model at a valid Glue line
    ([ckan_line], NbeKanLine.v; [ckv], NbeKanValid.v), reduced to its
    cases at a Glue type off its cofibration along the line against the
    right side's head. The predicate reads its right side by its head
    along the line, in both directions; along a line that satisfies [φ],
    a Glue type whose cofibration [φ] entails is stripped, so the head
    along the line of a substituted type is that of its substituted head
    under [φ]. A valid Glue line on its cofibration under [φ] is Kan as
    its [T]; one off it whose cofibration holds along the line at a
    stage is Kan as its [T] under the cofibration, against the right
    side's [T] where the right side's head is a Glue type, whose
    cofibration holds too, and against the decoding where it is a
    decoding; and where the cofibration does not hold, the pair is the
    Glue type and the right side's head, a Glue type off its cofibration
    or a decoding. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanLineGlue.v
    (CartesianUniverses), whose header gives the sources. Departure:
    [decide_call_entails], C1a's (StageDecisions.v), is stated here for
    NbeSat.v's [csat].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeStageCases.
From Loquat.CartesianTarget Require Export NbeKanLine NbeKanGlueOn NbeKanValid.
Import ListNotations.

(** * A cofibration entailed along a line *)

(** Hypotheses that hold at every point of a line and entail [a] put
    [∀ a] at its stage. *)
Lemma decide_call_entails phi a delta :
  (forall sigma x, csat (dscons x (dcomp sigma delta)) phi) -> entails phi a ->
  decide [] (csubst delta (call a)) = true.
Proof.
  intros Hs Ha; rewrite decide_call_generic.
  apply decide_csat, (csat_entails _ _ _ (Hs dshift (dvar 0)) Ha).
Qed.

(** * The right side by its head *)

(** A right Glue type whose cofibration holds along the line is Kan
    only as its [T] is. *)
Lemma ckan_at_glue_r_inv l A c T f B rho rho' delta : cereg rho -> cereg rho' ->
  decide [] (csubst delta (call c)) = true ->
  ckan_at l A (TGlue c T f B) rho rho' delta -> ckan_at l A T rho rho' delta.
Proof.
  intros G G' Hc K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (HA' : forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
                  (TGlue c T f B) (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x; destruct (HA sigma x) as (R & D); exists R.
    exact (teq_glue_r_any _ _ _ _ _ _ _ _ _ D (cereg_mono _ (cereg_shift _ _ G)) _ _ _
             (decide_call_at _ _ sigma x Hc)). }
  destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA' Hb Ht Htb) as (P & Q).
  split; [| exact Q].
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
           (ccof_com_glue_on _ _ _ _ _ _ _ _ _ _ _ G' Hc) P).
Qed.

Lemma ckan_at_head_r_inv l A A' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l A A' rho rho' delta -> ckan_at l A (ty_head_line A' delta) rho rho' delta.
Proof.
  intros G G'; induction A'; cbn [ty_head_line]; try exact (fun K => K).
  destruct (decide [] (csubst delta (call c))) eqn:Hc; [| exact (fun K => K)].
  intros K; exact (IHA'1 (ckan_at_glue_r_inv _ _ _ _ _ _ _ _ _ G G' Hc K)).
Qed.

(** So two right sides of the same head along the line are Kan
    together. *)
Lemma ckan_at_head_eq l A A' A'' rho rho' delta : cereg rho -> cereg rho' ->
  ty_head_line A' delta = ty_head_line A'' delta ->
  ckan_at l A A' rho rho' delta -> ckan_at l A A'' rho rho' delta.
Proof.
  intros G G' E K; apply ckan_at_head_r; [exact G | exact G' |]; rewrite <- E.
  exact (ckan_at_head_r_inv _ _ _ _ _ _ G G' K).
Qed.

(** * The head along a line that satisfies the hypotheses *)

Lemma ty_head_line_at phi tau A delta :
  (forall sigma x, csat (dscons x (dcomp sigma delta)) phi) ->
  ty_head_line (ty_subst tau A) delta = ty_head_line (ty_subst tau (ty_head_at phi A)) delta.
Proof.
  intros Hs; induction A as [| | | | a T IHT f B _ | | | | | | | |]; cbn [ty_head_at]; try reflexivity.
  destruct (decide phi a) eqn:Ha; [| reflexivity].
  rewrite <- IHT; cbn [ty_subst ty_head_line].
  rewrite (decide_call_entails _ _ _ Hs (decide_sound _ _ Ha)); reflexivity.
Qed.

(** * A valid Glue line *)

(** A valid Glue line is Kan where its [T] is, on its cofibration
    under [φ] or under the cofibration, against the right side's [T] or
    its decoding, and where the Glue type and the right side's head are:
    two Glue types off their cofibrations along the line, or a Glue type
    off its cofibration and a decoding. *)
Theorem ckan_line_glue_cases phi Gamma l a T f B A' :
  ckv phi Gamma (TGlue a T f B) A' ->
  (decide phi a = true -> ckan_line phi Gamma l T A') ->
  (forall a' T' f' B', decide phi a = false -> ty_head_at phi A' = TGlue a' T' f' B' ->
     ckan_line (a :: phi) Gamma l T T') ->
  (forall t', decide phi a = false -> ty_head_at phi A' = TEl t' ->
     ckan_line (a :: phi) Gamma l T (TEl t')) ->
  (forall a' T' f' B', decide phi a = false -> ty_head_at phi A' = TGlue a' T' f' B' ->
     forall delta tau rho tau' rho', cereg rho -> cereg rho' ->
     (forall sigma x, csat (dscons x (dcomp sigma delta)) phi) ->
     (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
        tau' (cenv_shift sigma rho')) ->
     decide [] (csubst delta (call a)) = false -> decide [] (csubst delta (call a')) = false ->
     ckan_at l (ty_subst tau (TGlue a T f B)) (ty_subst tau' (TGlue a' T' f' B')) rho rho' delta) ->
  (forall t', decide phi a = false -> ty_head_at phi A' = TEl t' ->
     forall delta tau rho tau' rho', cereg rho -> cereg rho' ->
     (forall sigma x, csat (dscons x (dcomp sigma delta)) phi) ->
     (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
        tau' (cenv_shift sigma rho')) ->
     decide [] (csubst delta (call a)) = false ->
     ckan_at l (ty_subst tau (TGlue a T f B)) (ty_subst tau' (TEl t')) rho rho' delta) ->
  ckan_line phi Gamma l (TGlue a T f B) A'.
Proof.
  intros (_ & K) Kon KT KTe Koff Koffe delta tau rho tau' rho' G G' Hs Ht; cbn [ckv] in K.
  destruct (decide phi a) eqn:Ha.
  { cbn [ty_subst]; apply ckan_at_glue_on_l;
      [exact G | exact G' | exact (decide_call_entails _ _ _ Hs (decide_sound _ _ Ha)) |].
    exact (Kon eq_refl _ _ _ _ _ G G' Hs Ht). }
  destruct (decide [] (csubst delta (call a))) eqn:Hca.
  - (* The cofibration holds along the line at the stage. *)
    assert (Hs1 : forall sigma x, csat (dscons x (dcomp sigma delta)) (a :: phi)).
    { intros sigma x; apply csat_cons; [exact (Hs sigma x) |].
      exact (proj1 (decide_csat _ _) (decide_call_at _ _ sigma x Hca)). }
    cbn [ty_subst]; apply ckan_at_glue_on_l; [exact G | exact G' | exact Hca |].
    destruct (ty_head_at phi A') as [| | | | a' T' f' B' | | | t' | | | | |] eqn:Eh; try contradiction.
    + destruct K as (E1 & E2 & _).
      apply (ckan_at_head_eq _ _ (ty_subst tau' T') _ _ _ _ G G');
        [| exact (KT _ _ _ _ eq_refl eq_refl _ _ _ _ _ G G' Hs1 Ht)].
      rewrite (ty_head_line_at _ _ A' _ Hs), Eh; cbn [ty_subst ty_head_line].
      rewrite (decide_call_entails _ _ _ Hs1 E1); reflexivity.
    + apply (ckan_at_head_eq _ _ (ty_subst tau' (TEl t')) _ _ _ _ G G');
        [| exact (KTe _ eq_refl eq_refl _ _ _ _ _ G G' Hs1 Ht)].
      rewrite (ty_head_line_at _ _ A' _ Hs), Eh; reflexivity.
  - (* The cofibration does not hold along the line at the stage. *)
    apply ckan_at_head_r; [exact G | exact G' |].
    rewrite (ty_head_line_at _ _ A' _ Hs).
    destruct (ty_head_at phi A') as [| | | | a' T' f' B' | | | t' | | | | |] eqn:Eh; try contradiction.
    + destruct K as (E1 & E2 & _); cbn [ty_subst ty_head_line].
      destruct (decide [] (csubst delta (call a'))) eqn:Hca'.
      { assert (Hs1 : forall sigma x, csat (dscons x (dcomp sigma delta)) (a' :: phi)).
        { intros sigma x; apply csat_cons; [exact (Hs sigma x) |].
          exact (proj1 (decide_csat _ _) (decide_call_at _ _ sigma x Hca')). }
        rewrite (decide_call_entails _ _ _ Hs1 E2) in Hca; discriminate. }
      exact (Koff _ _ _ _ eq_refl eq_refl _ _ _ _ _ G G' Hs Ht Hca Hca').
    + exact (Koffe _ eq_refl eq_refl _ _ _ _ _ G G' Hs Ht Hca).
Qed.
