(** Laws of decisions along stages, which mention no term or type: a
    cofibration decided true without hypotheses stays so at a later
    stage, and its decision is unchanged by reassociating composite
    stages and by stages that agree; one entailed without hypotheses
    holds at the stage; cofibrations equivalent under
    hypotheses that an instance satisfies are decided alike there; and
    a cofibration bound by a dimension is decided true exactly where
    its body is at the generic point, and then at every point of the
    line, as it is where the bound cofibration is satisfied, so that at the instances along a line that satisfy
    hypotheses entailing [a ∨ b], [a] holds along the whole line or [b]
    does; and a cofibration shifted past a line holds at the line's
    later stages where it holds at the stage's. The NbE models of C2 to C4 read their stages and lines
    through these laws.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §4, the substitutions [σ : Γ ⇒ I] for a
    context of dimension names before Theorem 4.3 (pp. 16–17), as
    Instances.v does. Moved from InstanceLaws.v, which held them after
    C2, C2-Plain, C3 and C4 had restated them alike; the laws of a
    cofibration shifted past a line moved from C2's and C3's
    NbeLineStage.v, and [sat_call_point] and [sat_call_at] from the
    NbeKanIcomAlign.v of C2, C3 and C4. The name [sat] is
    also that of satisfaction in the cube model (Semantics.v), which
    this file qualifies.

    System: CartesianInterval. Layer: algorithms.
    Dependencies: CartesianInterval.InstanceLaws,
    CartesianInterval.Instances, CartesianInterval.Faces,
    CartesianInterval.Stages, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Stages.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianInterval Require Import Instances InstanceLaws.
Import ListNotations.

(** * Decisions along stages *)

Lemma decide_dsubst sigma c : decide [] c = true -> decide [] (csubst sigma c) = true.
Proof.
  intros H; apply decide_complete.
  exact (entails_subst _ _ (decide_sound _ _ H) sigma).
Qed.

Lemma decide_dcomp a tau delta :
  decide [] (csubst delta a) = true -> decide [] (csubst (dcomp tau delta) a) = true.
Proof.
  intros H; apply decide_complete.
  change (csubst (dcomp tau delta) a) with (csubst (fun n => dsubst tau (delta n)) a).
  rewrite <- csubst_comp; exact (entails_subst [] _ (decide_sound _ _ H) tau).
Qed.

Lemma decide_assoc a sigma tau delta :
  decide [] (csubst (dcomp sigma (dcomp tau delta)) a) = decide [] (csubst (dcomp (dcomp sigma tau) delta) a).
Proof. f_equal; apply csubst_seq, seq_sym, dcomp_assoc. Qed.

Lemma decide_comp_on a tau s delta : decide [] (csubst (dcomp tau (dcomp s delta)) a) = true ->
  decide [] (csubst (dcomp (dcomp tau s) delta) a) = true.
Proof. rewrite decide_assoc; exact (fun H => H). Qed.

Lemma decide_sim a tau delta delta' :
  seq (dcomp delta tau) delta' -> decide [] (csubst delta (csubst tau a)) = decide [] (csubst delta' a).
Proof. intros S; rewrite csubst_comp; f_equal; apply csubst_seq, S. Qed.

Lemma dec_shift a a' delta delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  forall sigma s, decide [] (csubst (dcomp s (dcomp sigma delta)) a)
                  = decide [] (csubst (dcomp s (dcomp sigma delta')) a').
Proof.
  intros D sigma s.
  rewrite <- (csubst_seq _ _ a (dcomp_assoc s sigma delta)),
    <- (csubst_seq _ _ a' (dcomp_assoc s sigma delta')).
  apply D.
Qed.

Lemma decide_entails_iff phi a a' delta : sat delta phi ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  decide [] (csubst delta a) = decide [] (csubst delta a').
Proof.
  intros Hs H H'.
  destruct (decide [] (csubst delta a)) eqn:E, (decide [] (csubst delta a')) eqn:E';
    try reflexivity; exfalso.
  - rewrite (decide_complete _ _ (sat_entails _ _ _ (sat_cons _ _ _ Hs (decide_sound _ _ E)) H))
      in E'; discriminate.
  - rewrite (decide_complete _ _ (sat_entails _ _ _ (sat_cons _ _ _ Hs (decide_sound _ _ E')) H'))
      in E; discriminate.
Qed.

Lemma entails_nil_sat k e : entails [] (csubst k e) -> Semantics.sat k e.
Proof. intros He; apply decide_csubst, decide_complete, He. Qed.

Lemma sat_later_iff sigma s delta a :
  Semantics.sat (dcomp sigma (dcomp s delta)) a <-> Semantics.sat (dcomp (dcomp sigma s) delta) a.
Proof. apply Semantics.sat_ext; intros n; symmetry; apply dcomp_assoc. Qed.

(** A cofibration shifted past a line holds at a later stage of the
    line's stage where it holds at the later stage of the stage; one
    that holds at a stage holds at every later one. *)
Lemma sat_shift_stage s x D c :
  Semantics.sat (dcomp s (dscons x D)) (cshift c) <-> Semantics.sat (dcomp s D) c.
Proof. rewrite Semantics.sat_cshift; apply Semantics.sat_ext; intros n; reflexivity. Qed.

Lemma sat_later s D c : Semantics.sat D c -> Semantics.sat (dcomp s D) c.
Proof. intros H; exact (Semantics.sat_mono _ s _ H). Qed.

Lemma entails_shift_stage s x D c :
  entails [] (csubst (dcomp s (dscons x D)) (cshift c)) <-> Semantics.sat (dcomp s D) c.
Proof.
  rewrite <- sat_shift_stage; split; [| apply sat_entails_nil].
  intros H; apply decide_csubst, decide_complete, H.
Qed.

(** * Decisions of a cofibration under a dimension binder *)

Lemma decide_call_at c delta sigma x : decide [] (csubst delta (call c)) = true ->
  decide [] (csubst (dscons x (dcomp sigma delta)) c) = true.
Proof.
  intros H; apply (decide_dcomp _ sigma) in H; apply decide_sound in H; cbn [csubst] in H.
  apply (E_all_elim _ _ x) in H; apply decide_complete; unfold csubst1 in H.
  rewrite csubst_comp in H; erewrite csubst_ext; [exact H |].
  intros [| n]; [reflexivity |]; cbn; now rewrite dsubst_comp, dsubst_id.
Qed.

Lemma decide_call_generic c delta :
  decide [] (csubst delta (call c)) = decide [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c).
Proof.
  destruct (decide [] (csubst delta (call c))) eqn:H.
  - symmetry; exact (decide_call_at _ _ dshift (dvar 0) H).
  - destruct (decide [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c)) eqn:Hd; [| reflexivity].
    rewrite <- H; apply decide_complete; cbn [csubst].
    apply E_all_intro; exact (decide_sound _ _ Hd).
Qed.

Lemma decide_call_point c delta x : decide [] (csubst delta (call c)) = true ->
  decide [] (csubst (dscons x delta) c) = true.
Proof.
  intros H; pose proof (decide_call_at _ _ dvar x H) as H'.
  rewrite <- H'; f_equal; apply csubst_ext.
  intros [| n]; [reflexivity |]; cbn; unfold dcomp; now rewrite dsubst_id.
Qed.

(** Where [∀z.α] holds, [α] holds at every point of the line. *)
Lemma sat_call_point a D x : Semantics.sat D (call a) -> Semantics.sat (dscons x D) a.
Proof.
  intros H; apply decide_csubst, decide_call_point, decide_csubst, H.
Qed.

Lemma sat_call_at a D sigma x : Semantics.sat D (call a) ->
  decide [] (csubst (dscons x (dcomp sigma D)) a) = true.
Proof. intros H; apply decide_call_at, decide_csubst, H. Qed.

Lemma decide_call_entails phi a delta :
  (forall sigma x, sat (dscons x (dcomp sigma delta)) phi) -> entails phi a ->
  decide [] (csubst delta (call a)) = true.
Proof.
  intros Hs Ha; rewrite decide_call_generic; apply decide_complete.
  exact (sat_entails _ _ _ (Hs dshift (dvar 0)) Ha).
Qed.

(** At the instances along a line that satisfy hypotheses entailing
    [a ∨ b], [a] holds along the whole line or [b] does. *)
Lemma line_split phi a b delta : entails phi (cor a b) ->
  (forall sigma x, sat (dscons x (dcomp sigma delta)) phi) ->
  (forall sigma x, sat (dscons x (dcomp sigma delta)) (a :: phi)) \/
  (forall sigma x, sat (dscons x (dcomp sigma delta)) (b :: phi)).
Proof.
  intros Hab Hs.
  assert (L : forall c, entails [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c) ->
    forall sigma x, sat (dscons x (dcomp sigma delta)) (c :: phi)).
  { intros c Hc sigma x; apply sat_cons; [exact (Hs sigma x) |].
    apply decide_sound, decide_call_at; rewrite decide_call_generic; exact (decide_complete _ _ Hc). }
  destruct (entails_nil_or _ _ (sat_entails _ _ _ (Hs dshift (dvar 0)) Hab)) as [Ha | Hb];
    [left | right]; apply L; assumption.
Qed.
