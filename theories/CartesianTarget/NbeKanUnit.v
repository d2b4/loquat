(** The Kan predicate of C5's completeness model at the unit type: a
    composition at [unit] evaluates to [tstar] at every stage, which is
    all the relation at [unit] asks ([unit_rel]), so two compositions
    are related, and related to the tube at the target where the
    cofibration holds, which reads [tstar] there, and to the base along
    a trivial direction, which reads it too ([ckan_at_unit]); so [unit]
    is Kan along every line ([ckan_line_unit]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanBool.v and
    NbeKanLine.v's [ckan_line_bool] at [bool], whose stuck compositions
    the unit type does not have.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export NbeKanLine.

(** * The relation at [unit] *)

Lemma cper_unit_iff rho delta c c' : cereg rho -> cper TUnit rho delta c c' <-> unit_rel c c'.
Proof.
  intros G; exact (cper_iff 0 _ _ _ _ _ _ _ c c' G G (teq_unit _ _ rho delta rho delta _ (releq_refl _))).
Qed.

(** A composition at [unit] reads [tstar] at every stage. *)
Lemma cnf_com_unit r r' a t b rho delta sigma : cnf (ceval (com TUnit r r' a t b) rho delta) sigma tstar.
Proof. apply evnf_succ; exists 0; intros m _; reflexivity. Qed.

(** * The predicate at [unit] *)

Lemma ckan_at_unit l rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l TUnit TUnit rho rho' delta.
Proof.
  intros G G' r r1 r' r1' a a' t t' b b' Er Er' Ea _ Hb Ht _.
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  apply (cper_unit_iff _ _ _ _ G) in Hb.
  split; [apply (cper_unit_iff _ _ _ _ G) | split].
  - split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
    intros sigma; split; apply cnf_com_unit.
  - intros Ha; rewrite (cper_unit_iff _ _ _ _ G).
    split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
    intros sigma; split; [apply cnf_com_unit |].
    apply (cnf_tube _ _ _ _ _ _ G').
    pose proof (Ht sigma (dsubst sigma (dsubst delta r')) (Semantics.sat_mono _ sigma _ Ha)) as H.
    rewrite (cper_unit_iff _ _ _ _ (Gs sigma)) in H.
    exact (proj2 (proj2 (proj2 H) dvar)).
  - intros _; rewrite (cper_unit_iff _ _ _ _ G).
    split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
    intros sigma; split; [apply cnf_com_unit | exact (proj2 (proj2 (proj2 Hb) sigma))].
Qed.

Lemma ckan_line_unit phi Gamma l : ckan_line phi Gamma l TUnit TUnit.
Proof. intros delta tau rho tau' rho' G G' _ _; exact (ckan_at_unit _ _ _ _ G G'). Qed.
