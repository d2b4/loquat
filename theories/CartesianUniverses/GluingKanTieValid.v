(** A composition is tied to its value at every closure ([gcom_tie]), by GluingKanTie.v's
    [gtie_com_of_ckan] and NbeKanValidWf.v's [ckan_at_line]: the instance's line, on the left there, is
    typed, so it is valid and Kan against any right side. So are a coercion ([gcoe_tie]) and a filler
    ([gfill_tie]), which a Π or Σ clause passes as an argument, and the composition is related to itself at
    the line's target ([gcom_self]), to its base along a trivial direction ([gcom_rel_base]), and to its
    tube where the cofibration holds ([gcom_rel_tube]). Parts (n4e7b), (n4e7c) and (n4e7d1) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, after GluingKanTie.v's [gtie_com_of_ckan]; C3's GluingComAtLine.v (CartesianCircle)
    has no such relation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Entailment InstanceLaws Semantics.
From Loquat.CartesianUniverses Require Import GluingKanStage GluingKanTie NbeKanValidWf NbeSemComplete GluingContrTy Presupposition.
Import ListNotations.

(** The Kan predicate has the instance's line on the left, and that line is typed at each later context, so
    it holds against the closure's line at any closure. *)
Theorem gcom_tie l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
    (ceval (com A r r' a T B) rho delta).
Proof.
  intros G H.
  refine (gtie_com_of_ckan _ _ _ _ _ _ _ _ _ _ _ _ _ G H _); intros tau xi Theta Hxi HT k.
  refine (ckan_at_line k [] Theta _ _ _ _ dvar HT (cereg_cenv_ctx Theta (fun n => n)) (cereg_ren xi _ (cereg_shift tau _ G))
    (Instances.sat_nil _) _ (gcom_later_wf _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ Hxi HT)).
  exact (csub_per_env _ (csem_ctx_csctx _ _ _ (csem_ctx_of _ _ HT) (Instances.sat_nil _))).
Qed.

Theorem gcoe_tie l A rho delta Delta A' r r' u U : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' cbot abort u abort U ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A') (coe A' (dsubst delta r) (dsubst delta r') u)
    (ceval (coe A r r' U) rho delta).
Proof. exact (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.

Theorem gfill_tie l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  ckan_at l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A) (cenv_shift dshift rho) (cenv_shift dshift rho) (dup delta) ->
  gtie (dshift_ctx Delta) A' (fill A' (dsubst delta r) (csubst delta a) t b)
    (ceval (fill A r a T B) (cenv_shift dshift rho) (dup delta)).
Proof.
  intros G H K0.
  pose proof (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (gcom_prem_fill _ _ _ _ _ _ _ _ _ _ _ _ _ G H K0)) as Hg.
  rewrite fill_dims, fill_cof in Hg; cbn [dsubst dup dscons] in Hg.
  rewrite ty_dsubst1_fill in Hg; exact Hg.
Qed.

(** * The composition in the model *)

Lemma gty_rel_end Delta A' A rho delta x : cereg rho ->
  gty_rel (dshift_ctx Delta) A' A (cenv_shift dshift rho) (dup delta) ->
  gty_rel Delta (ty_dsubst1 x A') A rho (dscons x delta).
Proof.
  intros G R.
  pose proof (gty_rel_line_point _ _ _ _ dvar _ x G R) as Q; rewrite dctx_id in Q.
  refine (gty_rel_eenv _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) _ Q).
  intros [| i]; [reflexivity | exact (dcomp_id_l delta i)].
Qed.

Theorem gcom_self l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  cper A rho (dscons (dsubst delta r') delta) (ceval (com A r r' a T B) rho delta) (ceval (com A r r' a T B) rho delta).
Proof.
  intros G H.
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & Hb & _).
  exact (gtie_self _ _ _ _ _ _ _ G (has_ty_wf_ctx _ _ _ _ Hb) (creg_eval _ _ _ G)
    (gty_rel_end _ _ _ _ _ _ G (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ G H)).
Qed.

(** Along a trivial direction, the composition is related to its base; where the cofibration holds, to
    its tube at the target. Each side is tied to one term, by [E_com_refl] and [E_com_tube]. *)
Theorem gcom_rel_base l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  dsubst delta r = dsubst delta r' ->
  cper A rho (dscons (dsubst delta r') delta) (ceval (com A r r' a T B) rho delta) (ceval B rho delta).
Proof.
  intros G H Er.
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & Hb & _).
  pose proof (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Rl.
  pose proof (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ G H) as Tc.
  pose proof (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Tb.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Hc.
  rewrite <- Er in Hc, Tc |- *.
  refine (gtie_cper _ _ _ _ _ _ _ _ G (has_ty_wf_ctx _ _ _ _ Hb) (creg_eval _ _ _ G) (creg_eval _ _ _ G) (gty_rel_end _ _ _ _ _ _ G Rl) _ Tb).
  exact (gtie_conv _ _ _ _ _ _ (tm_eq_ty_refl _ _ _ _ (Typing.E_refl _ _ _ _ Hc)) (E_com_refl _ _ _ _ _ _ _ _ Hc (Entailment.E_refl _ _)) Tc).
Qed.

Theorem gcom_rel_tube l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  Semantics.sat delta a ->
  cper A rho (dscons (dsubst delta r') delta) (ceval (com A r r' a T B) rho delta)
    (ceval T rho (dscons (dsubst delta r') delta)).
Proof.
  intros G H Sa.
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & Hb & _).
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Hc.
  assert (Q : seq (dcomp dvar delta) delta) by exact (dcomp_id_l delta).
  assert (Sa0 : Semantics.sat (dcomp dvar delta) a) by exact (proj2 (Semantics.sat_ext _ _ _ Q) Sa).
  assert (Qd : seq (dscons (dsubst delta r') (dcomp dvar delta)) (dscons (dsubst delta r') delta))
    by (intros [| i]; [reflexivity | exact (Q i)]).
  pose proof (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar (dsubst delta r') Sa0) as Tt.
  rewrite dctx_id in Tt.
  pose proof (gtie_ext _ _ _ _ _ (creg_eval T _ _ G) (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) Qd) Tt) as Tt'.
  refine (gtie_cper _ _ _ _ _ _ _ _ G (has_ty_wf_ctx _ _ _ _ Hb) (creg_eval _ _ _ G) (creg_eval _ _ _ G)
    (gty_rel_end _ _ _ _ _ _ G (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) _ Tt').
  exact (gtie_conv _ _ _ _ _ _ (tm_eq_ty_refl _ _ _ _ (Typing.E_refl _ _ _ _ Hc))
    (E_com_tube _ _ _ _ _ _ _ _ Hc (decide_sound _ _ (proj2 (InstanceLaws.decide_csubst _ _) Sa)))
    (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ G H)).
Qed.

(** * Examples *)

(** A coercion in a universe is tied to its value. *)
Example gcoe_tie_univ l j rho delta Delta A' r r' u U : cereg rho ->
  gcom_prem l (TU j) rho delta Delta A' r r' cbot abort u abort U ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A') (coe A' (dsubst delta r) (dsubst delta r') u) (ceval (coe (TU j) r r' U) rho delta).
Proof. apply gcoe_tie. Qed.
