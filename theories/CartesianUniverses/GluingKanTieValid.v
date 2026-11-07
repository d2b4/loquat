(** A composition is tied to its value at every closure ([gcom_tie]), by GluingKanTie.v's
    [gtie_com_of_ckan] and NbeKanValidWf.v's [ckan_at_line]: the instance's line, on the left there, is
    typed, so it is valid and Kan against any right side. So are a coercion ([gcoe_tie]) and a filler
    ([gfill_tie]), which a Π or Σ clause passes as an argument, and the composition is related to itself at
    the line's target ([gcom_self]), which [gcom_prem]'s [gp_com] holds and the tie does not read. Parts
    (n4e7b) and (n4e7c) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after GluingKanTie.v's [gtie_com_of_ckan]; C3's GluingComAtLine.v (CartesianCircle)
    has no such relation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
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

(** * Examples *)

(** A coercion in a universe is tied to its value. *)
Example gcoe_tie_univ l j rho delta Delta A' r r' u U : cereg rho ->
  gcom_prem l (TU j) rho delta Delta A' r r' cbot abort u abort U ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A') (coe A' (dsubst delta r) (dsubst delta r') u) (ceval (coe (TU j) r r' U) rho delta).
Proof. apply gcoe_tie. Qed.
