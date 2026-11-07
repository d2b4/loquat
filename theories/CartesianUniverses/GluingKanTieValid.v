(** A composition is tied to its value at every closure ([gkan_tie_all]), by GluingKanTie.v's
    [gtie_com_of_ckan] and NbeKanValidWf.v's [ckan_at_line]: the instance's line, on the left there, is
    typed, so it is valid and Kan against any right side. So the composition is related to itself at the
    line's target ([gcom_self]), which [gcom_prem]'s [gp_com] holds and the tie does not read. Part (n4e7b) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after GluingKanUniv.v's [gtie_com_univ]; C3's GluingComAtLine.v (CartesianCircle)
    has no such relation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import GluingKanStage GluingKanTie NbeKanValidWf NbeSemComplete GluingContrTy Presupposition.
Import ListNotations.

(** The Kan predicate has the instance's line on the left, and that line is typed at each later context, so
    it holds against the closure's line at any closure. *)
Theorem gkan_tie_all A rho delta : cereg rho -> gkan_tie A rho delta.
Proof.
  intros G l Delta A' r r' a t b T B H.
  refine (gtie_com_of_ckan _ _ _ _ _ _ _ _ _ _ _ _ _ G H _); intros tau xi Theta Hxi HT k.
  refine (ckan_at_line k [] Theta _ _ _ _ dvar HT (cereg_cenv_ctx Theta (fun n => n)) (cereg_ren xi _ (cereg_shift tau _ G))
    (Instances.sat_nil _) _ (gcom_later_wf _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ Hxi HT)).
  exact (csub_per_env _ (csem_ctx_csctx _ _ _ (csem_ctx_of _ _ HT) (Instances.sat_nil _))).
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
    (gty_rel_end _ _ _ _ _ _ G (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) (gkan_tie_all _ _ _ G _ _ _ _ _ _ _ _ _ _ H)).
Qed.

(** * Examples *)

(** At a Glue type of [bool]s, under any regular closure. *)
Example gkan_tie_all_glue a f rho delta : cereg rho -> gkan_tie (TGlue a TBool f TBool) rho delta.
Proof. apply gkan_tie_all. Qed.
