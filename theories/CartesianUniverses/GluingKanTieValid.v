(** A composition is tied to its value at every closure ([gcom_tie]), by GluingKanTie.v's
    [gtie_com_of_ckan] and NbeKanValidWf.v's [ckan_at_line]: the instance's line, on the left there, is
    typed, so it is valid and Kan against any right side. So are a coercion ([gcoe_tie]) and a filler
    ([gfill_tie]), which a Π or Σ clause passes as an argument, and the composition is related to itself at
    the line's target ([gcom_self]), to its base along a trivial direction ([gcom_rel_base]), and to its
    tube where the cofibration holds ([gcom_rel_tube]); a filler likewise at each point ([gfill_rel]). Parts
    (n4e7b), (n4e7c), (n4e7d1) and (n4e7d3a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after GluingKanTie.v's [gtie_com_of_ckan]; C3's GluingComAtLine.v (CartesianCircle)
    has no such relation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Entailment InstanceLaws Semantics.
From Loquat.CartesianUniverses Require Import GluingKanStage GluingKanTie NbeKanValidWf NbeSemComplete NbeKanGlueClauses GluingContrTy Presupposition.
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
  gtie (dshift_ctx Delta) A' (fill A' (dsubst delta r) (csubst delta a) t b)
    (ceval (fill A r a T B) (cenv_shift dshift rho) (dup delta)).
Proof.
  intros G H.
  pose proof (gcom_tie _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (gcom_prem_fill _ _ _ _ _ _ _ _ _ _ _ _ _ G H)) as Hg.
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

(** * The filler in the model *)

(** The filler at each point: related to itself, to the tube where the cofibration holds, and to the base
    at the source, as NbeKanFill.v's [fill_kan] concludes from the predicate at the filler's line. Here it
    follows from the composition's premises at that line ([gcom_prem_fill]). *)
Theorem gfill_rel l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  forall s y, let E := cenv_shift s rho in let D := dscons y (dcomp s delta) in
  cper A E D (ceval (fill A r a T B) E D) (ceval (fill A r a T B) E D) /\
  (Semantics.sat (dcomp s delta) a -> cper A E D (ceval (fill A r a T B) E D) (ctube T rho delta s y)) /\
  (dsubst (dcomp s delta) r = y -> cper A E D (ceval (fill A r a T B) E D) (comp_shift s (ceval B rho delta))).
Proof.
  intros G H s y E D.
  assert (GE : cereg E) by (apply cereg_shift, G).
  assert (G0 : cereg (cenv_shift dshift rho)) by (apply cereg_shift, G).
  assert (Gz : cereg (cenv_shift (dscons y s) (cenv_shift dshift rho))) by (apply cereg_shift, G0).
  pose proof (gcom_prem_later _ _ _ _ (dscons y s) _ _ _ _ _ _ _ _ _ G0 (gcom_prem_fill _ _ _ _ _ _ _ _ _ _ _ _ _ G H)) as P.
  destruct (gen_point delta rho s y G) as (Ee & Qd).
  assert (Mv : forall c c', cper (ty_dsubst (dup dshift) A) (cenv_shift (dscons y s) (cenv_shift dshift rho))
      (dscons y (dcomp (dscons y s) (dup delta))) c c' -> cper A E D c c').
  { intros c c' Pc.
    assert (QD : seq (dcomp (dscons y D) (dup dshift)) D) by (intros [| n]; reflexivity).
    apply (proj1 (cper_ty_dsubst_seq A (dup dshift) E (dscons y D) D c c' GE QD)).
    refine (cper_eenv _ _ _ _ _ _ _ Gz GE Ee _ Pc).
    intros [| i]; [reflexivity | exact (Qd i)]. }
  pose proof (Mv _ _ (gcom_self _ _ _ _ _ _ _ _ _ _ _ _ _ Gz P)) as P1.
  assert (RF : creg (ceval (fill A r a T B) E D)) by (apply creg_eval, GE).
  assert (ML : forall c', cper A E D (ceval (fill A r a T B) (cenv_shift (dscons y s) (cenv_shift dshift rho))
      (dcomp (dscons y s) (dup delta))) c' -> cper A E D (ceval (fill A r a T B) E D) c').
  { intros c' Pc; exact (cper_l_eq _ _ _ _ _ _ GE RF (comp_eq_eval _ _ _ _ _ Ee Qd) Pc). }
  split; [| split].
  - apply ML.
    exact (cper_sym _ _ _ _ _ GE (ML _ (cper_sym _ _ _ _ _ GE P1))).
  - intros Sa; apply ML.
    assert (Sa' : Semantics.sat (dcomp (dscons y s) (dup delta)) (cshift a))
      by exact (proj2 (InstanceLaws.sat_line_stage (dscons y s) dshift (dvar 0) delta a) Sa).
    pose proof (Mv _ _ (gcom_rel_tube _ _ _ _ _ _ _ _ _ _ _ _ _ Gz P Sa')) as Pt.
    assert (QT : seq (dcomp (dscons y (dcomp (dscons y s) (dup delta))) (dup dshift)) D)
      by (intros [| i]; [reflexivity | exact (Qd (S i))]).
    rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ D GE Gz (creg_eval _ _ _ Gz) QT) in Pt.
    exact (cper_r_eq _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (comp_eq_eval _ _ _ _ _ Ee (seq_refl _)) Pt).
  - intros Ey; apply ML.
    assert (Ey' : dsubst (dcomp (dscons y s) (dup delta)) (dshift_dim r) = dsubst (dcomp (dscons y s) (dup delta)) (dvar 0)).
    { rewrite (dsubst_ext _ _ _ Qd); cbn [dsubst]; rewrite dsubst_dscons_shift; exact Ey. }
    pose proof (Mv _ _ (gcom_rel_base _ _ _ _ _ _ _ _ _ _ _ _ _ Gz P Ey')) as Pb; unfold tm_dshift in Pb.
    assert (QS : seq (dcomp (dcomp (dscons y s) (dup delta)) dshift) (dcomp s delta)) by (intros i; exact (Qd (S i))).
    rewrite (cper_r_dsubst _ _ _ _ _ _ _ _ _ GE Gz (creg_eval _ _ _ Gz) QS) in Pb.
    refine (cper_r_eq _ _ _ _ _ _ GE (creg_shift _ _ (creg_eval _ _ _ G)) _ Pb).
    exact (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ Ee (seq_refl _)) (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
Qed.

(** * Examples *)

(** A coercion in a universe is tied to its value. *)
Example gcoe_tie_univ l j rho delta Delta A' r r' u U : cereg rho ->
  gcom_prem l (TU j) rho delta Delta A' r r' cbot abort u abort U ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A') (coe A' (dsubst delta r) (dsubst delta r') u) (ceval (coe (TU j) r r' U) rho delta).
Proof. apply gcoe_tie. Qed.
