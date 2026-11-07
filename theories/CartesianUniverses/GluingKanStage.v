(** A composition's premises in C4's gluing family at a later stage: [gcom_prem]
    (GluingKan.v) moves along a stage ([gcom_prem_later]), with its line's relation to
    its closure ([gty_rel_line_later], and at one point [gty_rel_line_point]), given the model's Kan predicate there, so that the Kan predicate of gluing at every later stage
    relates a composition ([gcom_gl]) and a filler ([gfill_gl]) at every stage, as [gout] and [gl] ask of a Π or Σ line's
    argument and family. The tie of a composition to its evaluation, as a
    predicate at the closure ([gkan_tie]), which gives a coercion's and a filler's
    ([gcoe_tie], [gfill_tie]). An instance at the stage extended by its value ([ty_dsubst_at], [tm_dsubst_at], [csubst_at]). Parts (n4e4b) and (n4e4c1) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, after NbeKanIcomPrem.v's [ckan_prem_shift], which moves
    the model's part. Departure from that lemma: what [gcom_prem] holds of the
    composition where the cofibration holds or the direction is trivial cannot
    move, since it is asked at one stage and a later stage may satisfy more, so
    the model's Kan predicate at the later stage gives it again.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanFill.
From Loquat.CartesianUniverses Require Import FillTyping NbeKanExt NbeKanIcomX.
Import ListNotations.

(** * An instance read at the stage that extends a stage by its value *)

Lemma ty_dsubst_at s x r X : x = dsubst s r -> ty_dsubst s (ty_dsubst1 r X) = ty_dsubst (dscons x s) X.
Proof. intros ->; unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; reflexivity. Qed.

Lemma tm_dsubst_at s x r u : x = dsubst s r -> tm_dsubst s (tm_dsubst1 r u) = tm_dsubst (dscons x s) u.
Proof. intros ->; unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| i]; reflexivity. Qed.

Lemma csubst_at s x r a : x = dsubst s r -> csubst s (csubst1 r a) = csubst (dscons x s) a.
Proof. intros ->; unfold csubst1; rewrite csubst_comp; apply csubst_ext; intros [| i]; reflexivity. Qed.

(** * One stage along equal closures *)

Lemma gty_one_ext l A rho rho' delta delta' Gamma T :
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  gty_one l A rho delta Gamma T -> gty_one l A rho' delta' Gamma T.
Proof.
  intros Gr Gr' Er Ed (P & E & D & Hp); exists P, E; split; [| exact Hp].
  exact (glu_ext _ _ _ _ _ _ _ _ Gr Gr' Er Ed D).
Qed.

Lemma gl_one_ext l A rho rho' delta delta' Gamma T u c c' :
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' -> creg c' -> comp_eq c c' ->
  gl_one l A rho delta Gamma T u c -> gl_one l A rho' delta' Gamma T u c'.
Proof.
  intros Gr Gr' Er Ed Gc Ec (P & E & D & He); exists P, E.
  assert (D' := glu_ext _ _ _ _ _ _ _ _ Gr Gr' Er Ed D).
  split; [exact D' | exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D' Gr' Gc Ec He)].
Qed.

(** * The premises at a later stage *)

(** The line at a later stage, related to its closure. *)
Lemma gty_rel_line_later Delta A' A rho s delta : cereg rho ->
  gty_rel (dshift_ctx Delta) A' A (cenv_shift dshift rho) (dup delta) ->
  gty_rel (dshift_ctx (dctx s Delta)) (ty_dsubst (dup s) A') A
    (cenv_shift dshift (cenv_shift s rho)) (dup (dcomp s delta)).
Proof.
  intros G Hr.
  pose proof (gty_rel_dsubst (dup s) _ _ _ _ _ (cereg_shift _ _ G) Hr) as H1.
  assert (Ec : dctx (dup s) (dshift_ctx Delta) = dshift_ctx (dctx s Delta)).
  { rewrite <- (dctx_dshift Delta), <- (dctx_dshift (dctx s Delta)), !dctx_comp; apply map_ext; intros X; apply ty_dsubst_ext; intros i; reflexivity. }
  rewrite Ec in H1.
  refine (gty_rel_eenv _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)) (cereg_shift _ _ (cereg_shift _ _ G)) _ _ H1).
  - refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (ceenv_trans _ _ _ (ceenv_shift_seq _ _ _ G _) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)))).
    intros i; reflexivity.
  - intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons]; unfold dshift_dim.
    rewrite !dsubst_comp; apply dsubst_ext; intros j; reflexivity.
Qed.

(** The line at one point of a later stage, related to its closure. *)
Lemma gu_env rho (G : cereg rho) s x : ceenv (cenv_shift (dscons x s) (cenv_shift dshift rho)) (cenv_shift s rho).
Proof. exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) (fun k => comp_eq_refl _)). Qed.

Lemma gu_seq delta s x : seq (dcomp (dscons x s) (dup delta)) (dscons x (dcomp s delta)).
Proof.
  intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons].
  rewrite dsubst_comp; apply dsubst_ext; intros j; reflexivity.
Qed.

Lemma gty_rel_line_point Delta A' A rho s delta x : cereg rho ->
  gty_rel (dshift_ctx Delta) A' A (cenv_shift dshift rho) (dup delta) ->
  gty_rel (dctx s Delta) (ty_dsubst (dscons x s) A') A (cenv_shift s rho) (dscons x (dcomp s delta)).
Proof.
  intros G Hr.
  pose proof (gty_rel_dsubst (dscons x s) _ _ _ _ _ (cereg_shift dshift _ G) Hr) as H1.
  rewrite dctx_dscons_dshift in H1.
  exact (gty_rel_eenv _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)) (cereg_shift s _ G) (gu_env rho G s x) (gu_seq delta s x) H1).
Qed.

Section Later.
Variables (l : nat) (A : ty) (rho : cenv) (delta s : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l A rho delta Delta A' r r' a t b T B).

Local Notation E0 := (cenv_shift s rho).
Local Notation D0 := (dcomp s delta).

Theorem gcom_prem_later : ckan_at l A A E0 E0 D0 ->
  gcom_prem l A E0 D0 (dctx s Delta) (ty_dsubst (dup s) A') r r' a (tm_dsubst (dup s) t) (tm_dsubst s b) T B.
Proof.
  intros K.
  assert (G1 : forall z, cereg (cenv_shift z rho)) by (intros; apply cereg_shift, G).
  assert (GS : forall z, cereg (cenv_shift z E0)) by (intros; apply cereg_shift, G1).
  pose proof (creg_eval B _ delta G) as RB.
  refine (gcom_prem_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G G (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H)) K).
  - exact (gty_rel_line_later _ _ _ _ s _ G (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  - intros sigma x; rewrite dctx_comp, ty_dsubst_dup_dscons.
    exact (gty_one_ext _ _ _ _ _ _ _ _ (G1 _) (GS _) (ceenv_later _ _ _ G) (seq_later_cons _ _ _ _)
      (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H _ x)).
  - pose proof (kan_ok_dsubst s _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as HK.
    rewrite !dsubst_comp, csubst_comp in HK; exact HK.
  - intros sigma x Hs; apply sat_later_iff in Hs; rewrite dctx_comp, ty_dsubst_dup_dscons, tube_tm.
    exact (gl_one_ext _ _ _ _ _ _ _ _ _ _ _ (G1 _) (GS _) (ceenv_later _ _ _ G) (seq_later_cons _ _ _ _)
      (creg_eval _ _ _ (GS _)) (comp_eq_ctube_later _ _ _ _ _ _ G)
      (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H _ x Hs)).
  - intros sigma x Hs; apply sat_later_iff in Hs; rewrite dctx_comp, ty_dsubst_dup_dscons, tube_tm.
    exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (GS _)) (comp_eq_ctube_later _ _ _ _ _ _ G)
      (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H _ x Hs)).
  - pose proof (gl_dsubst l s _ _ _ _ _ _ _ G RB (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as G0.
    rewrite ty_dsubst_dsubst1, <- dsubst_dcomp in G0.
    refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ (G1 _) (G1 _) (ceenv_refl _) _ (creg_eval _ _ _ (G1 _))
      (comp_eq_shift_eval _ _ _ _ G) G0).
    apply seq_shift_cons.
  - pose proof (gtie_dsubst s _ _ _ _ RB (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as G0.
    rewrite ty_dsubst_dsubst1, <- dsubst_dcomp in G0.
    exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (G1 _)) (comp_eq_shift_eval _ _ _ _ G) G0).
Qed.

End Later.

(** * A composition at every stage *)

Theorem gcom_gl l A rho delta Delta A' r r' a t b T B : cereg rho ->
  (forall s, gkan l A (cenv_shift s rho) (dcomp s delta)) ->
  (forall s, ckan_at l A A (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta)) ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  gl l A rho (dscons (dsubst delta r') delta) Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
    (ceval (com A r r' a T B) rho delta).
Proof.
  intros G K KM H s.
  assert (GS : cereg (cenv_shift s rho)) by (apply cereg_shift, G).
  pose proof (K s _ _ _ _ _ _ _ _ _ (gcom_prem_later _ _ _ _ s _ _ _ _ _ _ _ _ _ G H (KM s))) as (P & E & D & He).
  assert (D' := glu_ext _ _ _ _ _ _ _ _ GS GS (ceenv_refl _) (seq_sym _ _ (seq_shift_cons s delta r')) D).
  exists P, E; split; [exact D' |].
  rewrite ty_dsubst_dsubst1; cbn [tm_dsubst]; rewrite <- !dsubst_dcomp, csubst_comp.
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D' GS (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G)) He).
Qed.

(** * The filler at every stage *)

Theorem gfill_gl l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  (forall s, gkan l (ty_dsubst (dup dshift) A) (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta))) ->
  (forall s, ckan_at l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A)
    (cenv_shift s (cenv_shift dshift rho)) (cenv_shift s (cenv_shift dshift rho)) (dcomp s (dup delta))) ->
  gl l (ty_dsubst (dup dshift) A) (cenv_shift dshift rho) (dscons (dvar 0) (dup delta)) (dshift_ctx Delta) A'
    (fill A' (dsubst delta r) (csubst delta a) t b) (ceval (fill A r a T B) (cenv_shift dshift rho) (dup delta)).
Proof.
  intros G H K KM.
  pose proof (cereg_shift dshift _ G) as GE.
  pose proof (gcom_gl _ _ _ _ _ _ _ _ _ _ _ _ _ GE K KM (gcom_prem_fill _ _ _ _ _ _ _ _ _ _ _ _ _ G H (ckan_at_dvar _ _ _ _ _ _ GE GE (KM dvar)))) as Hg.
  rewrite fill_dims, fill_cof in Hg; cbn [dsubst dup dscons] in Hg.
  rewrite ty_dsubst1_fill in Hg; exact Hg.
Qed.

(** * The relation of a composition to its evaluation *)

(** A composition's tie to its evaluation in the model, given the line's instances
    related to the closure's: what a Π or Σ clause asks of a coercion and a filler
    it passes as an argument, and what gluing's clauses do not say. *)
Definition gkan_tie (A : ty) (rho : cenv) (delta : stage) : Prop :=
  forall l Delta A' r r' a t b T B, gcom_prem l A rho delta Delta A' r r' a t b T B ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
    (ceval (com A r r' a T B) rho delta).

Theorem gcoe_tie l A rho delta Delta A' r r' u U : gkan_tie A rho delta ->
  gcom_prem l A rho delta Delta A' r r' cbot abort u abort U ->
  gtie Delta (ty_dsubst1 (dsubst delta r') A') (coe A' (dsubst delta r) (dsubst delta r') u)
    (ceval (coe A r r' U) rho delta).
Proof. intros K; exact (K _ _ _ _ _ _ _ _ _ _). Qed.

Theorem gfill_tie l A rho delta Delta A' r r' a t b T B : cereg rho ->
  gcom_prem l A rho delta Delta A' r r' a t b T B ->
  ckan_at l (ty_dsubst (dup dshift) A) (ty_dsubst (dup dshift) A) (cenv_shift dshift rho) (cenv_shift dshift rho) (dup delta) ->
  gkan_tie (ty_dsubst (dup dshift) A) (cenv_shift dshift rho) (dup delta) ->
  gtie (dshift_ctx Delta) A' (fill A' (dsubst delta r) (csubst delta a) t b)
    (ceval (fill A r a T B) (cenv_shift dshift rho) (dup delta)).
Proof.
  intros G H K0 K.
  pose proof (K _ _ _ _ _ _ _ _ _ _ (gcom_prem_fill _ _ _ _ _ _ _ _ _ _ _ _ _ G H K0)) as Hg.
  rewrite fill_dims, fill_cof in Hg; cbn [dsubst dup dscons] in Hg.
  rewrite ty_dsubst1_fill in Hg; exact Hg.
Qed.

(** * Examples *)

(** A composition along a line of booleans, at every stage. *)
Example gcom_gl_bool l rho delta Delta A' r r' a t b T B : cereg rho ->
  (forall s, ckan_at l TBool TBool (cenv_shift s rho) (cenv_shift s rho) (dcomp s delta)) ->
  gcom_prem l TBool rho delta Delta A' r r' a t b T B ->
  gl l TBool rho (dscons (dsubst delta r') delta) Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b) (ceval (com TBool r r' a T B) rho delta).
Proof.
  intros G; apply gcom_gl; [exact G |].
  intros s; apply gkan_bool, cereg_shift, G.
Qed.
