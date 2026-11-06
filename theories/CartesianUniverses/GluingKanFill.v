(** Coercion and filling in C4's gluing family: [gcom_prem] (GluingKan.v) at the
    empty tube of a coercion ([gcom_prem_coe]), and at the filler's line from
    the composition's ([gcom_prem_fill]), so that the Kan predicate of gluing at
    the line gives the coercion ([gcoe_at]), and at the filler's line the filler
    ([gfill_at]). The cases of the predicate at Π and Σ read them. Part (n4e4a) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtCoe.v and GluingComAtFill.v
    (CartesianCircle), whose [glued_coe_at] and [glued_fill_at] these are, and
    NbeKanFill.v's [fill_kan_prem] for the model's premises. Departure: the line of the
    filler is moved along the model ([gty_one_model], [gl_model]), since its
    closure's relation is read from no shape.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require InstanceLaws Semantics.
From Loquat.CartesianUniverses Require Export GluingKanBound.
From Loquat.CartesianUniverses Require Import FillTyping NbeSemComplete NbeSimClo GluingPathParts.
Import ListNotations.

(** * Along similar computations *)

Lemma gtie_csim Gamma T u c c' : creg c' -> csim c' c -> gtie Gamma T u c -> gtie Gamma T u c'.
Proof.
  intros R C H tau xi Delta Hxi Wd.
  pose proof (H _ _ _ Hxi Wd) as P; pose proof (cper_reg _ _ _ _ _ P) as (R1 & _).
  exact (cper_csim _ _ _ _ _ _ _ (cereg_cenv_ctx Delta (fun k => k)) R1 (creg_ren xi _ (creg_shift tau _ R))
    (csim_refl _) (fun m s => rsim_ren xi _ _ (C m _)) P).
Qed.

(** * Premises from the model's Kan predicate *)

(** The premises of [gcom_prem], given the model's Kan predicate for what it asks of
    the composition. *)
Lemma gcom_prem_of l A rho delta Delta A' r r' a t b T B :
  (forall sigma x, gty_one l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (dctx sigma Delta) (ty_dsubst (dscons x sigma) A')) ->
  kan_ok [] Delta A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    gl_one l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta)) (dctx sigma Delta)
      (ty_dsubst (dscons x sigma) A') (tm_dsubst (dscons x sigma) t) (ctube T rho delta sigma x)) ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    gtie (dctx sigma Delta) (ty_dsubst (dscons x sigma) A') (tm_dsubst (dscons x sigma) t)
      (ctube T rho delta sigma x)) ->
  gl l A rho (dscons (dsubst delta r) delta) Delta (ty_dsubst1 (dsubst delta r) A') b (ceval B rho delta) ->
  gtie Delta (ty_dsubst1 (dsubst delta r) A') b (ceval B rho delta) ->
  ckan_prem l A A rho rho delta r r r' r' a a T T B B ->
  ckan_at l A A rho rho delta ->
  gcom_prem l A rho delta Delta A' r r' a t b T B.
Proof.
  intros HL HK Ht Htt Hb Hbt PM K.
  pose proof PM as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (K _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (C1 & C2 & C3).
  constructor; assumption.
Qed.

(** * The coercion *)

Lemma sat_cbot delta : ~ Semantics.sat delta cbot.
Proof. intros F; discriminate F. Qed.

Lemma gcom_prem_coe l A rho delta Delta A' r r' u U :
  (forall sigma x, gty_one l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (dctx sigma Delta) (ty_dsubst (dscons x sigma) A')) ->
  (forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))) ->
  wf_ty [] (dshift_ctx Delta) A' -> has_ty [] Delta u (ty_dsubst1 (dsubst delta r) A') ->
  gl l A rho (dscons (dsubst delta r) delta) Delta (ty_dsubst1 (dsubst delta r) A') u (ceval U rho delta) ->
  gtie Delta (ty_dsubst1 (dsubst delta r) A') u (ceval U rho delta) ->
  cper A rho (dscons (dsubst delta r) delta) (ceval U rho delta) (ceval U rho delta) ->
  ckan_at l A A rho rho delta ->
  gcom_prem l A rho delta Delta A' r r' cbot abort u abort U.
Proof.
  intros HL HT Hw Hu Hb Hbt Pb K.
  refine (gcom_prem_of l A rho delta Delta A' r r' cbot abort u abort U HL (kan_ok_coe [] Delta A' _ _ u Hw Hu) _ _ Hb Hbt _ K).
  1, 2: intros sigma x F; exfalso; exact (sat_cbot _ F).
  split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [exact HT | split; [exact Pb | split]]]]];
    intros sigma; [intros x |]; intros F; exfalso; exact (sat_cbot _ F).
Qed.

Theorem gcoe_at l A rho delta Delta A' r r' u U :
  gkan l A rho delta -> gcom_prem l A rho delta Delta A' r r' cbot abort u abort U ->
  gl_one l A rho (dscons (dsubst delta r') delta) Delta (ty_dsubst1 (dsubst delta r') A')
    (coe A' (dsubst delta r) (dsubst delta r') u) (ceval (coe A r r' U) rho delta).
Proof. intros K H; exact (K _ _ _ _ _ _ _ _ _ H). Qed.

(** * The filler's line *)

Section Fill.
Variables (l : nat) (A : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l A rho delta Delta A' r r' a t b T B).

Local Notation Z := (dup dshift).
Local Notation E0 := (cenv_shift dshift rho).
Local Notation D0 := (dup delta).
Local Notation A0 := (ty_dsubst Z A).

Lemma fill_gctx sigma : dctx sigma (dshift_ctx Delta) = dctx (dcomp sigma dshift) Delta.
Proof. rewrite <- (dctx_dshift Delta), dctx_comp; reflexivity. Qed.

Lemma fill_gty x sigma C : ty_dsubst (dscons x sigma) (ty_dsubst Z C) = ty_dsubst (dscons x (dcomp sigma dshift)) C.
Proof. rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; reflexivity. Qed.

Lemma fill_gtm x sigma u : tm_dsubst (dscons x sigma) (tm_dsubst Z u) = tm_dsubst (dscons x (dcomp sigma dshift)) u.
Proof. rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| i]; reflexivity. Qed.

Lemma fill_gstage sigma x :
  seq (dscons x (dcomp (dcomp sigma dshift) delta)) (dcomp (dscons x (dcomp sigma D0)) Z).
Proof.
  intros [| i]; [reflexivity |].
  change (dsubst (dcomp sigma dshift) (delta i) = dsubst sigma (dsubst dshift (delta i))).
  now rewrite dsubst_comp.
Qed.

Lemma fill_model : ckan_prem l A0 A0 E0 E0 D0 (dshift_dim r) (dshift_dim r) (dvar 0) (dvar 0)
  (cshift a) (cshift a) (tm_dsubst Z T) (tm_dsubst Z T) (tm_dshift B) (tm_dshift B).
Proof.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & E3 & E4 & E5 & E6 & E7).
  exact (fill_kan_prem l A A r r a a T T B B rho rho delta G G eq_refl E3 E4 E5 E6 E7 dshift (dvar 0)).
Qed.

Lemma fill_self sigma x : cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
  A (cenv_shift sigma rho) (dscons x (dcomp sigma delta)).
Proof. exact (proj1 (proj2 (proj2 (proj2 (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H)))) sigma x). Qed.

(** The original line and the filler's, in the model. *)
Lemma fill_cteq sigma x : cteq l A (cenv_shift (dcomp sigma dshift) rho) (dscons x (dcomp (dcomp sigma dshift) delta))
  A0 (cenv_shift sigma E0) (dscons x (dcomp sigma D0)).
Proof.
  assert (Gc : cereg (cenv_shift (dcomp sigma dshift) rho)) by (apply cereg_shift, G).
  assert (G2 : cereg (cenv_shift sigma E0)) by (apply cereg_shift, cereg_shift, G).
  apply (cteq_dsubst_r _ _ _ _ _ _ _ _ Gc G2).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gc Gc Gc G2 (ceenv_refl _) (seq_refl _)
    (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (fill_gstage sigma x) (fill_self _ x)).
Qed.

(** A computation that reads a term at the original closure, against the filler's. *)
Lemma fill_cper Y E1 S1 E2 S2 z u c : cereg E1 -> cereg E2 -> comp_eq c (ceval u E2 (dcomp S2 z)) -> creg c ->
  cper Y E1 S1 (ceval (tm_dsubst z u) E2 S2) (ceval (tm_dsubst z u) E2 S2) ->
  cper Y E1 S1 c (ceval (tm_dsubst z u) E2 S2).
Proof.
  intros G1 G2 Ec Rc P.
  rewrite (cper_l_dsubst _ _ _ _ _ _ _ _ _ G1 G2 (creg_eval _ _ _ G2) (seq_refl _)) in P.
  exact (cper_l_eq _ _ _ _ _ _ G1 Rc (comp_eq_sym _ _ Ec) P).
Qed.

Lemma fill_tie Gamma X u' z u c E2 S2 : cereg E2 -> comp_eq c (ceval u E2 (dcomp S2 z)) ->
  gtie Gamma X u' c -> gtie Gamma X u' (ceval (tm_dsubst z u) E2 S2).
Proof.
  intros G2 Ec Ht.
  refine (gtie_csim _ _ _ _ _ (creg_eval _ _ _ G2) (fun m => eval_dsubst_sim m _ _ _ _)
    (gtie_ext _ _ _ _ _ (creg_eval _ _ _ G2) Ec Ht)).
Qed.

Lemma fill_tube_eq sigma x : comp_eq (ctube T rho delta (dcomp sigma dshift) x)
  (ceval T (cenv_shift sigma E0) (dcomp (dscons x (dcomp sigma D0)) Z)).
Proof.
  apply comp_eq_eval; [exact (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) | exact (fill_gstage sigma x)].
Qed.

Lemma fill_dims : dsubst D0 (dshift_dim r) = dshift_dim (dsubst delta r).
Proof. unfold dshift_dim; rewrite !dsubst_comp; apply dsubst_ext; intros; reflexivity. Qed.

Lemma fill_cof : csubst D0 (cshift a) = cshift (csubst delta a).
Proof. unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros; reflexivity. Qed.

Lemma fill_gty1 q C : ty_dsubst dshift (ty_dsubst1 q C) = ty_dsubst1 (dshift_dim q) (ty_dsubst Z C).
Proof. unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; reflexivity. Qed.

Lemma fill_sat sigma : Semantics.sat (dcomp sigma D0) (cshift a) -> Semantics.sat (dcomp (dcomp sigma dshift) delta) a.
Proof. exact (proj1 (InstanceLaws.sat_line_stage sigma dshift (dvar 0) delta a)). Qed.

(** The composition's premises at the filler's line. *)
Theorem gcom_prem_fill : ckan_at l A0 A0 E0 E0 D0 ->
  gcom_prem l A0 E0 D0 (dshift_ctx Delta) (ty_dsubst Z A') (dshift_dim r) (dvar 0) (cshift a)
    (tm_dsubst Z t) (tm_dshift b) (tm_dsubst Z T) (tm_dshift B).
Proof.
  intros K.
  pose proof fill_model as PM.
  pose proof PM as (_ & _ & _ & _ & Pb & Pt & _).
  assert (GE : cereg E0) by (apply cereg_shift, G).
  assert (GS : forall sigma, cereg (cenv_shift sigma E0)) by (intros; apply cereg_shift, GE).
  assert (G1 : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  pose proof (creg_eval B _ delta G) as RB.
  refine (gcom_prem_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ PM K).
  - intros sigma x; rewrite fill_gctx, fill_gty.
    exact (gty_one_model _ _ _ _ _ _ _ _ _ (G1 _) (GS _) (fill_cteq _ _) (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H _ x)).
  - rewrite fill_dims, fill_cof; exact (kan_ok_fill _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
  - intros sigma x Hs; rewrite fill_gctx, fill_gty, fill_gtm.
    refine (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ (G1 _) (GS _) (fill_cteq sigma x) _
      (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H _ x (fill_sat _ Hs))).
    exact (fill_cper _ _ _ _ _ _ _ _ (GS _) (GS _) (fill_tube_eq sigma x) (creg_eval _ _ _ (G1 _)) (Pt sigma x Hs)).
  - intros sigma x Hs; rewrite fill_gctx, fill_gty, fill_gtm.
    exact (fill_tie _ _ _ _ _ _ _ _ (GS _) (fill_tube_eq sigma x)
      (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H _ x (fill_sat _ Hs))).
  - rewrite fill_dims in Pb |- *.
    pose proof (gl_dsubst l dshift _ _ _ _ _ _ _ G RB (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as G0.
    rewrite dctx_dshift, fill_gty1 in G0.
    assert (Cl : cteq l A E0 (dcomp dshift (dscons (dsubst delta r) delta)) A0 E0
        (dscons (dshift_dim (dsubst delta r)) D0)).
    { apply (cteq_dsubst_r _ _ _ _ _ _ _ _ GE GE).
      refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE GE GE GE (ceenv_refl _) _ (ceenv_refl _) _
        (fill_self dshift (dshift_dim (dsubst delta r))));
        intros [| i]; reflexivity. }
    assert (Pc : cper A0 E0 (dscons (dshift_dim (dsubst delta r)) D0)
        (comp_shift dshift (ceval B rho delta)) (ceval (tm_dshift B) E0 D0)).
    { refine (fill_cper _ _ _ _ _ _ _ _ GE GE _ (creg_shift _ _ RB) Pb).
      exact (comp_eq_shift_eval _ _ _ _ G). }
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ GE GE Cl Pc G0) as Gm.
    rewrite Nat.max_id in Gm; exact Gm.
  - rewrite fill_dims.
    pose proof (gtie_dsubst dshift _ _ _ _ RB (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as G0.
    rewrite dctx_dshift, fill_gty1 in G0.
    exact (fill_tie _ _ _ dshift B _ E0 D0 GE (comp_eq_shift_eval _ _ _ _ G) G0).
Qed.

(** The filler of a composition, at the filler's line, from the Kan predicates there. *)
Theorem gfill_at : gkan l A0 E0 D0 -> ckan_at l A0 A0 E0 E0 D0 ->
  gl_one l A0 E0 (dscons (dvar 0) D0) (dshift_ctx Delta) A'
    (fill A' (dsubst delta r) (csubst delta a) t b) (ceval (fill A r a T B) E0 D0).
Proof.
  intros K KM; pose proof (K _ _ _ _ _ _ _ _ _ (gcom_prem_fill KM)) as Hg.
  rewrite fill_dims, fill_cof in Hg; cbn [dsubst dup dscons] in Hg.
  rewrite ty_dsubst1_fill in Hg; exact Hg.
Qed.

End Fill.

(** * Examples *)

(** The coercion along a line of booleans. *)
Example gcoe_at_bool l rho delta Delta A' r r' u U : cereg rho ->
  gcom_prem l TBool rho delta Delta A' r r' cbot abort u abort U ->
  gl_one l TBool rho (dscons (dsubst delta r') delta) Delta (ty_dsubst1 (dsubst delta r') A')
    (coe A' (dsubst delta r) (dsubst delta r') u) (ceval (coe TBool r r' U) rho delta).
Proof. intros G; exact (gcoe_at _ _ _ _ _ _ _ _ _ _ (gkan_bool _ _ _ G)). Qed.
