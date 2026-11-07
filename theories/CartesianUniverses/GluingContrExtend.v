(** [contr_extend] in C4's gluing family (Gluing.v): a glued contraction, tied to its closure, and an
    element glued and tied where [b] holds give the premises of the composition at the constant
    line ([gcontr_extend_prem]), and so the glued extension where the Kan predicate of gluing holds
    there ([gl_contr_extend]), by a composition at any constant line ([gl_const_end]). Part (n4e5c2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingContrAt.v (CartesianCircle), [glued_contr_extend_eval].
    Departure: the premises are a record whose model part is NbeKanContr.v's [ckan_prem_contr],
    and the type of the extension is the instance's, by the relation to the closure.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingContrParts.
From Loquat.CartesianUniverses Require Import GluingKanAt GluingPathParts NbeKanIcomX Presupposition NbeSemComplete.
Import ListNotations.

(** * The constant line *)

Lemma gty_rel_dshift Delta A Ac rho delta : cereg rho -> gty_rel Delta A Ac rho delta ->
  gty_rel (dshift_ctx Delta) (ty_dshift A) (ty_dshift Ac) (cenv_shift dshift rho) (dup delta).
Proof.
  intros G H tau xi Theta Hxi Wd.
  rewrite <- dctx_dshift, dctx_comp in Hxi.
  destruct (H (dcomp tau dshift) xi Theta Hxi Wd) as (k & C).
  exists k; unfold ty_dshift; rewrite ty_dsubst_comp.
  pose proof (cereg_cenv_ctx Theta (fun k => k)) as GE.
  pose proof (cereg_ren xi _ (cereg_shift (dcomp tau dshift) _ G)) as G1.
  pose proof (cereg_ren xi _ (cereg_shift tau _ (cereg_shift dshift _ G))) as G2.
  apply (cteq_dsubst_r _ _ _ _ _ _ _ _ GE G2).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE G1 GE G2 (ceenv_refl _) (seq_refl _) _ _ C).
  - intros n; apply comp_eq_ren, ceenv_later, G.
  - intros i; unfold dcomp at 1; rewrite dsubst_dcomp; reflexivity.
Qed.

Lemma contr_tube_inst y s c x : tm_dsubst (dscons y s) (contr_tube c x) = papp (app (snd (tm_dsubst s c)) (tm_dsubst s x)) y.
Proof.
  unfold contr_tube; cbn [tm_dsubst]; rewrite !tm_dsubst_dscons_dshift; reflexivity.
Qed.

Lemma gtie_contr_tube Gamma Y u c x E D y : cereg E ->
  gtie Gamma Y u (cpapp (capp (csnd (ceval c E D)) (ceval x E D)) y) -> gtie Gamma Y u (ceval (contr_tube c x) E (dscons y D)).
Proof.
  intros G H0; destruct (contr_tube_moves c x E D y G) as (H1 & H2 & H3 & H4 & R1 & R2 & R3 & R4).
  apply (gtie_ccof _ _ _ _ _ R4 H4), (gtie_csim _ _ _ _ _ R3 H3), (gtie_ext _ _ _ _ _ R2 H2).
  exact (gtie_ccof _ _ _ _ _ R1 H1 H0).
Qed.

(** * The premises *)

(** * A composition at a constant line *)

(** The Kan predicate of gluing and its tie at a constant line give a composition glued and tied
    at the line's own type. *)
Lemma gl_const_end l Ac rho delta Delta A r r' a t b T B : cereg rho ->
  (forall s, cteq l Ac (cenv_shift s rho) (dcomp s delta) Ac (cenv_shift s rho) (dcomp s delta)) ->
  gkan l (ty_dshift Ac) rho delta -> gkan_tie (ty_dshift Ac) rho delta ->
  gcom_prem l (ty_dshift Ac) rho delta Delta (ty_dshift A) r r' a t b T B ->
  cper Ac rho delta (ceval (hcom Ac r r' a T B) rho delta) (ceval (hcom Ac r r' a T B) rho delta) ->
  gl_one l Ac rho delta Delta A (hcom A (dsubst delta r) (dsubst delta r') (csubst delta a) t b) (ceval (hcom Ac r r' a T B) rho delta) /\
  gtie Delta A (hcom A (dsubst delta r) (dsubst delta r') (csubst delta a) t b) (ceval (hcom Ac r r' a T B) rho delta).
Proof.
  intros G HA KG KT Pr Pm.
  pose proof (KG _ _ _ _ _ _ _ _ _ Pr) as G1.
  pose proof (KT _ _ _ _ _ _ _ _ _ _ Pr) as Y1.
  rewrite ty_dsubst1_shift in G1, Y1.
  split; [| exact Y1].
  pose proof (cereg_shift dvar _ G) as G2.
  pose proof (cteq_const_line _ _ _ _ _ _ (dsubst delta r') G G (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G2 G2 G G (ceenv_shift_dvar _ G) (dcomp_id_l _) (ceenv_shift_dvar _ G) (dcomp_id_l _) (HA dvar))) as C1.
  exact (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ G G (cteq_sym _ _ _ _ _ _ _ G G C1) Pm G1).
Qed.

Section Extend.
Variables (l : nat) (A Ac : ty) (c C x X : tm) (b : cof) (rho : cenv) (delta : stage) (Delta : list ty).
Local Notation Es s := (cenv_shift s rho).
Local Notation Ds s := (dcomp s delta).
Hypotheses (G : cereg rho) (WA : wf_ty [] Delta A) (GA : gty l Ac rho delta Delta A) (RA : gty_rel Delta A Ac rho delta)
  (HA : forall s, cteq l Ac (Es s) (Ds s) Ac (Es s) (Ds s))
  (Gc : gl l (contractible Ac) rho delta Delta (contractible A) c (ceval C rho delta))
  (Yc : gtie Delta (contractible A) c (ceval C rho delta))
  (Pc : forall s, cper (contractible Ac) (Es s) (Ds s) (ceval C (Es s) (Ds s)) (ceval C (Es s) (Ds s)))
  (Tx : has_ty [csubst delta b] Delta x A)
  (Gx : forall s, Semantics.sat (Ds s) b ->
     gl l Ac (Es s) (Ds s) (dctx s Delta) (ty_dsubst s A) (tm_dsubst s x) (ceval X (Es s) (Ds s)))
  (Yx : forall s, Semantics.sat (Ds s) b ->
     gtie (dctx s Delta) (ty_dsubst s A) (tm_dsubst s x) (ceval X (Es s) (Ds s)))
  (Px : forall s, Semantics.sat (Ds s) b -> cper Ac (Es s) (Ds s) (ceval X (Es s) (Ds s)) (ceval X (Es s) (Ds s)))
  (K : ckan_at l (ty_dshift Ac) (ty_dshift Ac) rho rho delta).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let RC : creg (ceval C rho delta) := creg_eval _ _ _ G.
Let Tc : has_ty [] Delta c (contractible A) := gl_typed _ _ _ _ _ _ _ _ Gc.

Let HAs s s' : cteq l Ac (cenv_shift s' (Es s)) (dcomp s' (Ds s)) Ac (cenv_shift s' (Es s)) (dcomp s' (Ds s)).
Proof.
  pose proof (cereg_shift (dcomp s' s) _ G) as G1; pose proof (cereg_shift s' _ (GS s)) as G2.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G2 G2 (ceenv_later _ _ _ G) (dcomp_assoc _ _ _) (ceenv_later _ _ _ G) (dcomp_assoc _ _ _) (HA (dcomp s' s))).
Qed.

Let Gcs s : gl l (contractible Ac) (Es s) (Ds s) (dctx s Delta) (ty_dsubst s (contractible A)) (tm_dsubst s c) (ceval C (Es s) (Ds s)) :=
  gl_eval_stage _ _ _ _ _ _ _ _ s G Gc.

Let Ycs s : gtie (dctx s Delta) (ty_dsubst s (contractible A)) (tm_dsubst s c) (ceval C (Es s) (Ds s)) :=
  gtie_eval_stage _ _ _ _ _ _ s G Yc.

Let tube s y (Hs : Semantics.sat (Ds s) b) :
  gl l Ac (Es s) (Ds s) (dctx s Delta) (ty_dsubst s A) (papp (app (snd (tm_dsubst s c)) (tm_dsubst s x)) y)
    (cpapp (capp (csnd (ceval C (Es s) (Ds s))) (ceval X (Es s) (Ds s))) y).
Proof.
  pose proof (gl_typed _ _ _ _ _ _ _ _ (Gx s Hs)) as Tx1.
  exact (gl_contr_path _ _ _ _ _ _ _ _ _ (GS s) (creg_eval _ _ _ (GS s)) (HAs s) (gty_dsubst _ s _ _ _ _ _ G GA) (Gcs s)
    _ _ y (wf_ty_wf_ctx _ _ _ (has_ty_wf_ty _ _ _ _ Tx1)) (Ycs s) (Pc s) (Px s Hs) (Gx s Hs) (Yx s Hs)).
Qed.

Let tube_model s y (Hs : Semantics.sat (Ds s) b) :
  cper (ty_dshift Ac) (Es s) (dscons y (Ds s))
    (cpapp (capp (csnd (ceval C (Es s) (Ds s))) (ceval X (Es s) (Ds s))) y) (ctube (contr_tube C X) rho delta s y).
Proof.
  unfold ctube; apply (cper_dshift _ _ _ _ _ _ (GS s)).
  apply cper_contr_tube_r; [exact (GS s) | exact (GS s) |].
  exact (proj1 (cper_contr_path _ _ _ _ _ _ _ (GS s) (Pc s) (Px s Hs)) y).
Qed.

Let tube_tie s y (Hs : Semantics.sat (Ds s) b) :
  gtie (dctx s Delta) (ty_dsubst s A) (papp (app (snd (tm_dsubst s c)) (tm_dsubst s x)) y)
    (cpapp (capp (csnd (ceval C (Es s) (Ds s))) (ceval X (Es s) (Ds s))) y).
Proof.
  pose proof (Ycs s) as Y; pose proof (gl_typed _ _ _ _ _ _ _ _ (Gcs s)) as T1.
  rewrite ty_dsubst_contractible in Y, T1.
  pose proof (gl_typed _ _ _ _ _ _ _ _ (Gx s Hs)) as Tx1.
  exact (gtie_contr_path _ _ _ _ _ _ y (has_ty_wf_ty _ _ _ _ Tx1) T1 Tx1 (creg_eval _ _ _ (GS s)) (creg_eval _ _ _ (GS s)) Y (Yx s Hs)).
Qed.

Let Pc0 : cper (contractible Ac) rho delta (ceval C rho delta) (ceval C rho delta).
Proof. exact (cper_eval_dvar _ _ _ _ _ _ G G (Pc dvar)). Qed.

Let fst_model : cper Ac rho delta (cfst (ceval C rho delta)) (ceval (fst C) rho delta).
Proof.
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_fst _ _ _ G)) (cper_contr_fst _ _ _ _ _ G Pc0)).
Qed.

Theorem gcontr_extend_prem : gcom_prem l (ty_dshift Ac) rho delta Delta (ty_dshift A) d0 d1 b (contr_tube c x) (fst c) (contr_tube C X) (fst C).
Proof.
  refine (gcom_prem_of l (ty_dshift Ac) rho delta Delta (ty_dshift A) d0 d1 b (contr_tube c x) (fst c) (contr_tube C X) (fst C) (gty_rel_dshift _ _ _ _ _ G RA) _ (kan_ok_contr_extend _ _ _ _ _ _ WA Tc Tx) _ _ _ _
    (ckan_prem_contr _ _ _ _ _ _ _ _ _ _ _ _ G G HA Pc (fun _ => iff_refl _) Px) K).
  - intros s y; rewrite ty_dsubst_dscons_dshift.
    exact (gty_one_model _ _ _ _ _ _ _ _ _ (GS s) (GS s) (cteq_const_line _ _ _ _ _ _ _ (GS s) (GS s) (HA s))
      (gty_at _ _ _ _ _ _ (GS s) (gty_dsubst _ s _ _ _ _ _ G GA))).
  - intros s y Hs; rewrite ty_dsubst_dscons_dshift, contr_tube_inst.
    exact (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (cteq_const_line _ _ _ _ _ _ _ (GS s) (GS s) (HA s)) (tube_model s y Hs)
      (gl_one_of_gl _ _ _ _ _ _ _ _ (GS s) (creg_papp _ _ (creg_app _ _ (creg_snd _ (creg_eval _ _ _ (GS s))) (creg_eval _ _ _ (GS s)))) (tube s y Hs))).
  - intros s y Hs; rewrite ty_dsubst_dscons_dshift, contr_tube_inst; unfold ctube.
    exact (gtie_contr_tube _ _ _ _ _ _ _ _ (GS s) (tube_tie s y Hs)).
  - exact (const_at_end _ _ _ _ _ _ _ _ G G HA d0 (fst c) _ (fst C)
      (gl_contr_fst _ _ _ _ _ _ _ _ _ G RC GA Gc) fst_model).
  - cbn [dsubst]; rewrite ty_dsubst1_shift.
    exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G) (ccof_sym _ _ (ccof_eval_fst _ _ _ G))
      (gtie_fst _ _ _ _ _ _ (TE_refl _ _ _ (contractible_wf _ _ _ WA)) RC Yc)).
Qed.

(** Where the Kan predicate of gluing holds at the constant line, the extension is glued and tied. *)
Theorem gl_contr_extend : gkan l (ty_dshift Ac) rho delta -> gkan_tie (ty_dshift Ac) rho delta ->
  gl_one l Ac rho delta Delta A (contr_extend A c (csubst delta b) x) (ceval (contr_extend Ac C b X) rho delta) /\
  gtie Delta A (contr_extend A c (csubst delta b) x) (ceval (contr_extend Ac C b X) rho delta).
Proof.
  intros KG KT.
  exact (gl_const_end _ _ _ _ _ _ _ _ _ _ _ _ _ G HA KG KT gcontr_extend_prem
    (proj1 (cper_contr_extend _ _ _ _ _ _ _ _ _ _ _ _ G G K HA Pc (fun _ => iff_refl _) Px))).
Qed.

End Extend.

(** * Examples *)

(** The premises at the booleans' constant line. *)
Example gcontr_extend_prem_bool l A c C x X b rho delta Delta : cereg rho -> wf_ty [] Delta A ->
  gty l TBool rho delta Delta A -> gty_rel Delta A TBool rho delta ->
  (forall s, cteq l TBool (cenv_shift s rho) (dcomp s delta) TBool (cenv_shift s rho) (dcomp s delta)) ->
  gl l (contractible TBool) rho delta Delta (contractible A) c (ceval C rho delta) ->
  gtie Delta (contractible A) c (ceval C rho delta) ->
  (forall s, cper (contractible TBool) (cenv_shift s rho) (dcomp s delta)
     (ceval C (cenv_shift s rho) (dcomp s delta)) (ceval C (cenv_shift s rho) (dcomp s delta))) ->
  has_ty [csubst delta b] Delta x A ->
  (forall s, Semantics.sat (dcomp s delta) b -> gl l TBool (cenv_shift s rho) (dcomp s delta) (dctx s Delta) (ty_dsubst s A)
     (tm_dsubst s x) (ceval X (cenv_shift s rho) (dcomp s delta))) ->
  (forall s, Semantics.sat (dcomp s delta) b ->
     gtie (dctx s Delta) (ty_dsubst s A) (tm_dsubst s x) (ceval X (cenv_shift s rho) (dcomp s delta))) ->
  (forall s, Semantics.sat (dcomp s delta) b -> cper TBool (cenv_shift s rho) (dcomp s delta)
     (ceval X (cenv_shift s rho) (dcomp s delta)) (ceval X (cenv_shift s rho) (dcomp s delta))) ->
  ckan_at l (ty_dshift TBool) (ty_dshift TBool) rho rho delta ->
  gcom_prem l (ty_dshift TBool) rho delta Delta (ty_dshift A) d0 d1 b (contr_tube c x) (fst c) (contr_tube C X) (fst C).
Proof. intros; eapply gcontr_extend_prem; eassumption. Qed.
