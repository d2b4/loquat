(** The Kan predicate of C4's gluing family (Gluing.v) at one closure: [gkan l
    A ρ δ] says that a composition in the line [A], evaluated under [ρ] and
    [δ], is related at the line's target to a composition of the instance's
    dimensions and cofibration, given the instance's line glued at each stage
    of the closure, its tube where its cofibration holds and its base, and their
    relations in the completeness model ([gcom_prem]). Each is
    read at one stage ([gty_one], [gl_one]), as GluingComBase.v reads them. A
    line is valid when it is equal to itself in the model at every renaming and
    stage of its environment ([kvalid]), as each line equal to itself at each point
    of each later renaming and stage is ([kvalid_of_lines]); the model is not
    Kripke in renamings, so the premises give no line's validity, and the
    predicate is asked at the levels below only at valid lines ([gkanv]). Its
    cases at [bool] and the circle, where the instance's line need only equal
    the type. Parts (n4e2) and (n4e7e6c2a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtLine.v (CartesianCircle),
    whose [glued_com_at] is this at a line's size, and the completeness model's
    [ckan_rel] (NbeKanClause.v), which reads the line's closures so. Departure:
    a line's instance is glued to its closure, not read from its shape, so at
    [bool] and the circle it equals the type up to [ty_eq] ([kan_ok_conv]).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Entailment Semantics.
From Loquat.LibCubical Require KanConv.
From Loquat.CartesianUniverses Require Export GluingComBool.
From Loquat.CartesianUniverses Require Import NfOfUnique Presupposition.
Import ListNotations.

(** * One stage of the relations *)

(** [gty] and [gl] at one stage of the closure. *)
Definition gty_one (l : nat) (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty) : Prop :=
  exists P E, glu l A rho delta P E /\ P Gamma T.

Definition gl_one (l : nat) (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty)
    (u : tm) (c : comp) : Prop :=
  exists P E, glu l A rho delta P E /\ E Gamma T u c.

(** Along equal types and terms. *)
Lemma gty_one_conv l A rho delta Gamma T T' : cereg rho ->
  gty_one l A rho delta Gamma T -> ty_eq [] Gamma T T' -> gty_one l A rho delta Gamma T'.
Proof.
  intros Gr (P & E & D & Hp) Q; exists P, E; split; [exact D |].
  exact (proj1 (glu_conv l (gels l) (fun k _ => gels_conv l k) _ _ _ _ _ D Gr) _ _ _ Hp Q).
Qed.

Lemma gl_one_conv k Y E D Gamma Z Z' u u' c : cereg E -> gl_one k Y E D Gamma Z u c -> ty_eq [] Gamma Z Z' ->
  tm_eq [] Gamma u u' Z -> gl_one k Y E D Gamma Z' u' c.
Proof.
  intros GY (P & Q & Dg & He) EZ Eu.
  exact (ex_intro _ P (ex_intro _ Q (conj Dg (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ Dg GY He EZ Eu)))).
Qed.

Lemma gl_one_ty l A rho delta Gamma T T' u c : cereg rho ->
  gl_one l A rho delta Gamma T u c -> ty_eq [] Gamma T T' -> gl_one l A rho delta Gamma T' u c.
Proof.
  intros Gr (P & E & D & He) Q; exists P, E; split; [exact D |].
  exact (glu_tm_ty _ _ _ _ _ _ _ _ _ _ _ D Gr He Q).
Qed.

(** * The predicate *)

(** What a composition's relation reads. The base is related at every stage of
    its closure, since a composition's reading reads it at each. The tube is
    related where the cofibration holds, at the stages [ctube] reads it. Each has
    its tie to its evaluation in the model ([gtie]), since reification reads it.
    In the model, the premises of the Kan predicate ([ckan_prem]), which relate
    the composition's parts; the composition's own relations follow, by its tie
    (GluingKanTieValid.v). The instance's line is related to its closure
    ([gty_rel]), from which a tube of a path's endpoints reads their ties. *)
Record gcom_prem (l : nat) (A : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
    (r r' : dim) (a : cof) (t b T B : tm) : Prop := {
  gp_line : forall sigma x, gty_one l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (dctx sigma Delta) (ty_dsubst (dscons x sigma) A');
  gp_kan : kan_ok [] Delta A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b;
  gp_tube : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    gl_one l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta)) (dctx sigma Delta)
      (ty_dsubst (dscons x sigma) A') (tm_dsubst (dscons x sigma) t) (ctube T rho delta sigma x);
  gp_tube_tie : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    gtie (dctx sigma Delta) (ty_dsubst (dscons x sigma) A') (tm_dsubst (dscons x sigma) t)
      (ctube T rho delta sigma x);
  gp_base : gl l A rho (dscons (dsubst delta r) delta) Delta (ty_dsubst1 (dsubst delta r) A') b (ceval B rho delta);
  gp_base_tie : gtie Delta (ty_dsubst1 (dsubst delta r) A') b (ceval B rho delta);
  gp_model : ckan_prem l A A rho rho delta r r r' r' a a T T B B;
  gp_rel : gty_rel (dshift_ctx Delta) A' A (cenv_shift dshift rho) (dup delta)
}.

(** The line, at each later stage and point, related to itself. *)
Lemma gp_self l A rho delta Delta A' r r' a t b T B : gcom_prem l A rho delta Delta A' r r' a t b T B ->
  forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    A (cenv_shift sigma rho) (dscons x (dcomp sigma delta)).
Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H))))). Qed.

Definition gkan (l : nat) (A : ty) (rho : cenv) (delta : stage) : Prop :=
  forall Delta A' r r' a t b T B, gcom_prem l A rho delta Delta A' r r' a t b T B ->
  gl_one l A rho (dscons (dsubst delta r') delta) Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
    (ceval (com A r r' a T B) rho delta).

(** * Valid lines *)

(** A closure equal to itself at every renaming and stage of its environment. *)
Definition kvalid (l : nat) (A : ty) (rho : cenv) (delta : stage) : Prop :=
  forall xi sigma, cteq l A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta).

(** At equal environments and stages. *)
Lemma kvalid_eenv l A rho delta rho' delta' : cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  kvalid l A rho delta -> kvalid l A rho' delta'.
Proof.
  intros G G' Q S W xi sigma.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by reg.
  assert (G2 : cereg (cenv_ren xi (cenv_shift sigma rho'))) by reg.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G2 G2 (ceenv_ren _ _ _ (ceenv_shift _ _ _ Q)) (dcomp_seq _ _ _ _ (seq_refl _) S)
    (ceenv_ren _ _ _ (ceenv_shift _ _ _ Q)) (dcomp_seq _ _ _ _ (seq_refl _) S) (W xi sigma)).
Qed.

(** A line valid at its closure, given the line at each point of each later renaming and stage. *)
Lemma kvalid_of_lines l A E D : cereg E ->
  (forall xi s sigma x, cteq l A (cenv_shift sigma (cenv_ren xi (cenv_shift s E))) (dscons x (dcomp sigma (dcomp s D)))
     A (cenv_shift sigma (cenv_ren xi (cenv_shift s E))) (dscons x (dcomp sigma (dcomp s D)))) ->
  kvalid l A (cenv_shift dshift E) (dup D).
Proof.
  intros GE H xi sigma.
  pose proof (H xi (dcomp sigma dshift) dvar (sigma 0)) as C.
  assert (G1 : cereg (cenv_shift dvar (cenv_ren xi (cenv_shift (dcomp sigma dshift) E)))) by reg.
  assert (G2 : cereg (cenv_ren xi (cenv_shift sigma (cenv_shift dshift E)))) by reg.
  assert (G3 : cereg (cenv_ren xi (cenv_shift (dcomp sigma dshift) E))) by reg.
  pose proof (ceenv_trans _ _ _ (ceenv_shift_dvar _ G3) (ceenv_ren xi _ _ (ceenv_sym _ _ (ceenv_shift_comp sigma dshift E GE))))
    as Q.
  assert (S : seq (dscons (sigma 0) (dcomp dvar (dcomp (dcomp sigma dshift) D))) (dcomp sigma (dup D))).
  { intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn; rewrite dsubst_id, dsubst_comp; reflexivity. }
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G2 G2 Q S Q S C).
Qed.

(** The predicate at a valid line. *)
Definition gkanv (l : nat) (A : ty) (rho : cenv) (delta : stage) : Prop :=
  kvalid l A (cenv_shift dshift rho) (dup delta) -> gkan l A rho delta.

(** * A composition along an equality of lines *)

Definition kan_ok_conv := LibCubical.KanConv.kan_ok_conv dim cof ty tm cshift cshift_ctx
  ty_dsubst1 tm_dsubst1 dshift_ctx wf_ty has_ty ty_eq tm_eq kan_ok eq_refl
  (fun _ _ _ _ _ _ _ _ => eq_refl) T_conv E_conv ty_eq_wf_ty
  (fun a _ _ _ H => proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ H _ (cof_le_tl [] a))
  ty_eq_dsubst1.

Lemma kan_ok_com_eq Delta A A2 r r' a t b :
  kan_ok [] Delta A r r' a t b -> ty_eq [] (dshift_ctx Delta) A A2 ->
  tm_eq [] Delta (com A r r' a t b) (com A2 r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros HK Q; pose proof HK as (_ & Ht & Hb & _).
  assert (Hy : forall y, entails [y] y) by (intros y; apply Entailment.E_hyp; now left).
  exact (E_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ (has_ty_kan _ _ _ _ _ _ _ _ HK) Q (Entailment.E_refl _ _) (Entailment.E_refl _ _) (Hy _) (Hy _)
    (Typing.E_refl _ _ _ _ Ht) (Typing.E_refl _ _ _ _ Hb)).
Qed.

(** * The line at its generic and target stages *)

Lemma gty_one_end l A rho delta Delta A' x : cereg rho ->
  gty_one l A (cenv_shift dvar rho) (dscons x (dcomp dvar delta)) (dctx dvar Delta) (ty_dsubst (dscons x dvar) A') ->
  gty_one l A rho (dscons x delta) Delta (ty_dsubst1 x A').
Proof.
  intros G (P & E & D & Hp); rewrite dctx_id in Hp; exists P, E; split; [| exact Hp].
  refine (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) _ D).
  intros [| i]; [reflexivity | exact (dcomp_id_l delta i)].
Qed.

(** * A line at a closed type *)

(** A line whose glued instances equal the closed type [C]: its generic instance
    does, and the composition's premises hold along [C]. *)
Lemma gcom_line_closed l C rho delta Delta A' r r' a t b T B :
  (forall rho0 delta0 Gamma X, wf_ctx [] Gamma -> gty_one l C rho0 delta0 Gamma X -> ty_eq [] Gamma X C) ->
  gcom_prem l C rho delta Delta A' r r' a t b T B ->
  wf_ctx [] Delta /\ ty_eq [] (dshift_ctx Delta) A' C /\
  kan_ok [] Delta C (dsubst delta r) (dsubst delta r') (csubst delta a) t b.
Proof.
  intros HC [HL HK _ _ _ _ _ _].
  pose proof HK as (_ & _ & Hb0 & _).
  pose proof (has_ty_wf_ctx _ _ _ _ Hb0) as HD.
  pose proof (proj1 judg_dsubst _ _ HD dshift) as HDs; cbn [map] in HDs.
  pose proof (HC _ _ _ _ HDs (HL dshift (dvar 0))) as Q.
  rewrite ty_dsubst_dscons_shift in Q.
  exact (conj HD (conj Q (kan_ok_conv _ _ _ _ _ _ _ _ HK Q))).
Qed.

(** * [bool] *)

Lemma gty_one_tyof_bool l rho delta Gamma T : gty_one l TBool rho delta Gamma T -> tyof TBool rho delta Gamma T.
Proof. intros (P & E & D & Hp); exact (proj1 (proj1 (glu_bool_inv _ _ _ _ _ _ D) _ _) Hp). Qed.

Lemma gl_one_bool l rho delta Gamma T u c : gl_one l TBool rho delta Gamma T u c -> gnf Gamma TBool u c.
Proof. intros (P & E & D & He); exact (proj2 (proj1 (proj2 (glu_bool_inv _ _ _ _ _ _ D) _ _ _ _) He)). Qed.

Lemma tyof_eq_bool rho delta Gamma T : wf_ctx [] Gamma -> tyof TBool rho delta Gamma T -> ty_eq [] Gamma T TBool.
Proof.
  intros HD (N & ([| m] & Hm) & HN & _); cbn in Hm; try discriminate.
  injection Hm as <-; exact (nfty_of_unique _ _ _ _ HN (nt_bool _ HD)).
Qed.

Theorem gkan_bool l rho delta : cereg rho -> gkan l TBool rho delta.
Proof.
  intros G Delta A' r r' a t b T B H.
  destruct (gcom_line_closed l TBool _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ _ HW Hg => tyof_eq_bool _ _ _ _ HW (gty_one_tyof_bool _ _ _ _ _ Hg)) H) as (HD & Q & HK').
  destruct H as [HL HK Ht _ Hb _ _ _].
  pose proof (gty_one_tyof_bool _ _ _ _ _ (gty_one_end _ _ _ _ _ _ (dsubst delta r') G (HL dvar _))) as Ty.
  pose proof (creg_eval (com TBool r r' a T B) _ delta G) as Rc.
  eexists; eexists; split; [apply glu_bool; [apply gty_same_refl | apply gtm_same_refl] |].
  split; [exact (conj Rc (conj (has_ty_kan _ _ _ _ _ _ _ _ HK) Ty)) |].
  assert (Hb' : forall sigma, gnf (dctx sigma Delta) TBool (tm_dsubst sigma b) (comp_shift sigma (ceval B rho delta))).
  { intros sigma; exact (gl_one_bool _ _ _ _ _ _ _ (Hb sigma)). }
  pose proof (gnf_com Delta r r' a T B rho delta t b G HK' (fun sigma x Hs => gl_one_bool _ _ _ _ _ _ _ (Ht sigma x Hs)) Hb' dvar) as Gc.
  rewrite dctx_id, tm_dsubst_id in Gc.
  refine (gnf_tm_eq _ _ _ _ _ (gnf_ext _ _ _ _ _ (comp_eq_shift_dvar _ Rc) Gc) _).
  - exact (W_bool _ _ HD).
  - exact (kan_ok_com_eq _ _ _ _ _ _ _ _ HK' (TE_sym _ _ _ _ Q)).
Qed.

(** * The circle *)

Lemma gty_one_tyof_s1 l rho delta Gamma T : gty_one l TS1 rho delta Gamma T -> tyof TS1 rho delta Gamma T.
Proof. intros (P & E & D & Hp); exact (proj1 (proj1 (glu_s1_inv _ _ _ _ _ _ D) _ _) Hp). Qed.

Lemma gl_one_s1 l rho delta Gamma T u c : gl_one l TS1 rho delta Gamma T u c -> gs1 Gamma u c.
Proof. intros (P & E & D & He); exact (proj2 (proj1 (proj2 (glu_s1_inv _ _ _ _ _ _ D) _ _ _ _) He)). Qed.

Lemma tyof_eq_s1 rho delta Gamma T : wf_ctx [] Gamma -> tyof TS1 rho delta Gamma T -> ty_eq [] Gamma T TS1.
Proof.
  intros HD (N & ([| m] & Hm) & HN & _); cbn in Hm; try discriminate.
  injection Hm as <-; exact (nfty_of_unique _ _ _ _ HN (nt_s1 _ HD)).
Qed.

Theorem gkan_s1 l rho delta : cereg rho -> gkan l TS1 rho delta.
Proof.
  intros G Delta A' r r' a t b T B H.
  destruct (gcom_line_closed l TS1 _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ _ HW Hg => tyof_eq_s1 _ _ _ _ HW (gty_one_tyof_s1 _ _ _ _ _ Hg)) H) as (HD & Q & HK').
  destruct H as [HL HK Ht _ Hb _ _ _].
  pose proof (gty_one_tyof_s1 _ _ _ _ _ (gty_one_end _ _ _ _ _ _ (dsubst delta r') G (HL dvar _))) as Ty.
  pose proof (creg_eval (com TS1 r r' a T B) _ delta G) as Rc.
  eexists; eexists; split; [apply glu_s1; [apply gty_same_refl | apply gtm_same_refl] |].
  split; [exact (conj Rc (conj (has_ty_kan _ _ _ _ _ _ _ _ HK) Ty)) |].
  assert (Hb' : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (ceval B rho delta))).
  { intros sigma; exact (gl_one_s1 _ _ _ _ _ _ _ (Hb sigma)). }
  pose proof (gs1_com Delta r r' a T B rho delta t b G HK' (fun sigma x Hs => gl_one_s1 _ _ _ _ _ _ _ (Ht sigma x Hs)) Hb' dvar) as Gc.
  rewrite dctx_id, tm_dsubst_id in Gc.
  refine (gs1_tm_eq _ _ _ _ (gs1_ext _ _ _ Gc _ (comp_eq_shift_dvar _ Rc)) _).
  exact (kan_ok_com_eq _ _ _ _ _ _ _ _ HK' (TE_sym _ _ _ _ Q)).
Qed.

(** * Examples *)

(** Compositions at [bool] are related under an environment out of fuel. *)
Example gkan_bool_bot l : gkan l TBool (fun _ _ _ => RBot) dvar.
Proof.
  apply gkan_bool; intros k; split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
Qed.
