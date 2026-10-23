(** The composition in [B] of the [unglue]s of a tube and base along
    two Glue lines in C2's completeness model, and the tube of the
    incoherent composition: given the premises of [ckan_at] at the two
    lines, the lines of [B] equal, the cofibrations agreeing along the
    line and the equivalences related where they hold, and [B] Kan at
    the stage, the two compositions [b'] are related, equal to the tube's
    [unglue] at [r'] where [β] holds and to the base's where [r = r'];
    and the tubes [g] of the incoherent compositions, where
    [β ∨ r = r'] holds, are related, with their [unglue]s related and
    equal to [b'].

    Source: Written here, following C2's OpenWeakGlue.v
    ([ocomp_icom_glue]), for the definitions of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 ([icom], p. 449).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeKanIcomPrem, CartesianGlue.NbeSplit,
    CartesianGlue.NbeSubst, CartesianGlue.NbePerShiftGlue, CartesianGlue.NbeGlueEval,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import InstanceLaws.
From Loquat.CartesianGlue Require Export NbeKanIcomPrem.
From Loquat.CartesianGlue Require Import NbeSplit NbeSubst NbePerShiftGlue NbeGlueEval.
Import ListNotations.

(** * The [unglue]s of the base and the tube *)

Section Ung.

Variables (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm) (r r1 r' r1' : dim)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b').

(** At each point of the line, related elements have related
    [unglue]s. *)
Lemma ic_cung x u u' : cper (TGlue a T f B) rho (dscons x delta) u u' ->
  cper B rho (dscons x delta) (cung a f rho (dscons x delta) u) (cung a' f' rho' (dscons x delta) u').
Proof.
  intros P; destruct H as ((_ & _ & _ & HA & _) & _ & Da & HE).
  refine (cper_cung_rel _ _ _ _ _ _ _ _ _ _ _ _ _ G G' (cteq_line_dvar _ _ _ _ _ _ G G' (HA dvar x))
    _ _ P).
  - rewrite <- !(csubst_line_dvar _ x delta); apply Da.
  - intros Hd; apply cper_line_dvar; [exact G | exact G' |].
    apply HE; rewrite csubst_line_dvar; exact Hd.
Qed.

(** The [unglue]s of the bases are related at [r]. *)
Lemma icb_base : cper B rho (dscons (dsubst delta r) delta)
  (ceval (unglue (csubst1 r a) (tm_dsubst1 r f) b) rho delta)
  (ceval (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b') rho' delta).
Proof.
  pose proof H as ((Er & _ & _ & _ & Hb & _) & _).
  apply cper_l_unglue1; [exact G | exact G |]; apply cper_r_unglue1; [exact G | exact G' |].
  rewrite <- Er; exact (ic_cung _ _ _ Hb).
Qed.

End Ung.

Section Com.

Variables (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm) (r r1 r' r1' : dim)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (KB : ckan_at B B' rho rho' delta).

(** The [unglue]s of the tube at [r] are the base's. *)
Lemma icb_tube_base sigma : Semantics.sat (dcomp sigma delta) c ->
  cper B (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (ctube (unglue a f t) rho delta sigma (dsubst (dcomp sigma delta) r))
    (comp_shift sigma (ceval (unglue (csubst1 r a) (tm_dsubst1 r f) b) rho delta)).
Proof.
  intros Hs; pose proof H as ((_ & _ & _ & HA & _ & _ & Htb) & HB & _).
  pose proof (ic_hyps_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' H) as Hs'.
  pose proof (cereg_shift sigma _ G) as GS; pose proof (cereg_shift sigma _ G') as GS'.
  pose proof Hs' as ((Er & _ & _ & _ & Hb & _) & _).
  set (y := dsubst (dcomp sigma delta) r) in *.
  (* the tube at [r] related to the right base *)
  assert (P : cper (TGlue a T f B) (cenv_shift sigma rho) (dscons y (dcomp sigma delta))
                (ctube t rho delta sigma y) (ceval b' (cenv_shift sigma rho') (dcomp sigma delta))).
  { refine (cper_trans _ _ _ _ _ _ _ _ _ (HA sigma y) (Htb sigma Hs) _).
    exact (cper_l_eq _ _ _ _ _ _ GS (creg_shift _ _ (creg_eval _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G)) Hb). }
  pose proof (ic_cung _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GS GS' Hs' _ _ _ P) as X.
  apply (cper_l_ccof _ _ _ _ _ _ GS (creg_eval _ _ _ GS) (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ GS)))
    in X.
  assert (X' : cper B (cenv_shift sigma rho) (dscons y (dcomp sigma delta))
                 (ctube (unglue a f t) rho delta sigma y)
                 (ceval (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b') (cenv_shift sigma rho')
                    (dcomp sigma delta)))
    by (apply cper_r_unglue1; [exact GS | exact GS' |]; rewrite <- Er; exact X).
  pose proof (icb_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GS GS' Hs') as Y.
  refine (cper_r_eq _ _ _ _ _ _ GS (creg_shift _ _ (creg_eval _ _ _ G))
    (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G)) _).
  exact (cper_trans _ _ _ _ _ _ _ _ _ (HB sigma y) X' (cper_sym _ _ _ _ _ _ _ _ (HB sigma y) Y)).
Qed.

(** The composition [b'] in [B] of the [unglue]s of the tube and base:
    related, equal where [β] holds to the other tube's [unglue] at
    [r'], and where [r = r'] to the other base's [unglue]. *)
Theorem icb_com :
  cper B rho (dscons (dsubst delta r') delta)
    (ceval (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) rho delta)
    (ceval (com B' r1 r1' c' (unglue a' f' t') (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b'))
       rho' delta) /\
  (Semantics.sat delta c -> cper B rho (dscons (dsubst delta r') delta)
     (ceval (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) rho delta)
     (ceval (unglue a' f' t') rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper B rho (dscons (dsubst delta r') delta)
     (ceval (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) rho delta)
     (ceval (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b') rho' delta)).
Proof.
  pose proof H as ((Er & Er' & Ec & HA & _ & Ht & _) & HB & Da & HE).
  exact (KB r r1 r' r1' c c' _ _ _ _ Er Er' Ec HB
    (icb_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H)
    (cper_unglue_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' HA Da HE Ht) icb_tube_base).
Qed.

End Com.

(** * The tube of the incoherent composition *)

Section Tube.

Variables (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm) (r r1 r' r1' : dim)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b').

Let g := tsplit c (tm_dsubst1 r' t) (ceq r r') b.
Let g' := tsplit c' (tm_dsubst1 r1' t') (ceq r1 r1') b'.

(** The line at the identity. *)
Lemma ict_line x : cteq (TGlue a T f B) rho (dscons x delta) (TGlue a' T' f' B') rho' (dscons x delta).
Proof. pose proof H as ((_ & _ & _ & HA & _) & _); exact (cteq_line_dvar _ _ _ _ _ _ G G' (HA dvar x)). Qed.

Lemma ict_line1 : cteq (ty_dsubst1 r' (TGlue a T f B)) rho delta (ty_dsubst1 r' (TGlue a T f B)) rho delta.
Proof. apply cteq_ty1; [exact G | exact G | exact (cteq_refl _ _ _ _ _ _ (ict_line _))]. Qed.

(** Where [β] holds, the two tubes at [r']. *)
Lemma ict_tube_end : Semantics.sat delta c ->
  cper (TGlue a T f B) rho (dscons (dsubst delta r') delta)
    (ceval t rho (dscons (dsubst delta r') delta)) (ceval t' rho' (dscons (dsubst delta r') delta)).
Proof.
  intros Hc; pose proof H as ((_ & _ & _ & _ & _ & Ht & _) & _).
  apply cper_line_dvar; [exact G | exact G' |]; apply Ht.
  apply (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), Hc.
Qed.

(** The bases at each later stage, read at [r]. *)
Lemma ict_base_shift sigma :
  cper (TGlue a T f B) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (comp_shift sigma (ceval b rho delta)) (comp_shift sigma (ceval b' rho' delta)).
Proof.
  pose proof H as ((_ & _ & _ & _ & Hb & _) & _).
  exact (proj1 (cper_ext_iff _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G) (ceenv_refl _)
    (seq_shift_cons _ _ _)) (cper_shift _ _ _ _ _ sigma G Hb)).
Qed.

(** Where [β] holds at a later stage and [r = r'], the tube at [r] is
    the other base. *)
Lemma ict_end_base sigma : Semantics.sat (dcomp sigma delta) c ->
  cper (TGlue a T f B) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
    (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma (ceval b' rho' delta)).
Proof.
  intros Hs; pose proof H as ((_ & _ & _ & HA & _ & _ & Htb) & _).
  exact (cper_trans _ _ _ _ _ _ _ _ _ (HA _ _) (Htb sigma Hs) (ict_base_shift sigma)).
Qed.

(** Where [r = r'], each tube is the other base. *)
Lemma ict_base : dsubst delta r = dsubst delta r' ->
  cper (ty_dsubst1 r' (TGlue a T f B)) rho delta (ceval g rho delta) (ceval b' rho' delta).
Proof.
  intros Hr; pose proof H as ((_ & _ & _ & _ & Hb & _) & _).
  assert (Hrs : forall sigma, dsubst (dcomp sigma delta) r' = dsubst (dcomp sigma delta) r)
    by (intros; rewrite !dsubst_dcomp, Hr; reflexivity).
  rewrite Hr in Hb; apply (cper_ty1 _ _ _ _ _ _ G) in Hb.
  refine (cper_split _ _ _ _ _ _ _ _ _ G G ict_line1 (cper_refl_r _ _ _ _ _ _ _ _ ict_line1 Hb) _ _).
  - intros sigma Hs; apply entails_nil_sat in Hs.
    refine (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G))
      (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G)) _).
    apply (cper_ty1 _ _ _ _ _ _ (cereg_shift _ _ G)).
    apply (cper_l_tm1 _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G)
      (creg_shift _ _ (creg_eval _ _ _ G'))).
    rewrite Hrs; exact (ict_end_base sigma Hs).
  - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G Hb).
Qed.

Lemma ict_base_r : dsubst delta r = dsubst delta r' ->
  cper (ty_dsubst1 r' (TGlue a T f B)) rho delta (ceval g' rho' delta) (ceval b' rho' delta).
Proof.
  intros Hr; pose proof H as ((Er & Er' & Ec & HA & Hb & Ht & _) & _).
  assert (Hrs : forall sigma, dsubst (dcomp sigma delta) r1' = dsubst (dcomp sigma delta) r)
    by (intros; rewrite !dsubst_dcomp, <- Er', Hr; reflexivity).
  assert (Hrs' : forall sigma, dsubst (dcomp sigma delta) r' = dsubst (dcomp sigma delta) r)
    by (intros; rewrite !dsubst_dcomp, Hr; reflexivity).
  rewrite Hr in Hb; apply (cper_ty1 _ _ _ _ _ _ G) in Hb.
  refine (cper_split _ _ _ _ _ _ _ _ _ G G' ict_line1 (cper_refl_r _ _ _ _ _ _ _ _ ict_line1 Hb) _ _).
  - intros sigma Hs; apply entails_nil_sat, Ec in Hs.
    refine (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_shift _ _ (creg_eval _ _ _ G'))
      (comp_eq_sym _ _ (comp_eq_eval_shift _ _ _ _ G')) _).
    apply (cper_ty1 _ _ _ _ _ _ (cereg_shift _ _ G)).
    apply (cper_l_tm1 _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G')
      (creg_shift _ _ (creg_eval _ _ _ G'))).
    rewrite Hrs, Hrs'.
    exact (cper_trans _ _ _ _ _ _ _ _ _ (HA _ _) (cper_sym _ _ _ _ _ _ _ _ (HA _ _) (Ht sigma _ Hs))
      (ict_end_base sigma Hs)).
  - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G (cper_refl_r _ _ _ _ _ _ _ _ ict_line1 Hb)).
Qed.

(** Where [β ∨ r = r'] holds, the two tubes are related. *)
Theorem ict_rel : Semantics.sat delta (cor c (ceq r r')) ->
  cper (ty_dsubst1 r' (TGlue a T f B)) rho delta (ceval g rho delta) (ceval g' rho' delta).
Proof.
  intros [Hc | Hr].
  - pose proof H as ((_ & Er' & Ec & _) & _).
    assert (Hc' : Semantics.sat delta c').
    { apply (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), Ec,
        (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), Hc. }
    refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G)
      (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ G (sat_entails_nil _ _ Hc))) _).
    refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
      (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ G' (sat_entails_nil _ _ Hc'))) _).
    apply (cper_ty1 _ _ _ _ _ _ G).
    apply (cper_l_tm1 _ _ _ _ _ _ _ _ G G (creg_eval _ _ _ G')).
    apply (cper_r_tm1 _ _ _ _ _ _ _ _ G G' (creg_eval _ _ _ G)).
    rewrite <- Er'; exact (ict_tube_end Hc).
  - exact (cper_trans _ _ _ _ _ _ _ _ _ ict_line1 (ict_base Hr)
      (cper_sym _ _ _ _ _ _ _ _ ict_line1 (ict_base_r Hr))).
Qed.

End Tube.

(** * The [unglue]s of the tube *)

Section TubeUng.

Variables (a a' c c' : cof) (T T' B B' : ty) (f f' t t' b b' : tm) (r r1 r' r1' : dim)
  (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (H : ic_hyps a T f B a' T' f' B' rho rho' delta r r1 r' r1' c c' t t' b b')
  (KB : ckan_at B B' rho rho' delta).

Let g := tsplit c (tm_dsubst1 r' t) (ceq r r') b.
Let g' := tsplit c' (tm_dsubst1 r1' t') (ceq r1 r1') b'.

(** Where [β ∨ r = r'] holds, the [unglue]s of the two tubes are
    related. *)
Theorem ict_unglue : Semantics.sat delta (cor c (ceq r r')) ->
  cper (ty_dsubst1 r' B) rho delta (ceval (unglue (csubst1 r' a) (tm_dsubst1 r' f) g) rho delta)
    (ceval (unglue (csubst1 r1' a') (tm_dsubst1 r1' f') g') rho' delta).
Proof.
  intros Hd; pose proof H as ((_ & Er' & _) & _).
  apply (cper_ty1 _ _ _ _ _ _ G), cper_l_unglue1; [exact G | exact G |].
  apply cper_r_unglue1; [exact G | exact G' |]; rewrite <- Er'.
  apply (ic_cung _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H).
  exact (proj1 (cper_ty1 _ _ _ _ _ _ G) (ict_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Hd)).
Qed.

(** Where [β ∨ r = r'] holds, the [unglue] of the tube is the
    composition [b'] in [B]. *)
Theorem ict_unglue_com : Semantics.sat delta (cor c (ceq r r')) ->
  cper (ty_dsubst1 r' B) rho delta (ceval (unglue (csubst1 r' a) (tm_dsubst1 r' f) g) rho delta)
    (ceval (com B r r' c (unglue a f t) (unglue (csubst1 r a) (tm_dsubst1 r f) b)) rho delta).
Proof.
  intros Hd; pose proof H as ((Er & Er' & _) & HB & _).
  destruct (icb_com _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H KB) as (_ & Q & R).
  pose proof (cteq_line_dvar _ _ _ _ _ _ G G' (HB dvar (dsubst delta r'))) as HB0.
  apply (cper_ty1 _ _ _ _ _ _ G), cper_l_unglue1; [exact G | exact G |].
  destruct Hd as [Hc | Hr].
  - (* where [β] holds, both are the other tube's [unglue] at [r'] *)
    refine (cper_trans _ _ _ _ _ _ _ _ _ HB0 _ (cper_sym _ _ _ _ _ _ _ _ HB0 (Q Hc))).
    refine (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
      (ccof_sym _ _ (ccof_eval_unglue _ _ _ _ _ G')) _).
    apply (ic_cung _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H).
    refine (cper_l_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G)
      (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ G (sat_entails_nil _ _ Hc))) _).
    apply (cper_l_tm1 _ _ _ _ _ _ _ _ G G (creg_eval _ _ _ G')).
    exact (ict_tube_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Hc).
  - (* where [r = r'], both are the other base's [unglue] *)
    refine (cper_trans _ _ _ _ _ _ _ _ _ HB0 _ (cper_sym _ _ _ _ _ _ _ _ HB0 (R Hr))).
    apply cper_r_unglue1; [exact G | exact G' |]; rewrite <- Er, Hr.
    apply (ic_cung _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H).
    exact (proj1 (cper_ty1 _ _ _ _ _ _ G) (ict_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H Hr)).
Qed.

End TubeUng.
