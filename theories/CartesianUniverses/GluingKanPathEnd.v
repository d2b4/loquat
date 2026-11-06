(** A point of the composition under [com_path]'s [Λx] in C4's gluing family (Gluing.v):
    the cofibration there, the tube's typing, the instance's tube as the path's tube
    applied or as an endpoint ([gt_left], [gt_end]), the model's relations of the tube's
    value there ([gt_left_val], [gt_end_val]), and the endpoint glued at the line
    ([gt_end_gl]): the line's clause glues it under a name of its own, and a filler of the
    line equates that name with the instance's ([E_papp0], [E_papp1]). Part of (n4e4e2) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingComAtPath.v (CartesianCircle), whose
    [glued_com_path_tube_at] reads the tube so at a line's shape. Departure: a clause's
    endpoints are not named by the line's type, so a filler relates them.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingKanPathLine GluingKanPathTie.
From Loquat.CartesianUniverses Require Import FillTyping KanTyping NbePathEnds NbeSemComplete NbeSemPath NbeSplit TypingInversion.
Import ListNotations.

Section Point.
Variables (l : nat) (A1 : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TPath A1 a0 a1) rho delta Delta A' r r' a t b T B).
Variables (L : ty) (c0 c1 : tm) (PA : stage -> dim -> gtype) (EA : stage -> dim -> gterm).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dup delta).
Local Notation X := (ty_dsubst dswap A1).
Local Notation Lx := (ty_dsubst dswap L).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).
Local Notation Sq s := (dcomp s dshift).
Local Notation Ex s := (cenv_shift s Eg).
Local Notation Sx s x := (dscons x (dcomp s Dg)).
Local Notation Gs s := (dctx s (dshift_ctx Delta)).
Local Notation Ts s x := (ty_dsubst (dscons x s) Lx).
Local Notation tube_i := (com_path_tube c0 c1 (csubst delta a) t).
Local Notation tube_c := (com_path_tube a0 a1 a T).

Hypotheses (DA : forall s y, glu l A1 (cenv_shift s Eg) (dscons y (dcomp s Dg)) (PA s y) (EA s y))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TPath L c0 c1))
  (Hp : gpath_parts a0 a1 Eg Dg PA EA (dshift_ctx Delta) L c0 c1).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let GE : cereg Eg := cereg_shift dshift _ G.
Let GX s : cereg (Ex s) := cereg_shift s _ GE.

Lemma gt_ins s x u : tm_dsubst (dscons x s) (tm_dsubst dins1 u) = tm_dsubst (dscons x (Sq s)) u.
Proof. rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| i]; reflexivity. Qed.

Lemma gt_eval s x u : comp_eq (ceval u (Es (Sq s)) (dscons x (dscons (s 0) (dcomp (Sq s) delta)))) (ceval u (Ex s) (Sx s x)).
Proof. apply comp_eq_eval; [exact (ceenv_sym _ _ (gx_env rho G s)) | exact (seq_sym _ _ (gx_stage delta s x))]. Qed.

(** The cofibration of the composition, at a stage. *)
Lemma gt_sat s : Semantics.sat (dcomp s Dg) (com_path_cof a) ->
  Semantics.sat (dcomp (Sq s) delta) a \/ exists bb, s 0 = dend bb.
Proof.
  unfold com_path_cof; cbn [Semantics.sat]; intros [Ha | [H0 | H1]].
  - left; exact (proj1 (InstanceLaws.sat_line_stage s dshift (dvar 0) delta a) Ha).
  - right; exists false; exact H0.
  - right; exists true; exact H1.
Qed.

Lemma gt_typed s x : Semantics.sat (dcomp s Dg) (com_path_cof a) ->
  has_ty [] (Gs s) (tm_dsubst (dscons x s) tube_i) (Ts s x).
Proof.
  intros Hs.
  destruct (gx_kan l A1 a0 a1 rho delta Delta A' r r' a t b T B H L c0 c1 QL) as (_ & Ht & _).
  pose proof (has_ty_inst _ _ _ _ (dscons x s) Ht) as P.
  rewrite dctx_dscons_dshift in P; apply P.
  intros c [<- | []].
  apply InstanceLaws.sat_entails_nil, (proj2 (Semantics.sat_cshift _ _)), (proj2 (Semantics.sat_csubst _ _ _)); exact Hs.
Qed.

(** The tube, where the cofibration holds. *)
Lemma gt_left s x : Semantics.sat (dcomp s Dg) (com_path_cof a) -> Semantics.sat (dcomp (Sq s) delta) a ->
  tm_eq [] (Gs s) (papp (tm_dsubst (dscons x (Sq s)) t) (s 0)) (tm_dsubst (dscons x s) tube_i) (Ts s x).
Proof.
  intros Hs Ha; pose proof (gt_typed s x Hs) as Ht0.
  assert (He : entails [] (csubst (dscons x s) (cshift (cshift (csubst delta a))))).
  { apply InstanceLaws.sat_entails_nil, (proj2 (Semantics.sat_cshift _ _)), (proj2 (Semantics.sat_cshift _ _)),
      (proj2 (Semantics.sat_csubst _ _ _)); exact Ha. }
  unfold com_path_tube in Ht0 |- *; cbn [tm_dsubst] in Ht0 |- *; rewrite !gt_ins in Ht0 |- *.
  exact (E_sym _ _ _ _ _ (E_split_l _ _ _ _ _ _ _ Ht0 He)).
Qed.

(** The tube, where the line's dimension is an endpoint. *)
Lemma gt_end s x bb : Semantics.sat (dcomp s Dg) (com_path_cof a) -> s 0 = dend bb ->
  tm_eq [] (Gs s) (tm_dsubst (dscons x (Sq s)) (tend bb c0 c1)) (tm_dsubst (dscons x s) tube_i) (Ts s x).
Proof.
  intros Hs Hb; pose proof (gt_typed s x Hs) as Ht0.
  unfold com_path_tube in Ht0 |- *; cbn [tm_dsubst] in Ht0 |- *; rewrite !gt_ins in Ht0 |- *.
  cbn [dsubst dscons csubst] in Ht0 |- *; rewrite Hb in Ht0 |- *.
  destruct (split_inv _ _ _ _ _ _ _ Ht0) as (_ & _ & Hv & _).
  apply E_sym; destruct bb; cbn [dend tend].
  - assert (Hd : entails [] (ceq d1 d1)) by apply Entailment.E_refl.
    assert (Hor : entails [] (cor (ceq d1 d0) (ceq d1 d1))) by (apply Entailment.E_or_r, Hd).
    pose proof (gt_cut _ _ _ _ Hv Hor) as Hv'.
    exact (E_trans _ _ _ _ _ _ (E_split_r _ _ _ _ _ _ _ Ht0 Hor) (E_split_r _ _ _ _ _ _ _ Hv' Hd)).
  - assert (Hd : entails [] (ceq d0 d0)) by apply Entailment.E_refl.
    assert (Hor : entails [] (cor (ceq d0 d0) (ceq d0 d1))) by (apply Entailment.E_or_l, Hd).
    pose proof (gt_cut _ _ _ _ Hv Hor) as Hv'.
    exact (E_trans _ _ _ _ _ _ (E_split_r _ _ _ _ _ _ _ Ht0 Hor) (E_split_l _ _ _ _ _ _ _ Hv' Hd)).
Qed.

(** * The model's relations at a point *)

Lemma gt_left_val s x : Semantics.sat (dcomp (Sq s) delta) a ->
  cper X (Ex s) (Sx s x) (cpapp (ctube T rho delta (Sq s) x) (s 0)) (ceval tube_c (Ex s) (Sx s x)).
Proof.
  intros Ha.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & _ & Mt & _).
  pose proof (cper_path_at _ _ _ _ _ _ _ (s 0) (GS _) (Mt _ x Ha)) as P.
  pose proof (proj1 (gx_cper A1 rho delta G s x _ _) P) as P1.
  refine (cper_r_eq _ _ _ _ _ _ (GX s) (creg_eval _ _ _ (GX s)) (gt_eval s x _) _).
  refine (cper_r_ccof _ _ _ _ _ _ (GX s) (creg_eval _ _ _ (GS _)) (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ (GS _) _)) _).
  - apply InstanceLaws.sat_entails_nil, (proj2 (Semantics.sat_cshift _ _)), (proj2 (Semantics.sat_cshift _ _)); exact Ha.
  - exact (cper_r_papp_ins1 _ _ _ _ _ _ _ _ _ (GX s) (GS _) P1).
Qed.

Lemma gt_end_val s x bb : s 0 = dend bb ->
  cper X (Ex s) (Sx s x) (ceval (tend bb a0 a1) (Es (Sq s)) (Dp (Sq s) x)) (ceval tube_c (Ex s) (Sx s x)).
Proof.
  intros Hb.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & Ea & HL & _ & Mt & _).
  pose proof (proj1 (tube_end_both l A1 A1 a0 a1 a0 a1 a a T T rho rho delta G G Ea HL Mt bb (Sq s) x)) as P; cbv zeta in P.
  rewrite <- Hb in P.
  refine (cper_r_eq _ _ _ _ _ _ (GX s) (creg_eval _ _ _ (GX s)) (gt_eval s x _) _).
  exact (cper_eenv _ _ _ _ _ _ _ (GS _) (GX s) (ceenv_sym _ _ (gx_env rho G s)) (seq_sym _ _ (gx_stage delta s x))
    (cper_sym _ _ _ _ _ (GS _) P)).
Qed.

(** * An endpoint at a point of the line *)

Lemma gt_ty1 s x y : ty_dsubst1 y (ty_dsubst (dup (dscons x s)) L) = ty_dsubst (dscons y (dscons x s)) L.
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; [reflexivity |].
  exact (eq_trans (dsubst_dscons_shift _ _ _) (dsubst_id _)).
Qed.

Lemma gl_one_conv k Y E D Gamma Z Z' u u' c : cereg E -> gl_one k Y E D Gamma Z u c -> ty_eq [] Gamma Z Z' ->
  tm_eq [] Gamma u u' Z -> gl_one k Y E D Gamma Z' u' c.
Proof.
  intros GY (P & Q & Dg & He) EZ Eu.
  exact (ex_intro _ P (ex_intro _ Q (conj Dg (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ Dg GY He EZ Eu)))).
Qed.

(** The line's clause at a point glues its endpoint under a name of its own; a filler
    of the line equates that name with the instance's. *)
Lemma gt_end_gl s x bb : s 0 = dend bb ->
  gl_one l X (Ex s) (Sx s x) (Gs s) (Ts s x) (tm_dsubst (dscons x (Sq s)) (tend bb c0 c1)) (ceval tube_c (Ex s) (Sx s x)).
Proof.
  intros Hb.
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H (Sq s) x) as (P & Q0 & D0 & Hp0).
  rewrite (gx_ctx0 Delta s) in Hp0.
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D0) as (PA' & EA' & DA' & SP & _).
  destruct (proj1 (SP _ _) Hp0) as (_ & T1 & t0 & t1 & Q1 & _ & H0 & H1).
  assert (He : EA' dvar (dend bb) (Gs s) (ty_dsubst1 (dend bb) T1) (tend bb t0 t1)
      (ceval (tend bb a0 a1) (Es (Sq s)) (Dp (Sq s) x))) by (destruct bb; assumption).
  assert (Gd0 : cereg (cenv_shift dvar (Es (Sq s)))) by apply cereg_shift, GS.
  destruct (gy_line l A1 a0 a1 rho delta Delta G L c0 c1 PA EA DA Hp s x) as (P2 & E2 & D2 & Hp2).
  pose proof (glu_tyof _ _ _ _ _ _ _ D2 (GS _) _ _ Hp2) as Ty2; rewrite Hb in Ty2.
  pose proof (glu_tm_tyof _ _ _ _ _ _ _ (DA' dvar (dend bb)) Gd0 _ _ _ _ He) as Ty1.
  pose proof (tyof_unique _ _ _ _ _ _ _ _ (GS _) (ceenv_shift_dvar _ (GS _)) (dscons_seq _ _ _ (dcomp_id_l _)) Ty2 Ty1) as EY.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as F.
  pose proof (has_ty_dsubst (dscons x (Sq s)) _ _ _ F) as Hw; rewrite (gx_ctx Delta s x) in Hw.
  pose proof (ty_eq_dsubst (dscons x (Sq s)) _ _ _ QL) as Q2; rewrite (gx_ctx Delta s x) in Q2; cbn [ty_dsubst] in Q2.
  pose proof (papp_tend _ _ _ _ _ _ bb Hw Q1) as e1.
  pose proof (papp_tend _ _ _ _ _ _ bb Hw Q2) as e2.
  assert (Ety : ty_dsubst1 (dend bb) (ty_dsubst (dup (dscons x (Sq s))) L) = Ts s x) by (rewrite gt_ty1, gx_ty, Hb; reflexivity).
  rewrite Ety in e2.
  assert (Et : tm_eq [] (Gs s) (tend bb t0 t1) (tm_dsubst (dscons x (Sq s)) (tend bb c0 c1)) (ty_dsubst1 (dend bb) T1)).
  { refine (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ e1) (E_conv _ _ _ _ _ _ _ EY)); destruct bb; cbn [tend] in e2 |- *; exact e2. }
  pose proof (gx_cteq l A1 a0 a1 rho delta Delta A' r r' a t b T B G H s x) as C; rewrite Hb in C.
  refine (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ Gd0 (GX s)
    (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS _) (GX s) Gd0 (GX s) (ceenv_sym _ _ (ceenv_shift_dvar _ (GS _)))
       (seq_sym _ _ (dscons_seq _ _ _ (dcomp_id_l _))) (ceenv_refl _) (seq_refl _) C) (gt_end_val s x bb Hb) _).
  exact (ex_intro _ _ (ex_intro _ _ (conj (DA' dvar (dend bb))
    (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ (DA' dvar (dend bb)) Gd0 He (TE_sym _ _ _ _ EY) Et)))).
Qed.

(** * An endpoint's tie *)

Lemma gt_end_tie0 bb : gtie (dshift_ctx Delta) (ty_dsubst1 (dend bb) L) (tend bb c0 c1) (ceval (tend bb a0 a1) Eg Dg).
Proof.
  pose proof (gty_rel_conv _ _ _ _ _ _ GE QL (gp_rel _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Hr.
  intros tau xi Theta Hxi HT.
  destruct (Hr tau xi Theta Hxi HT) as (k & C); cbn [ty_dsubst ty_ren] in C.
  pose proof (cereg_cenv_ctx Theta (fun n => n)) as GT.
  assert (Gr : cereg (cenv_ren xi (cenv_shift tau Eg))) by (apply cereg_ren, cereg_shift, GE).
  pose proof (cteq_path_end bb _ _ _ _ _ _ _ _ _ _ _ GT Gr C) as P.
  refine (cper_r_eq _ _ _ _ _ _ GT (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ GE)))
    (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ GE)) _).
  rewrite ty_dsubst_dsubst1, ty_ren_dsubst1.
  assert (Hd : dsubst tau (dend bb) = dend bb) by (destruct bb; reflexivity); rewrite Hd.
  apply (proj2 (cper_ty_dsubst _ _ _ _ _ _ GT)).
  refine (cper_eenv _ _ _ _ _ _ _ GT GT (ceenv_refl _) (seq_sym _ _ (dcomp_id_l _)) _).
  destruct bb; exact P.
Qed.

Lemma gt_end_tie s x bb : s 0 = dend bb ->
  gtie (Gs s) (Ts s x) (tm_dsubst (dscons x (Sq s)) (tend bb c0 c1)) (ceval (tm_dsubst dins1 (tend bb a0 a1)) (Ex s) (Sx s x)).
Proof.
  intros Hb.
  pose proof (gtie_dsubst (dscons x (Sq s)) _ _ _ _ (creg_eval _ _ _ GE) (gt_end_tie0 bb)) as P.
  rewrite (gx_ctx Delta s x) in P.
  assert (Ety : ty_dsubst (dscons x (Sq s)) (ty_dsubst1 (dend bb) L) = Ts s x).
  { rewrite gx_ty, Hb; unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; [destruct bb; reflexivity | reflexivity]. }
  rewrite Ety in P.
  refine (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (GX s)) (gt_eval s x _) (gtie_ins1 _ _ _ _ _ _ _ _ (GS _) _)).
  refine (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (GS _)) _ P).
  refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE) _).
  apply comp_eq_eval; [exact (gx_point_env rho G s x) |].
  intros [| i]; [reflexivity | exact (dsubst_dscons_shift _ _ _)].
Qed.

End Point.
