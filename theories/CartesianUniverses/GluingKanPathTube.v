(** The tube and the base of the composition under [com_path]'s [Λx] in C4's gluing family
    (Gluing.v), and its premises ([gpath_inner_prem]). Where the instance's cofibration
    holds, the tube is the path's tube applied; at an endpoint it is the endpoint
    (GluingKanPathEnd.v), whose tie comes from the line's relation to its closure
    ([gp_rel]). The rest of (n4e4e2) of C4's Norm (docs/plans/c4-norm.md), with
    GluingKanPathLine.v, GluingKanPathTie.v and GluingKanPathEnd.v.

    Source: Written here, following C3's GluingComAtPath.v (CartesianCircle), whose
    [glued_com_at_path] holds these premises. Departure: a normal form does not say which
    term a tube's end is related to, so each part has its tie to the closure beside its
    relation.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingKanPathEnd.
From Loquat.CartesianUniverses Require Import NbePathEnds NbeSemPath NbeSplit Presupposition.
Import ListNotations.

Section Tube.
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

(** * The ties *)

Lemma gt_papp_tie s x : Semantics.sat (dcomp (Sq s) delta) a ->
  gtie (Gs s) (Ts s x) (papp (tm_dsubst (dscons x (Sq s)) t) (s 0))
    (ceval (papp (tm_dsubst dins1 T) (dvar 1)) (Ex s) (Sx s x)).
Proof.
  intros Ha.
  pose proof (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H (Sq s) x Ha) as Tt; rewrite (gx_ctx0 Delta s) in Tt.
  pose proof (ty_eq_dsubst (dscons x (Sq s)) _ _ _ QL) as Q2; rewrite (gx_ctx Delta s x) in Q2; cbn [ty_dsubst] in Q2.
  pose proof (gtie_papp _ _ _ _ _ _ _ (s 0) Q2 (creg_eval _ _ _ (GS _)) Tt) as P.
  rewrite gt_ty1, <- gx_ty in P.
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (GX s)) (gt_eval rho delta G s x _) (gtie_papp_ins1 _ _ _ _ _ _ _ _ (GS _) P)).
Qed.

(** The tie to the path's tube applied, at a later stage where the cofibration holds. *)
Lemma gt_later_tie s x bb tau : s 0 = dend bb -> Semantics.sat (dcomp tau (Sx s x)) (cshift (cshift a)) ->
  gtie (dctx tau (Gs s)) (ty_dsubst tau (Ts s x)) (tm_dsubst tau (tm_dsubst (dscons x (Sq s)) (tend bb c0 c1)))
    (comp_shift tau (ceval (papp (tm_dsubst dins1 T) (dvar 1)) (Ex s) (Sx s x))).
Proof.
  intros Hb Hs.
  set (s2 := dcomp tau s); set (x2 := dsubst tau x).
  assert (Ha : Semantics.sat (dcomp (Sq s2) delta) a).
  { refine (proj1 (Semantics.sat_ext _ _ a _) (proj1 (Semantics.sat_cshift _ _) (proj1 (Semantics.sat_cshift _ _) Hs))).
    intros n; unfold dcomp; cbn; rewrite !dsubst_comp; apply dsubst_ext; intros; reflexivity. }
  assert (Hd : s2 0 = dend bb) by (unfold s2, dcomp; rewrite Hb; destruct bb; reflexivity).
  pose proof (gt_papp_tie s2 x2 Ha) as Pa; rewrite Hd in Pa.
  pose proof (gl_typed _ _ _ _ _ _ _ _ (gp_tube_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H (Sq s2) x2 Ha)) as Hw.
  rewrite (gx_ctx0 Delta s2) in Hw.
  pose proof (ty_eq_dsubst (dscons x2 (Sq s2)) _ _ _ QL) as Q2; rewrite (gx_ctx Delta s2 x2) in Q2; cbn [ty_dsubst] in Q2.
  pose proof (papp_tend _ _ _ _ _ _ bb Hw Q2) as e.
  assert (Ety : ty_dsubst1 (dend bb) (ty_dsubst (dup (dscons x2 (Sq s2))) L) = Ts s2 x2) by (rewrite gt_ty1, gx_ty, Hd; reflexivity).
  rewrite Ety in e.
  assert (Ew : tend bb (tm_dsubst (dscons x2 (Sq s2)) c0) (tm_dsubst (dscons x2 (Sq s2)) c1)
      = tm_dsubst (dscons x2 (Sq s2)) (tend bb c0 c1)) by (destruct bb; reflexivity).
  rewrite Ew in e.
  pose proof (gtie_conv _ _ _ _ _ _ (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ e)))) e Pa) as Pb.
  assert (E1 : dctx tau (Gs s) = Gs s2) by (apply dctx_comp).
  assert (E2 : ty_dsubst tau (Ts s x) = Ts s2 x2)
    by (rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; reflexivity).
  assert (E3 : tm_dsubst tau (tm_dsubst (dscons x (Sq s)) (tend bb c0 c1)) = tm_dsubst (dscons x2 (Sq s2)) (tend bb c0 c1))
    by (rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| i]; reflexivity).
  rewrite E1, E2, E3.
  refine (gtie_ext _ _ _ _ _ (creg_shift _ _ (creg_eval _ _ _ (GX s))) (comp_eq_sym _ _ (comp_eq_trans _ _ _
    (comp_eq_shift_eval _ _ _ _ (GX s)) _)) Pb).
  apply comp_eq_eval; [exact (ceenv_shift_comp _ _ _ GE) |].
  intros [| i]; [reflexivity | exact (eq_sym (dcomp_assoc _ _ _ i))].
Qed.

(** * The tube at a point *)

Lemma gt_rel s x : gty_rel (Gs s) (Ts s x) X (Ex s) (Sx s x).
Proof.
  pose proof (gty_rel_dsubst (dscons x s) _ _ _ _ _ (cereg_shift _ _ GE)
    (gx_rel l A1 a0 a1 rho delta Delta A' r r' a t b T B G H L c0 c1 QL)) as P.
  rewrite dctx_dscons_dshift in P.
  refine (gty_rel_eenv _ _ _ _ _ _ _ (cereg_shift _ _ (cereg_shift _ _ GE)) (GX s) _ _ P).
  - refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ GE) (ceenv_shift_seq _ _ _ GE _)); intros i; reflexivity.
  - intros [| i]; [reflexivity | exact (dsubst_dscons_shift _ _ _)].
Qed.

Theorem gt_tube s x : Semantics.sat (dcomp s Dg) (com_path_cof a) ->
  gl_one l X (Ex s) (Sx s x) (Gs s) (Ts s x) (tm_dsubst (dscons x s) tube_i) (ceval tube_c (Ex s) (Sx s x)) /\
  gtie (Gs s) (Ts s x) (tm_dsubst (dscons x s) tube_i) (ceval tube_c (Ex s) (Sx s x)).
Proof.
  intros Hs; pose proof (gt_typed l A1 a0 a1 rho delta Delta A' r r' a t b T B H L c0 c1 QL s x Hs) as Ht0.
  pose proof (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Ht0)) as Rf.
  destruct (Valuations.sat_dec (dcomp (Sq s) delta) a) as [Ha | Hn].
  - pose proof (gp_tube_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H (Sq s) x Ha) as Gu; rewrite (gx_ctx0 Delta s) in Gu.
    pose proof (gx_app l A1 a0 a1 rho delta Delta A' r r' a t b T B G H L c0 c1 PA EA DA Hp s x _ _ _
      (creg_eval _ _ _ (GS _)) Gu (gt_left_val l A1 a0 a1 rho delta Delta A' r r' a t b T B G H s x Ha)) as Gx.
    split.
    + exact (gl_one_conv _ _ _ _ _ _ _ _ _ _ (GX s) (gl_one_of_gl _ _ _ _ _ _ _ _ (GX s) (creg_eval _ _ _ (GX s)) Gx) Rf (gt_left l A1 a0 a1 rho delta Delta A' r r' a t b T B H L c0 c1 QL s x Hs Ha)).
    + refine (gtie_conv _ _ _ _ _ _ Rf (gt_left l A1 a0 a1 rho delta Delta A' r r' a t b T B H L c0 c1 QL s x Hs Ha) _).
      refine (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ (GX s)) (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ (GX s) _)) (gt_papp_tie s x Ha)).
      apply InstanceLaws.sat_entails_nil, (proj2 (Semantics.sat_cshift _ _)), (proj2 (Semantics.sat_cshift _ _)).
      exact (proj1 (Semantics.sat_ext _ _ a (fun n => eq_sym (gx_later delta s n))) Ha).
  - destruct (gt_sat delta a s Hs) as [Ha | (bb & Hb)]; [contradiction |].
    split.
    + exact (gl_one_conv _ _ _ _ _ _ _ _ _ _ (GX s) (gt_end_gl l A1 a0 a1 rho delta Delta A' r r' a t b T B G H L c0 c1 PA EA DA QL Hp s x bb Hb) Rf (gt_end l A1 a0 a1 rho delta Delta A' r r' a t b T B H L c0 c1 QL s x bb Hs Hb)).
    + refine (gtie_conv _ _ _ _ _ _ Rf (gt_end l A1 a0 a1 rho delta Delta A' r r' a t b T B H L c0 c1 QL s x bb Hs Hb) _).
      refine (gtie_tube_end bb _ _ _ _ _ _ _ _ _ _ (GX s) Hb (gt_rel s x) (gt_end_tie l A1 a0 a1 rho delta Delta A' r r' a t b T B G H L c0 c1 QL s x bb Hb) _).
      intros tau He.
      apply (gt_later_tie s x bb tau Hb).
      exact (proj1 (InstanceLaws.decide_csubst _ _) (decide_complete _ _ He)).
Qed.

(** * The base *)

Local Notation Q := (dsubst Dg (dshift_dim r)).

Lemma gt_base_val : cper X (Ex dvar) (Sx dvar Q) (cpapp (comp_shift (Sq dvar) (ceval B rho delta)) (dvar 0))
  (ceval (com_path_base B) Eg Dg).
Proof.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & Mb & _ & _).
  pose proof (cper_path_line _ _ _ _ _ _ _ (Sq dvar) (dvar 0) G Mb) as P.
  assert (Sb : seq (dscons (dvar 0) (dcomp (Sq dvar) (dscons (dsubst delta r) delta)))
      (dscons (dvar 0) (dscons Q (dcomp (Sq dvar) delta)))).
  { intros [| [| i]]; [reflexivity | | reflexivity].
    cbn [dscons]; rewrite (gx_dim delta r); unfold dcomp, dshift_dim; apply dsubst_ext; intros; reflexivity. }
  pose proof (proj1 (gx_cper A1 rho delta G dvar Q _ _) (cper_eenv _ _ _ _ _ _ _ (GS _) (GS _) (ceenv_refl _) Sb P)) as P1.
  refine (cper_r_eq _ _ _ _ _ _ (GX dvar) (creg_eval _ _ _ GE) _ (cper_r_base _ _ _ _ _ _ _ _ _ (GX dvar) G P1)).
  apply comp_eq_eval; [apply ceenv_shift_seq; [exact G | intros i; reflexivity] | intros [| i]; [reflexivity |]].
  unfold dcomp, dup; cbn [dscons]; apply dsubst_ext; intros; reflexivity.
Qed.

Theorem gt_base :
  gl l X Eg (dscons Q Dg) (dshift_ctx Delta) (ty_dsubst1 Q Lx) (com_path_base b) (ceval (com_path_base B) Eg Dg) /\
  gtie (dshift_ctx Delta) (ty_dsubst1 Q Lx) (com_path_base b) (ceval (com_path_base B) Eg Dg).
Proof.
  assert (RB : creg (ceval B rho delta)) by apply creg_eval, G.
  assert (EQ : dsubst (Sq dvar) (dsubst delta r) = Q).
  { rewrite (gx_dim delta r); unfold dshift_dim; apply dsubst_ext; intros; reflexivity. }
  split.
  - pose proof (gl_dsubst l (Sq dvar) _ _ _ _ _ _ _ G RB (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Gu.
    rewrite (gx_ctx0 Delta dvar) in Gu.
    assert (Ety : ty_dsubst (Sq dvar) (ty_dsubst1 (dsubst delta r) A') = ty_dsubst (dscons Q (Sq dvar)) A').
    { unfold ty_dsubst1; rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; [exact EQ | reflexivity]. }
    rewrite Ety in Gu.
    assert (Gu1 : gl l (TPath A1 a0 a1) (Es (Sq dvar)) (Dp (Sq dvar) Q) (Gs dvar) (ty_dsubst (dscons Q (Sq dvar)) A')
        (tm_dsubst (Sq dvar) b) (comp_shift (Sq dvar) (ceval B rho delta))).
    { refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ (GS _) (GS _) (ceenv_refl _) _ (creg_shift _ _ RB) (comp_eq_refl _) Gu).
      intros [| i]; [exact EQ | reflexivity]. }
    pose proof (gx_app l A1 a0 a1 rho delta Delta A' r r' a t b T B G H L c0 c1 PA EA DA Hp dvar Q _ _ _
      (creg_shift _ _ RB) Gu1 gt_base_val) as Gx.
    rewrite dctx_id in Gx.
    unfold com_path_base, tm_dshift; rewrite <- (tm_dsubst_ext b (Sq dvar) dshift (fun n => eq_refl)).
    exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ (GX dvar) GE (ceenv_shift_dvar _ GE) (dscons_seq _ _ _ (dcomp_id_l _))
      (creg_eval _ _ _ GE) (comp_eq_refl _) Gx).
  - pose proof (ty_eq_dsubst1 [] _ _ _ (dsubst delta r) QL) as Q2; cbn [ty_dsubst1 ty_dsubst] in Q2.
    unfold ty_dsubst1 in Q2; cbn [ty_dsubst] in Q2.
    pose proof (gtie_papp_at dshift (dvar 0) _ _ _ _ _ _ _ Q2 RB (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as P.
    rewrite (dctx_dshift Delta) in P.
    assert (Ety : ty_dsubst (dscons (dvar 0) dshift) (ty_dsubst (dup (dscons (dsubst delta r) dvar)) L) = ty_dsubst1 Q Lx).
    { rewrite (gx_dim delta r); unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext;
        intros [| [| i]]; [reflexivity | unfold dcomp, dup; cbn [dscons]; exact (dsubst_dscons_shift _ _ _) | reflexivity]. }
    rewrite Ety in P.
    exact (gtie_base _ _ _ _ _ _ _ _ G P).
Qed.

(** * The premises *)

Theorem gpath_inner_prem : ckan_at l X X Eg Eg Dg ->
  gcom_prem l X Eg Dg (dshift_ctx Delta) Lx (dshift_dim r) (dshift_dim r') (com_path_cof a) tube_i (com_path_base b)
    tube_c (com_path_base B).
Proof.
  intros K.
  destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Er & Er' & Ea & HL & Mb & Mt & Mtb).
  refine (gcom_prem_of _ _ _ _ _ _ _ _ _ _ _ _ _
    (gx_rel l A1 a0 a1 rho delta Delta A' r r' a t b T B G H L c0 c1 QL)
    (gx_line l A1 a0 a1 rho delta Delta A' r r' a t b T B G H L c0 c1 PA EA DA Hp)
    (gx_kan l A1 a0 a1 rho delta Delta A' r r' a t b T B H L c0 c1 QL)
    (fun s x Hs => proj1 (gt_tube s x Hs)) (fun s x Hs => proj2 (gt_tube s x Hs))
    (proj1 gt_base) (proj2 gt_base) _ K).
  exact (inner_prem l A1 A1 a0 a1 a0 a1 r r r' r' a a T T B B rho rho delta G G Er Er' Ea HL Mb Mt Mtb dshift (dvar 0)).
Qed.

End Tube.

(** * Examples *)

(** The premises of the composition under [Λx], along a line of paths in [bool]. *)
Example gpath_inner_prem_bool l a0 a1 rho delta Delta A' r r' a t b T B L c0 c1 PA EA :
  cereg rho -> gcom_prem l (TPath TBool a0 a1) rho delta Delta A' r r' a t b T B ->
  (forall s y, glu l TBool (cenv_shift s (cenv_shift dshift rho)) (dscons y (dcomp s (dup delta))) (PA s y) (EA s y)) ->
  ty_eq [] (dshift_ctx Delta) A' (TPath L c0 c1) ->
  gpath_parts a0 a1 (cenv_shift dshift rho) (dup delta) PA EA (dshift_ctx Delta) L c0 c1 ->
  gcom_prem l TBool (cenv_shift dshift rho) (dup delta) (dshift_ctx Delta) (ty_dsubst dswap L)
    (dshift_dim r) (dshift_dim r') (com_path_cof a) (com_path_tube c0 c1 (csubst delta a) t) (com_path_base b)
    (com_path_tube a0 a1 a T) (com_path_base B).
Proof.
  intros G H DA QL Hp.
  exact (gpath_inner_prem l TBool a0 a1 rho delta Delta A' r r' a t b T B G H L c0 c1 PA EA DA QL Hp
    (ckan_at_bool _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G))).
Qed.
