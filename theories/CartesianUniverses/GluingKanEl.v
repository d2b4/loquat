(** The Kan predicate of C4's gluing family (GluingKan.v) where no type former
    is read: along a trivial direction, the base ([gcom_refl]); where the
    cofibration holds, the tube ([gcom_tube]); so it holds given the case off both
    ([gkan_of_off]); and at a decoding whose code line
    reads a neutral code, the reflection of the neutral composition of the
    readbacks of its tube on the faces of its cofibration and of its base, by
    reification and [no_com_el] ([gcom_el_ne], [gkan_el_ne]). Part (n4e3a) of C4's
    Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeComElNe.v, whose
    [rcof_com_el_reflect] is the reading this relates, and its
    [crb_com_el_tube], which reads a tube at a face as [gcom_line] does; C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianInterval Require Entailment InstanceLaws Semantics.
From Loquat.CartesianUniverses Require Export GluingKan.
From Loquat.CartesianUniverses Require Import KanTyping GluingReflect NbeComElNe NbeElPrem NbeRbEl.
Import ListNotations.

(** * Along the model *)

(** A term related at one derivation is related at another, along the model. *)
Lemma gl_one_along l m A rho delta P E Gamma T u c c' : cereg rho -> cper A rho delta c c' ->
  glu l A rho delta P E -> gl_one m A rho delta Gamma T u c -> E Gamma T u c'.
Proof.
  intros Gr Pc D (P' & E' & D' & He); pose proof Pc as (k & R & Dt & _).
  exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr (ex_intro _ R Dt) Pc D' D He).
Qed.

(** * A composition's boundary and its tube at the line's stages *)

Section Bound.
Variables (l : nat) (A : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l A rho delta Delta A' r r' a t b T B).

Local Notation D' := (dscons (dsubst delta r') delta).
Local Notation c := (ceval (com A r r' a T B) rho delta).

Lemma gcom_end : exists P E, glu l A rho D' P E /\ P Delta (ty_dsubst1 (dsubst delta r') A').
Proof. exact (gty_one_end _ _ _ _ _ _ _ G (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar _)). Qed.

Lemma gcom_typed : has_ty [] Delta (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
  (ty_dsubst1 (dsubst delta r') A').
Proof. exact (has_ty_kan _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H)). Qed.

(** Along a trivial direction, the base. *)
Lemma gcom_refl : dsubst delta r = dsubst delta r' ->
  gl_one l A rho D' Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b) c.
Proof.
  intros Er.
  destruct gcom_end as (P & E & D & Hp).
  pose proof gcom_typed as Hc.
  pose proof (gp_com_base _ _ _ _ _ _ _ _ _ _ _ _ _ H Er) as Pc.
  pose proof (cper_sym _ _ _ _ _ G Pc) as Pb.
  pose proof (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Gb.
  exists P, E; split; [exact D |].
  rewrite <- Er in Hc, D, Hp, Pb |- *.
  pose proof (gl_self _ _ _ _ _ _ _ _ _ _ _ G (proj1 (cper_reg _ _ _ _ _ Pb)) D Gb) as He.
  pose proof (proj2 (cper_reg _ _ _ _ _ Pb)) as Rc.
  refine (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ D G (gl_one_along l l _ _ _ _ _ _ _ _ _ _ G Pb D _) _ _).
  - exists P, E; exact (conj D He).
  - exact (tm_eq_ty_refl _ _ _ _ (Typing.E_refl _ _ _ _ Hc)).
  - exact (E_sym _ _ _ _ _ (E_com_refl _ _ _ _ _ _ _ _ Hc (Entailment.E_refl _ _))).
Qed.

(** Where the cofibration holds, the tube at the target. *)
Lemma gcom_tube : Semantics.sat delta a ->
  gl_one l A rho D' Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b) c.
Proof.
  intros Sa.
  destruct gcom_end as (P & E & D & Hp).
  pose proof gcom_typed as Hc.
  assert (Q : seq (dcomp dvar delta) delta) by exact (dcomp_id_l delta).
  assert (Sa0 : Semantics.sat (dcomp dvar delta) a) by exact (proj2 (Semantics.sat_ext _ _ _ Q) Sa).
  destruct (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar (dsubst delta r') Sa0) as (P1 & E1 & D1 & He1).
  rewrite dctx_id in He1.
  assert (Qd : seq (dscons (dsubst delta r') (dcomp dvar delta)) D') by (intros [| i]; [reflexivity | exact (Q i)]).
  pose proof (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_dvar _ G) Qd D1) as D2.
  pose proof (creg_eval T _ D' G) as RT.
  pose proof (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D2 G RT
    (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) Qd) He1) as He2.
  exists P, E; split; [exact D |].
  pose proof (cper_sym _ _ _ _ _ G (gp_com_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H Sa)) as Pt.
  refine (glu_tm_conv _ _ _ _ _ _ _ _ _ _ _ _ D G (gl_one_along l l _ _ _ _ _ _ _ _ _ _ G Pt D _) _ _).
  - exists P1, E1; exact (conj D2 He2).
  - exact (tm_eq_ty_refl _ _ _ _ (Typing.E_refl _ _ _ _ Hc)).
  - apply E_sym; exact (E_com_tube _ _ _ _ _ _ _ _ Hc (decide_sound _ _ (proj2 (InstanceLaws.decide_csubst _ _) Sa))).
Qed.

Local Notation E0 := (cenv_shift dshift (cenv_shift dvar rho)).
Local Notation d := (dcomp dvar delta).

Lemma gcom_line_seq theta :
  seq (dscons (theta 0) (dcomp (fun n => theta (S n)) delta)) (dcomp theta (dup d)).
Proof.
  intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons]; unfold dshift_dim.
  rewrite !dsubst_comp; apply dsubst_ext; intros j; reflexivity.
Qed.

(** The tube, at each stage of the line where the cofibration holds, under the
    environment and stage evaluation reads it at. *)
Lemma gcom_line theta : Semantics.sat theta (cshift (csubst d a)) ->
  let X := comp_shift theta (ceval T E0 (dup d)) in
  gl_one l A (cenv_shift theta E0) (dcomp theta (dup d)) (dctx theta (dshift_ctx Delta))
    (ty_dsubst theta A') (tm_dsubst theta t) X /\
  gtie (dctx theta (dshift_ctx Delta)) (ty_dsubst theta A') (tm_dsubst theta t) X /\
  cper A (cenv_shift theta E0) (dcomp theta (dup d)) X X.
Proof.
  intros Hs X.
  set (s := fun n => theta (S n)) in *.
  assert (GE : cereg E0) by (apply cereg_shift, cereg_shift, G).
  assert (Sa : Semantics.sat (dcomp s delta) a).
  { apply Semantics.sat_cshift in Hs.
    apply Semantics.sat_csubst in Hs.
    refine (proj1 (Semantics.sat_ext _ _ _ _) Hs); intros i; cbn beta; unfold dcomp.
    rewrite dsubst_id; reflexivity. }
  pose proof (gcom_line_seq theta) as Hd.
  assert (Hq : seq (dcomp theta (dcomp dshift dvar)) s).
  { intros i; unfold dcomp; cbn; reflexivity. }
  assert (He' : ceenv (cenv_shift s rho) (cenv_shift theta E0)).
  { apply ceenv_sym; refine (ceenv_trans _ _ _ (ceenv_shift theta _ _ (ceenv_shift_comp _ _ _ G)) _).
    refine (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ G) _).
    exact (ceenv_shift_seq _ _ _ G Hq). }
  assert (RX : creg X) by (apply creg_shift, creg_eval, GE).
  assert (Hc : comp_eq (ctube T rho delta s (theta 0)) X).
  { apply comp_eq_sym; refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE) _).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ He') (seq_sym _ _ Hd)). }
  assert (Ctx : dctx theta (dshift_ctx Delta) = dctx s Delta)
    by exact (proj2 (ctx_dsubst_shift1 theta s [] Delta (fun _ => eq_refl))).
  assert (Ty : ty_dsubst theta A' = ty_dsubst (dscons (theta 0) s) A')
    by (apply ty_dsubst_ext; intros [| i]; reflexivity).
  assert (Tm : tm_dsubst theta t = tm_dsubst (dscons (theta 0) s) t)
    by (apply tm_dsubst_ext; intros [| i]; reflexivity).
  rewrite Ctx, Ty, Tm.
  pose proof (cereg_shift s _ G) as Gs.
  pose proof (cereg_shift theta _ GE) as Gt.
  split; [| split].
  - destruct (gp_tube _ _ _ _ _ _ _ _ _ _ _ _ _ H s (theta 0) Sa) as (P & E & D & He).
    pose proof (glu_ext _ _ _ _ _ _ _ _ Gs Gt He' Hd D) as D1.
    exists P, E; split; [exact D1 |].
    exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 Gt RX Hc He).
  - exact (gtie_ext _ _ _ _ _ RX Hc (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s (theta 0) Sa)).
  - pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H)))))) s (theta 0) Sa) as Pt.
    exact (cper_move _ _ _ _ _ _ _ _ _ Gs Gt He' Hd Hc Hc RX RX Pt).
Qed.

(** The tube is glued at every later stage of a stage of the line. *)
Lemma gcom_line_gl k : Semantics.sat k (cshift (csubst d a)) ->
  gl l A (cenv_shift k E0) (dcomp k (dup d)) (dctx k (dshift_ctx Delta)) (ty_dsubst k A')
    (tm_dsubst k t) (comp_shift k (ceval T E0 (dup d))).
Proof.
  intros Hs tau.
  assert (GE : cereg E0) by (apply cereg_shift, cereg_shift, G).
  assert (Sk : Semantics.sat (dcomp tau k) (cshift (csubst d a)))
    by exact (Semantics.sat_mono _ _ _ Hs).
  destruct (proj1 (gcom_line _ Sk)) as (P & E & D & He).
  rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
  pose proof (ceenv_sym _ _ (ceenv_shift_comp tau k _ GE)) as Ee.
  pose proof (cereg_shift (dcomp tau k) _ GE) as G1.
  pose proof (cereg_shift tau _ (cereg_shift k _ GE)) as G2.
  pose proof (glu_ext _ _ _ _ _ _ _ _ G1 G2 Ee (dcomp_assoc tau k (dup d)) D) as D1.
  exists P, E; split; [exact D1 |].
  refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 G2 _ _ He).
  - apply creg_shift, creg_shift, creg_eval, GE.
  - exact (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ (creg_eval _ _ _ GE))).
Qed.
End Bound.

(** * Off the direction and the cofibration *)

(** The Kan predicate, given a composition off a trivial direction and off its
    cofibration: the others are its base and its tube. *)
Theorem gkan_of_off l A rho delta : cereg rho ->
  (forall Delta A' r r' a t b T B, gcom_prem l A rho delta Delta A' r r' a t b T B ->
    dsubst delta r <> dsubst delta r' -> ~ Semantics.sat delta a ->
    gl_one l A rho (dscons (dsubst delta r') delta) Delta (ty_dsubst1 (dsubst delta r') A')
      (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
      (ceval (com A r r' a T B) rho delta)) ->
  gkan l A rho delta.
Proof.
  intros G Off Delta A' r r' a t b T B H.
  destruct (dim_eqb (dsubst delta r) (dsubst delta r')) eqn:Eq.
  { exact (gcom_refl _ _ _ _ _ _ _ _ _ _ _ _ _ G H (proj1 (dim_eqb_spec _ _) Eq)). }
  assert (Er : dsubst delta r <> dsubst delta r').
  { intros E; rewrite (proj2 (dim_eqb_spec _ _) E) in Eq; discriminate. }
  destruct (decide [] (csubst delta a)) eqn:Ea.
  { exact (gcom_tube _ _ _ _ _ _ _ _ _ _ _ _ _ G H (proj1 (InstanceLaws.decide_csubst _ _) Ea)). }
  apply (Off _ _ _ _ _ _ _ _ _ H Er).
  intros Sa; rewrite (proj2 (InstanceLaws.decide_csubst _ _) Sa) in Ea; discriminate.
Qed.

(** * A decoding of a neutral code *)

Section ElNe.
Variables (l : nat) (u : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T B : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TEl u) rho delta Delta A' r r' a t b T B).

Local Notation D' := (dscons (dsubst delta r') delta).
Local Notation c := (ceval (com (TEl u) r r' a T B) rho delta).
Local Notation E0 := (cenv_shift dshift (cenv_shift dvar rho)).
Local Notation d := (dcomp dvar delta).

(** Off the direction and the cofibration, the reflection of the neutral
    composition. *)
Theorem gcom_el_ne e : dsubst delta r <> dsubst delta r' -> ~ Semantics.sat delta a ->
  ccne (ceval u E0 (dup d)) dvar e ->
  gl_one l (TEl u) rho D' Delta (ty_dsubst1 (dsubst delta r') A')
    (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b) c.
Proof.
  intros Er Sa He.
  assert (Q : seq d delta) by exact (dcomp_id_l delta).
  assert (GE : cereg E0) by (apply cereg_shift, cereg_shift, G).
  pose proof (cereg_shift dvar _ G) as Gs.
  assert (Er0 : dsubst d r = dsubst delta r) by (apply dsubst_seq, Q).
  assert (Er1 : dsubst d r' = dsubst delta r') by (apply dsubst_seq, Q).
  assert (Ea0 : csubst d a = csubst delta a) by (apply csubst_ext, Q).
  assert (Hr : dim_eqb (dsubst d r) (dsubst d r') = false).
  { rewrite Er0, Er1; destruct (dim_eqb _ _) eqn:E; [| reflexivity].
    apply dim_eqb_spec in E; contradiction. }
  assert (Ea : decide [] (csubst delta a) = false).
  { destruct (decide _ _) eqn:E; [| reflexivity].
    exfalso; apply Sa, (proj1 (InstanceLaws.decide_csubst _ _) E). }
  assert (Ha : decide [] (csubst d a) = false) by (rewrite Ea0; exact Ea).
  pose proof (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as PM.
  destruct (rcof_com_el_reflect u r r' a T B rho delta dvar G l (TEl u) rho r r' a T B G PM e Hr Ha He)
    as (xb & f & Ts & Hb & Hf & Hs & Hrc).
  rewrite Er1 in Hrc; rewrite Er0, Ea0 in Hrc.
  rewrite Ea0 in Hf, Hs; rewrite Er0 in Hb.
  (* The base. *)
  assert (Nb : nf_of Delta (ty_dsubst1 (dsubst delta r) A') b xb).
  { assert (Qb : seq (dscons (dsubst delta r) delta) (dscons (dsubst delta r) d))
      by (intros [| i]; [reflexivity | symmetry; exact (Q i)]).
    pose proof (creg_eval B _ delta G) as RB.
    pose proof (comp_eq_sym _ _ (comp_eq_shift_dvar _ RB)) as Eb.
    pose proof (creg_shift dvar _ RB) as Rb.
    pose proof (ceenv_sym _ _ (ceenv_shift_dvar _ G)) as Erho.
    refine (gl_reify _ _ _ _ _ _ _ _ _ Gs (gl_ext _ _ _ _ _ _ _ _ _ _ _ G Gs Erho Qb Rb Eb (gp_base _ _ _ _ _ _ _ _ _ _ _ _ _ H))
      (gtie_ext _ _ _ _ _ Rb Eb (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) _ Hb).
    exact (cper_move _ _ _ _ _ _ _ _ _ G Gs Erho Qb Eb Eb Rb Rb (proj1 (proj2 (proj2 (proj2 (proj2 PM)))))). }
  (* The tube at the faces. *)
  assert (Nf : forall e' n, In e' (faces (csubst delta a)) -> Some (f e') = Some n ->
    nf_of (dctx (dup (face_mgu e')) (dshift_ctx Delta)) (ty_dsubst (dup (face_mgu e')) A')
      (tm_dsubst (dup (face_mgu e')) t) n).
  { intros e' n He' En; injection En as <-.
    pose proof (decide_face_shift _ e' He') as Dk; rewrite <- Ea0 in Dk.
    pose proof (proj1 (InstanceLaws.decide_csubst _ _) Dk) as Sk.
    destruct (gcom_line l (TEl u) rho delta Delta A' r r' a t b T B G H _ Sk) as (_ & Tie & Per).
    exact (gl_reify _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GE)
      (gcom_line_gl l (TEl u) rho delta Delta A' r r' a t b T B G H _ Sk) Tie Per (Hf e' He')). }
  pose proof (rsys_nfsys _ _ _ _ _ _ (fun e0 => faces_proper _ e0) Nf Hs) as Nsys.
  (* The line. *)
  assert (Nl : nfty_of (dshift_ctx Delta) A' (TEl (unlift e))).
  { destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)) as (P0 & E00 & D0 & Hp0).
    rewrite ty_dsubst_dscons_shift in Hp0.
    pose proof (glu_tyof _ _ _ _ _ _ _ D0 (cereg_shift _ _ G) _ _ Hp0) as Ty.
    assert (Eq : seq (dscons (dvar 0) (dcomp dshift delta)) (dup d)).
    { intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons]; unfold dshift_dim.
      rewrite dsubst_id; reflexivity. }
    assert (Ee : ceenv (cenv_shift dshift rho) E0)
      by exact (ceenv_shift dshift _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ G))).
    destruct (tyof_ext _ _ _ _ _ _ _ Ee Eq Ty) as (N & Rd & Hn & _).
    rewrite (crbty_unique _ _ _ _ _ GE Rd (crbty_ne_of _ _ _ _ GE He)) in Hn; exact Hn. }
  (* The neutral. *)
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Hc.
  assert (Ne : ne_of Delta (com A' (dsubst delta r) (dsubst delta r') (csubst delta a) t b)
      (com (TEl (unlift e)) (dsubst delta r) (dsubst delta r') (disj (faces (csubst delta a))) Ts xb)
      (ty_dsubst1 (dsubst delta r') A')).
  { apply no_com_el; [exact Hc | exact Nl | exact (faces_cover _ Ea) | | exact Nsys | exact Nb].
    apply (disj_elim _ (faces (csubst delta a))); [apply Entailment.E_hyp; now left |].
    intros e0 He0; apply (entails_weaken _ _ (faces_sound _ _ He0)).
    intros c0 [<- | []]; now left. }
  (* The reflection. *)
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dvar (dsubst delta r')) as (P & E & D & Hp).
  rewrite dctx_id in Hp.
  assert (Qd : seq (dscons (dsubst delta r') d) D') by (intros [| i]; [reflexivity | exact (Q i)]).
  pose proof (ceenv_shift_dvar _ G) as Erho.
  pose proof (creg_eval (com (TEl u) r r' a T B) _ delta G) as Rc.
  pose proof (cper_move _ _ _ _ _ _ _ _ _ G Gs (ceenv_sym _ _ Erho) (seq_sym _ _ Qd) (comp_eq_refl _) (comp_eq_refl _) Rc Rc
    (gp_com _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Per.
  pose proof (glu_reflect _ _ _ _ _ _ _ _ _ _ _ D Gs Hp Ne Per Hrc) as Hg.
  exists P, E; split; [exact (glu_ext _ _ _ _ _ _ _ _ Gs G Erho Qd D) | exact Hg].
Qed.
End ElNe.

(** A decoding whose code line reads a neutral code is Kan. *)
Theorem gkan_el_ne l u rho delta e : cereg rho ->
  ccne (ceval u (cenv_shift dshift (cenv_shift dvar rho)) (dup (dcomp dvar delta))) dvar e ->
  gkan l (TEl u) rho delta.
Proof.
  intros G He; apply gkan_of_off; [exact G |]; intros Delta A' r r' a t b T B H Er Sa.
  exact (gcom_el_ne _ _ _ _ _ _ _ _ _ _ _ _ _ G H e Er Sa He).
Qed.

(** * Examples *)

(** A term is related at any derivation of its closure to itself in the model. *)
Example gl_one_self l A rho delta P E Gamma T u c : cereg rho -> cper A rho delta c c ->
  glu l A rho delta P E -> E Gamma T u c -> E Gamma T u c.
Proof.
  intros G Pc D He; refine (gl_one_along l l _ _ _ _ _ _ _ _ _ _ G Pc D _); exists P, E; exact (conj D He).
Qed.

