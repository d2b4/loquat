(** The reading of a right side's composition where the left code line
    reads a neutral code, in C4's completeness model (C4's Norm, part
    (n3d8h1c2b2b2), docs/plans/c4-norm.md). Under the premises of the
    Kan predicate at [TEl c] against a right side [A'], at the identity
    stage, off the direction and the cofibration, where the left code
    line reads a neutral code, the right side's composition reads, up
    to the fuel, the reflection of the left side's neutral composition
    (NbeComElNe.v's [rcof_com_el_reflect]) at a closure equal to the
    left side's target ([right_read]). By induction on the bound on the
    right side's layers (NbeNeLayers.v): at a Glue type whose
    cofibration holds the composition is its part's
    (NbeKanGlue.v's [rcof_com_glue], NbeKanRightLayers.v's
    [ckan_prem_glue_on_r]); at a decoding whose code line reads a code
    it is the composition at the abstraction of the code's decoding
    (NbeComEl.v's [rcof_com_el_code]), against the left side
    substituted by the stage ([ckan_prem_el_abs_r]), which reads the
    same neutral composition (NbeKanLeftSubst.v); at a decoding of a
    neutral code both sides read one neutral composition, their
    readbacks agreeing by NbeComElNeAgree.v ([read_ne]).

    Source: Written here, after C4's NbeComElNeAgree.v, which read two
    decodings of neutral codes until part (n3d8h1c2b3); C3 has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNeLayers, CartesianUniverses.NbeKanLeftSubst,
    CartesianUniverses.NbeKanRightLayers, CartesianUniverses.NbeKanGlue,
    CartesianUniverses.NbeComEl, CartesianUniverses.NbeComElNe,
    CartesianUniverses.NbeKanElLeft, CartesianUniverses.NbeElPrem,
    CartesianUniverses.NbeElAbs, CartesianUniverses.NbeKanSelf,
    CartesianUniverses.NbeKanIcomPrem, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeKanBool, CartesianInterval.Decision,
    CartesianInterval.Faces, CartesianInterval.FacesCanon,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision Faces FacesCanon InstanceLaws StageDecisions Stages.
From Loquat.CartesianUniverses Require Export NbeNeLayers NbeKanLeftSubst.
From Loquat.CartesianUniverses Require Import NbeKanRightLayers NbeKanGlue NbeComEl NbeComElNe NbeKanElLeft
  NbeElPrem NbeElAbs NbeKanSelf NbeKanIcomPrem NbeSemDsubst NbeShiftLaws NbeRegular NbeKanBool.
Import ListNotations.

(** * The reading *)

(** The right side's composition reads, up to the fuel, the reflection
    of the neutral composition with base [xb] and tube [Ts] at a closure
    equal to the left side's target. *)
Definition rread l c A' (rho rho' : cenv) delta r r1 r' r1' a a' t' b' e xb Ts : Prop :=
  let D := dcomp dvar delta in
  exists C rC dC, cereg rC /\ cteq l (TEl c) (cenv_shift dvar rho) (dscons (dsubst D r') D) C rC dC /\
    rcof (fun m => ceval (com A' r1 r1' a' t' b') rho' delta m dvar)
      (fun m => reflect m C (cat rC m) dC
         (com (TEl (unlift e)) (dsubst D r) (dsubst D r') (disj (faces (csubst D a))) Ts xb)).

(** The readbacks of the left side, as [rcof_com_el_reflect] gives them. *)
Definition lrb (c : tm) (rho : cenv) delta r a t b xb (f : eqn -> tm) Ts : Prop :=
  let D := dcomp dvar delta in
  let E := cenv_shift dshift (cenv_shift dvar rho) in
  crb (TEl c) (cenv_shift dvar rho) (dscons (dsubst D r) D) (comp_shift dvar (ceval b rho delta)) xb /\
  (forall e', In e' (faces (csubst D a)) ->
     crb (TEl c) (cenv_shift (dup (face_mgu e')) E) (dcomp (dup (face_mgu e')) (dup D))
       (comp_shift (dup (face_mgu e')) (ceval t E (dup D))) (f e')) /\
  rsys (faces (csubst D a)) (fun e' => Some (f e')) = Some Ts.

Section Read.

Variables (l : nat) (c : tm) (A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm) (e xb : tm) (f : eqn -> tm) (Ts : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b').

Let D := dcomp dvar delta.

Lemma rd_GS : cereg (cenv_shift dvar rho).
Proof. apply cereg_shift, G. Qed.

Lemma rd_GS' : cereg (cenv_shift dvar rho').
Proof. apply cereg_shift, G'. Qed.

Lemma rd_PS : ckan_prem l (TEl c) A' (cenv_shift dvar rho) (cenv_shift dvar rho') D r r1 r' r1' a a' t t' b b'.
Proof. exact (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvar G G' P). Qed.

(** The right side's direction and cofibration. *)
Lemma rd_dir : dim_eqb (dsubst D r) (dsubst D r') = false -> dim_eqb (dsubst D r1) (dsubst D r1') = false.
Proof. pose proof rd_PS as (Er & Er' & _); intros Hr; rewrite <- Er, <- Er'; exact Hr. Qed.

Lemma rd_cof : decide [] (csubst D a) = false -> decide [] (csubst D a') = false.
Proof.
  pose proof rd_PS as (_ & _ & Ea & _); intros Ha.
  rewrite <- Ha; symmetry; apply Bool.eq_true_iff_eq.
  rewrite !InstanceLaws.decide_csubst, <- !(Semantics.sat_ext _ _ _ (dcomp_id_l D)); apply Ea.
Qed.

Lemma rd_faces : faces (csubst D a) = faces (csubst D a').
Proof.
  pose proof rd_PS as (_ & _ & Ea & _); apply faces_agree; intros s.
  apply Bool.eq_true_iff_eq; rewrite !InstanceLaws.decide_csubst; apply Ea.
Qed.

(** The left side's target. *)
Lemma rd_line : cteq l (TEl c) (cenv_shift dvar rho) (dscons (dsubst D r') D) A' (cenv_shift dvar rho')
  (dscons (dsubst D r') D).
Proof. exact (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd_GS rd_GS' rd_PS). Qed.

End Read.

(** A decoding of a neutral code with the left side's [unlift]. *)
Lemma read_ne l c c0 rho rho' delta r r1 r' r1' a a' t t' b b' e e0 xb f Ts :
  let D := dcomp dvar delta in
  cereg rho -> cereg rho' -> ckan_prem l (TEl c) (TEl c0) rho rho' delta r r1 r' r1' a a' t t' b b' ->
  dim_eqb (dsubst D r) (dsubst D r') = false -> decide [] (csubst D a) = false ->
  ccne (ceval c0 (cenv_shift dshift (cenv_shift dvar rho')) (dup D)) dvar e0 -> unlift e0 = unlift e ->
  lrb c rho delta r a t b xb f Ts ->
  rread l c (TEl c0) rho rho' delta r r1 r' r1' a a' t' b' e xb Ts.
Proof.
  intros D G G' P Hr Ha He0 Hu (Hb & Hf & HT).
  pose proof (rd_dir _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hr) as Hr'.
  pose proof (rd_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Ha) as Ha'.
  pose proof (rd_faces _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as FF.
  pose proof (rd_PS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as (Er & Er' & _).
  destruct (rcof_com_el_reflect c0 r1 r1' a' t' b' rho' delta dvar G' l (TEl c) rho r r' a t b G
    (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) e0 Hr' Ha' He0)
    as (xb' & f' & Ts' & Hb' & Hf' & HT' & HR).
  unfold D in *.
  rewrite <- Er in Hb'; rewrite <- FF in Hf', HT'; rewrite <- Er, <- Er', <- FF, Hu in HR.
  rewrite <- (crb_com_el_base_eq l c (TEl c0) r r1 r' r1' a a' t t' b b' rho rho' delta dvar G G' P
    _ _ Hb Hb') in HR.
  rewrite (rsys_ext _ _ (fun e1 => Some (f e1))) in HT'.
  2:{ intros e1 He1; f_equal; symmetry.
      exact (crb_com_el_tube_eq l c (TEl c0) r r1 r' r1' a a' t t' b b' rho rho' delta dvar G G' P
        e1 _ _ He1 (Hf e1 He1) (Hf' e1 He1)). }
  rewrite HT in HT'; injection HT' as <-.
  exists (TEl c0), (cenv_shift dvar rho'), (dscons (dsubst D r') D).
  split; [apply cereg_shift, G' |]; split; [unfold D; exact (rd_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) | exact HR].
Qed.

(** By induction on the bound on the layers. *)
Theorem right_read n : forall l c A' rho rho' delta r r1 r' r1' a a' t t' b b' e xb f Ts,
  let D := dcomp dvar delta in
  cereg rho -> cereg rho' -> ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  dim_eqb (dsubst D r) (dsubst D r') = false -> decide [] (csubst D a) = false ->
  ccne (ceval c (cenv_shift dshift (cenv_shift dvar rho)) (dup D)) dvar e ->
  nlay (unlift e) n A' (cenv_shift dshift (cenv_shift dvar rho')) (dup D) ->
  lrb c rho delta r a t b xb f Ts ->
  rread l c A' rho rho' delta r r1 r' r1' a a' t' b' e xb Ts.
Proof.
  induction n as [| n IH]; intros l c A' rho rho' delta r r1 r' r1' a a' t t' b b' e xb f Ts D
    G G' P Hr Ha He HL HR.
  - inversion HL as [n0 t0 E0 d0 e0 He0 Hu | |]; subst.
    exact (read_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hr Ha He0 Hu HR).
  - inversion HL as [n0 t0 E0 d0 e0 He0 Hu | n0 a0 T0 f0 B0 E0 d0 Hd HT0 | n0 t0 E0 d0 Hs Hc]; subst.
    + exact (read_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hr Ha He0 Hu HR).
    + (* a Glue type whose cofibration holds *)
      assert (HcD : decide [] (csubst D (call a0)) = true) by (rewrite decide_call_generic; exact Hd).
      assert (Hc : decide [] (csubst delta (call a0)) = true)
        by (rewrite <- (decide_seq _ _ _ (dcomp_id_l delta)); exact HcD).
      pose proof (ckan_prem_glue_on_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' Hc P) as PT.
      destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' PT Hr Ha He HT0 HR)
        as (C & rC & dC & GC & LC & RC).
      exists C, rC, dC; split; [exact GC | split; [exact LC |]].
      refine (rcof_trans _ _ _ (rcof_com_glue _ _ _ _ _ _ _ _ _ rho' delta dvar G') _).
      fold D; rewrite HcD.
      exact (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id _ dvar (creg_eval _ _ _ G'))) RC).
    + (* a decoding whose code line reads a code *)
      set (cl := ceval t0 (cenv_shift dshift (cenv_shift dvar rho')) (dup D)) in *.
      pose proof Hs as ((A1 & delta1 & Hc1) & _).
      pose proof (rd_GS _ G) as GS; pose proof (rd_GS' _ G') as GS'.
      pose proof (rd_PS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as PS.
      pose proof (rd_dir _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hr) as Hr'.
      pose proof (rd_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Ha) as Ha'.
      set (X := ty_abs [] 2 (ty_dsubst delta1 A1)).
      set (Ecl1 := el_env t0 t' b' (cenv_shift dvar rho') D A1 delta1).
      pose proof (ckan_prem_el_abs_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GS GS' PS Hc1) as P1.
      cbn [ty_dsubst] in P1; fold X Ecl1 in P1.
      assert (Rcl : creg cl) by exact (creg_eval _ _ _ (cereg_shift _ _ GS')).
      assert (Rb : creg (ceval b' (cenv_shift dvar rho') D)) by exact (creg_eval _ _ _ GS').
      assert (RT : creg (cvtube (ceval t' (cenv_shift dshift (cenv_shift dvar rho')) (dup D))))
        by exact (creg_cvtube _ (creg_eval _ _ _ (cereg_shift _ _ GS'))).
      assert (GEcl : cereg Ecl1) by exact (cereg_abs_env _ _ _ _ Rb RT (cereg_code _ _ Rcl)).
      assert (SD : seq (dcomp (dcomp dvar dvar) D) D)
        by exact (seq_trans _ _ _ (dcomp_seq _ _ _ _ (dcomp_id_l _) (seq_refl _)) (dcomp_id_l _)).
      (* the hypotheses at the abstraction *)
      assert (Hr1 : dim_eqb (dsubst (dcomp dvar dvar) (dsubst D r)) (dsubst (dcomp dvar dvar) (dsubst D r')) = false).
      { rewrite !(el_dim D dvar), !(dsubst_seq _ _ _ (dcomp_id_l D)); exact Hr. }
      assert (Ha1 : decide [] (csubst (dcomp dvar dvar) (csubst D a)) = false)
        by (rewrite (csubst_sim _ D D a SD); exact Ha).
      assert (He1 : ccne (ceval (tm_dsubst (dup D) c) (cenv_shift dshift (cenv_shift dvar (cenv_shift dvar rho)))
                     (dup (dcomp dvar dvar))) dvar e).
      { apply (ccne_ext (ceval (tm_dsubst (dup D) c) (cenv_shift dshift (cenv_shift dvar rho)) (dup dvar))).
        - apply comp_eq_eval; [exact (ceenv_shift _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ GS))) |].
          exact (dup_seq _ _ (seq_sym _ _ (dcomp_id_l _))).
        - exact (proj2 (ccne_el_dsubst c (cenv_shift dvar rho) D e GS) He). }
      assert (HL1 : nlay (unlift e) n X (cenv_shift dshift (cenv_shift dvar Ecl1)) (dup (dcomp dvar dvar))).
      { pose proof (nlay_el_abs (unlift e) n A1 cl delta1 _ _ Rcl Rb RT (Hc A1 delta1 Hc1)) as H1.
        exact (nlay_cof _ _ _ _ _ H1 (cereg_shift _ _ GEcl) _ _ (cereg_shift _ _ (cereg_shift _ _ GEcl))
          (cenv_cof_eenv _ _ (ceenv_shift _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ GEcl))))
          (dup_seq _ _ (seq_sym _ _ (dcomp_id_l _)))). }
      assert (HR1 : lrb (tm_dsubst (dup D) c) (cenv_shift dvar rho) dvar (dsubst D r) (csubst D a)
                      (tm_dsubst (dup D) t) (tm_dsubst D b) xb f Ts).
      { destruct HR as (Hb & Hf & HT); unfold lrb; cbv zeta; split; [| split].
        - exact (crb_subst_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvar G G' P xb Hb).
        - intros e1 He1'; unfold D in He1'; rewrite faces_subst in He1'.
          exact (crb_subst_tube _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dvar G G' P e1 _ He1' (Hf e1 He1')).
        - unfold D; rewrite faces_subst; exact HT. }
      destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GS GEcl P1 Hr1 Ha1 He1 HL1 HR1)
        as (C & rC & dC & GC & LC & RC).
      rewrite !(el_dim D dvar), !(dsubst_seq _ _ _ (dcomp_id_l D)) in RC; unfold D in RC; rewrite faces_subst in RC.
      exists C, rC, dC; split; [exact GC | split].
      * refine (cteq_trans _ _ _ _ _ _ _ _ _ _ GS (cereg_shift _ _ GS) GC _ LC).
        apply cteq_subst_l; [exact GS | apply cereg_shift, GS | | exact (ceenv_shift_dvar _ GS) |].
        -- exact (cteq_refl _ _ _ _ _ _ _ GS GS' (rd_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P)).
        -- unfold D; refine (seq_trans _ _ _ (seq_el _ dvar _) _).
           rewrite (el_dim (dcomp dvar delta) dvar r'), (dsubst_seq _ _ r' (dcomp_id_l (dcomp dvar delta))).
           apply dscons_seq, dcomp_id_l.
      * refine (rcof_trans _ _ _ (rcof_com_el_code t0 r1 r1' a' t' b' rho' delta dvar G' A1 delta1 Hr' Ha' Hc1) _).
        refine (rcof_trans _ _ _ (rcof_req _ _ (fun m => comp_eq_eval _ _ _ _ _ _ (seq_refl _) m dvar)) RC).
        intros [| k]; [exact (comp_eq_shift_eval _ _ _ _ G') | apply comp_eq_refl].
Qed.

(** So, with the layers read off the derivation at the line's identity
    point and the readbacks off the left side's composition, both sides'
    compositions read, up to the fuel, the reflections of one neutral
    composition: the left side's at its target, the right side's at a
    closure equal to it. *)
Corollary right_read0 l c A' rho rho' delta r r1 r' r1' a a' t t' b b' e :
  let D := dcomp dvar delta in
  cereg rho -> cereg rho' -> ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  dim_eqb (dsubst D r) (dsubst D r') = false -> decide [] (csubst D a) = false ->
  ccne (ceval c (cenv_shift dshift (cenv_shift dvar rho)) (dup D)) dvar e ->
  exists N, nterm N /\
    rcof (fun m => ceval (com (TEl c) r r' a t b) rho delta m dvar)
      (fun m => reflect m (TEl c) (cat (cenv_shift dvar rho) m) (dscons (dsubst D r') D) N) /\
    exists C rC dC, cereg rC /\ cteq l (TEl c) (cenv_shift dvar rho) (dscons (dsubst D r') D) C rC dC /\
      rcof (fun m => ceval (com A' r1 r1' a' t' b') rho' delta m dvar) (fun m => reflect m C (cat rC m) dC N).
Proof.
  intros D G G' P Hr Ha He.
  destruct (rcof_com_el_reflect c r r' a t b rho delta dvar G l A' rho' r1 r1' a' t' b' G' P e Hr Ha He)
    as (xb & f & Ts & Hb & Hf & HT & HL).
  destruct (el_line0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rd_PS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P)) as (R0 & D0).
  destruct (nlay_teq _ _ _ _ _ _ _ _ _ e (cereg_shift _ _ (rd_GS _ G)) (cereg_shift _ _ (rd_GS' _ G')) D0 He)
    as (n & Hn).
  destruct (right_read n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hr Ha He Hn (conj Hb (conj Hf HT)))
    as (C & rC & dC & GC & LC & RC).
  exists (com (TEl (unlift e)) (dsubst D r) (dsubst D r') (disj (faces (csubst D a))) Ts xb).
  split; [split; [intros [Hc | Hc]; discriminate | intros [Hc | (x & Hc)]; discriminate] |].
  split; [exact HL |]; exists C, rC, dC; split; [exact GC | split; [exact LC | exact RC]].
Qed.
