(** The rule of [s1ind] in C4's semantic judgments (GluingSemantic.v), under a glued
    substitution, where the scrutinee reads at the identity stage a normal form it is
    related to, at every motive. At [base] the [s1ind] is glued as its branch at [base]
    ([E_s1ind_base]), at [loop] at a variable as its branch at [loop] there
    ([E_s1ind_loop]), and at a neutral it is the reflection of the [s1ind] of the
    readbacks, the branch at [loop] read back at a fresh dimension. A stuck composition
    at the circle is the part left, (n4d7b3) of C4's Norm; this is part (n4d7b2)
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingS1indNf.v (CartesianCircle), and C4's
    GluingIf.v for the neutral case. Departures: computations stand where C3 reads a
    value at each fuel, so that no case at fuel [0] arises, and an [s1ind] is related
    to the branch it reads by the completeness model ([s1ind_stage_loop_l],
    [cper_s1ind_base]), which the relation's move along closures asks.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingS1indBranch, CartesianUniverses.GluingParts,
    CartesianUniverses.GluingPathParts, CartesianUniverses.GluingReflect,
    CartesianUniverses.GluingReflectPath, CartesianUniverses.GluingWeaken,
    CartesianUniverses.GluingEquivFun, CartesianUniverses.NbeSemS1,
    CartesianUniverses.NbeSemS1indLoop,
    CartesianUniverses.NbeFundamentalEnv, CartesianUniverses.NbePlam,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeSubst,
    CartesianUniverses.ContextLaws, CartesianUniverses.DimStability,
    CartesianUniverses.Functionality, CartesianUniverses.Presupposition,
    CartesianUniverses.SyntaxLaws, CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Stages.
From Loquat.CartesianUniverses Require Export GluingS1indBranch.
From Loquat.CartesianUniverses Require Import ContextLaws DimStability Functionality GluingEquivFun
  GluingParts GluingPathParts GluingReflect GluingReflectPath GluingWeaken NbeFundamentalEnv NbePlam
  NbeSemS1 NbeSemS1indLoop NbeShiftLaws NbeSubst Presupposition SyntaxLaws.
Import ListNotations.

Section S1ind.
  Variables (phi : list cof) (Gamma : list ty) (C : ty) (b l x : tm).
  Hypotheses (HC : wf_ty phi (TS1 :: Gamma) C) (Tb : has_ty phi Gamma b (ty_subst1 tbase C))
    (Tl : has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
    (Tl0 : tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C))
    (Tl1 : tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C)) (Tx : has_ty phi Gamma x TS1)
    (IC : gsem_ty phi (TS1 :: Gamma) C) (Ib : gsem_tm phi Gamma b (ty_subst1 tbase C))
    (Il : gsem_tm (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
    (Ix : gsem_tm phi Gamma x TS1).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
  Local Notation b' := (tm_subst tau (tm_dsubst delta b)).
  Local Notation l' := (tm_subst (dlift tau) (tm_dsubst (dup delta) l)).
  Local Notation x' := (tm_subst tau (tm_dsubst delta x)).
  Local Notation X := (ceval x rho delta).
  Local Notation W := (ceval (plam l) rho delta).
  Local Notation c := (ceval (s1ind C b l x) rho delta).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 Hg)).
  Let HG : wf_ctx phi Gamma := proj1 (proj2 Hg).
  Let RX : creg X := creg_eval x _ delta Gr.
  Let Px : cper TS1 rho delta X X := genv_tm_cper _ _ _ _ _ _ _ _ Tx Hg.

  Lemma gs1ind_wf : wf_ty [] (TS1 :: Delta) C0.
  Proof.
    pose proof (genv_wf_ty _ _ _ _ _ _ (genv_motive_s1 _ _ _ _ _ _ Hg) _ HC) as H.
    rewrite ty_motive_eq in H; exact H.
  Qed.

  Lemma gs1ind_has_ty : has_ty [] Delta (s1ind C0 b' l' x') (ty_subst1 x' C0).
  Proof.
    pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ (T_s1ind _ _ _ _ _ _ HC Tb Tl Tl0 Tl1 Tx)) as H.
    rewrite ty_inst_subst1 in H; exact H.
  Qed.

  (** A scrutinee equal to a term that selects a branch: the [s1ind] is glued as the
      branch, along its computation rule. *)
  Lemma gs1ind_sel t v k L P E : tm_eq [] Delta x' t TS1 ->
    (has_ty [] Delta (s1ind C0 b' l' t) (ty_subst1 t C0) ->
     tm_eq [] Delta (s1ind C0 b' l' t) v (ty_subst1 t C0)) ->
    gl k (ty_subst1 x C) rho delta Delta (ty_subst1 t C0) v c ->
    glu L (ty_subst1 x C) rho delta P E ->
    E Delta (ty_subst1 x' C0) (s1ind C0 b' l' x') c.
  Proof.
    intros Eu Hred G D.
    pose proof gs1ind_has_ty as Hs.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD gs1ind_wf (proj1 (tm_eq_has_ty _ _ _ _ _ Eu)) Eu) as Ty.
    destruct (s1ind_inv _ _ _ _ _ _ _ Hs) as (_ & Hb' & Hl' & _).
    assert (Es : tm_eq [] Delta (s1ind C0 b' l' x') (s1ind C0 b' l' t) (ty_subst1 x' C0))
      by exact (E_s1ind _ _ _ _ _ _ _ _ _ _ Hs (TE_refl _ _ _ gs1ind_wf) (Typing.E_refl _ _ _ _ Hb')
        (Typing.E_refl _ _ _ _ Hl') Eu).
    pose proof (E_conv _ _ _ _ _ _ Es Ty) as Es'.
    pose proof (E_trans _ _ _ _ _ _ Es' (Hred (proj2 (tm_eq_has_ty _ _ _ _ _ Es')))) as Er.
    pose proof (gl_conv _ _ _ _ _ _ _ _ _ _ Gr G (TE_sym _ _ _ _ Ty) (E_sym _ _ _ _ _ Er)) as G'.
    exact (gl_self _ _ _ _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) D G').
  Qed.

  (** A scrutinee reading [base]. *)
  Lemma gs1ind_base L P E : crnf X tbase -> nf_of Delta TS1 x' tbase ->
    glu L (ty_subst1 x C) rho delta P E -> E Delta (ty_subst1 x' C0) (s1ind C0 b' l' x') c.
  Proof.
    intros Hc Nu D.
    assert (Hall : forall s, crnf (comp_shift s X) tbase)
      by (intros s; exact (s1_sel_stab _ _ _ _ Gr Px Hc (or_introl eq_refl) s)).
    pose proof (cper_base_eval _ delta _ Gr RX Hall) as Hx0.
    destruct (genv_family_lvl _ _ _ _ HC) as (k & Hk).
    pose proof (cereg_ccons _ _ RX Gr) as Gc.
    pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ Gr Gc Gr (cteq_sym _ _ _ _ _ _ _ Gc Gr (Hk _ _ _ _ tbase _ Hg Hx0))
      (Hk _ _ _ _ x _ Hg Px)) as CT.
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gr CT) (genv_tm_cper _ _ _ _ _ _ _ _ Tb Hg)) as Pb.
    pose proof (cper_s1ind_base _ _ _ C b l x _ _ Gr Gr Hall Pb) as Pc.
    pose proof (gsem_ty_subst1 _ _ _ _ _ (W_s1 _ _ HG) HC (T_base _ _ HG) (gsem_W_s1 _ _) IC (gsem_T_base _ _)) as IT.
    destruct (gsem_tm_inst _ _ _ _ IT Ib _ _ _ _ Hg) as (lb & Gb).
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr CT (cper_sym _ _ _ _ _ Gr Pc) Gb) as G.
    rewrite ty_inst_subst1 in G; cbn [tm_dsubst tm_subst] in G.
    exact (gs1ind_sel _ _ _ _ _ _ (nf_of_s1_base _ _ Nu) (fun H => E_s1ind_base _ _ _ _ _ H) G D).
  Qed.

  (** Where the scrutinee reads [loop] at [j], the [s1ind] is related to the branch at
      [loop] applied at [j]. *)
  Lemma gs1ind_read_loop j : (forall s, crnf (comp_shift s X) (s1nf (s j))) ->
    cper (ty_subst1 x C) rho delta c (cpapp W (dvar j)).
  Proof.
    intros Hc.
    pose proof Hg as (Hs & _ & _ & _ & Hp & _).
    destruct (proj2 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ HC))) as (lC & HCl).
    pose proof (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ (wf_ty_dshift _ _ _ HC))) as HCd.
    pose proof (fun s => crnf_ext _ _ _ (comp_eq_shift s _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ RX))) (Hc s)) as Hc'.
    pose proof (s1ind_stage_loop_l phi Gamma C b b l l x x lC HCl HCd
      (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tb)) (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tl))
      (csem_tm_eq_of _ _ _ _ _ Tl0) (csem_tm_eq_of _ _ _ _ _ Tl1) (csem_tm_eq_of _ _ _ _ _ (Typing.E_refl _ _ _ _ Tx))
      delta var var rho rho Hs Gr Gr Hp dvar j) as H.
    assert (Eu : ty_subst (up var) C = C).
    { rewrite <- (ty_subst_id C) at 2; apply ty_subst_ext; intros [| n]; reflexivity. }
    assert (El : tm_subst (dlift var) l = l).
    { rewrite <- (tm_subst_id l) at 2; apply tm_subst_ext; intros n; reflexivity. }
    rewrite Eu, El, !tm_subst_id in H.
    specialize (H Hc').
    pose proof (cereg_shift dvar _ Gr) as Gs.
    refine (cper_ext _ _ _ _ _ _ _ Gr (comp_eq_shift_dvar _ (creg_eval _ _ _ Gr))
      (comp_eq_papp _ _ _ (comp_eq_shift_dvar _ (creg_eval _ _ _ Gr))) (creg_eval _ _ _ Gr)
      (creg_papp _ _ (creg_eval _ _ _ Gr)) _).
    exact (cper_eenv _ _ _ _ _ _ _ Gs Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l _) H).
  Qed.

  (** A scrutinee reading [loop] at a variable. *)
  Lemma gs1ind_loop j L P E : crnf X (tloop (dvar j)) -> nf_of Delta TS1 x' (tloop (dvar j)) ->
    glu L (ty_subst1 x C) rho delta P E -> E Delta (ty_subst1 x' C0) (s1ind C0 b' l' x') c.
  Proof.
    intros Hc Nu D.
    assert (Hall : forall s, crnf (comp_shift s X) (s1nf (s j))).
    { intros s; exact (s1_sel_stab _ _ _ _ Gr Px Hc (or_intror (ex_intro _ (dvar j) eq_refl)) s). }
    pose proof (genv_line (dvar j) _ _ _ _ _ _ Hg) as Hl.
    pose proof Hl as (_ & HG' & _).
    set (Lx := ceval (tloop (dvar 0)) rho (dscons (dvar j) delta)).
    assert (RL : creg Lx) by apply creg_eval, Gr.
    pose proof (cper_loop_at rho delta Lx X (dvar j) Gr RL RX
      (fun s => proj1 (cs1_loop_at Lx (dvar j) (fun m s => eq_refl) s)) Hall) as HLx.
    (* The branch's type at [j] is the motive at the scrutinee. *)
    destruct (cteq_loop_line _ _ _ _ _ _ C (dvar j) HC Hg) as (k1 & C1).
    destruct (genv_family_lvl _ _ _ _ HC) as (k2 & Hk).
    pose proof (Hk _ _ _ _ x _ Hg HLx) as C2.
    pose proof (cereg_ccons _ _ RL Gr) as Gx.
    pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ Gr Gx Gr (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l k1 k2) C1)
      (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r k1 k2) C2)) as CT.
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gr CT) (genv_tm_cper _ _ _ _ _ _ _ _ Tl Hl)) as Pl.
    (* The [s1ind] is related to the branch there. *)
    pose proof (gs1ind_read_loop j Hall) as Pc.
    pose proof (cper_r_ccof _ _ _ _ _ _ Gr (creg_eval l _ _ Gr) (ccof_papp_plam l rho delta (dvar j) Gr) Pc) as Pc'.
    (* The branch, glued at its type. *)
    pose proof (wf_ty_dshift _ _ _ HC) as HC'; cbn [map] in HC'.
    pose proof (gsem_ty_subst1 _ _ _ _ _ (W_s1 _ _ HG') HC' (T_loop _ _ (dvar 0) HG') (gsem_W_s1 _ _)
      (gsem_ty_dshift _ _ _ HC IC) (gsem_T_loop _ _ _)) as IT.
    destruct (gsem_tm_inst _ _ _ _ IT Il _ _ _ _ Hl) as (lv & Gv).
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr CT (cper_sym _ _ _ _ _ Gr Pc') Gv) as G.
    (* The instance's type and term. *)
    assert (ET : ty_subst tau (ty_dsubst (dscons (dvar j) delta) (ty_subst1 (tloop (dvar 0)) (ty_dshift C))) =
      ty_subst1 (tloop (dvar j)) C0).
    { rewrite ty_inst_subst1; cbn [tm_dsubst tm_subst dsubst dscons]; f_equal.
      unfold ty_dshift; rewrite ty_dsubst_comp; f_equal; apply ty_dsubst_ext, Stages.dshift_seq. }
    rewrite ET, <- tm_line_inst in G.
    exact (gs1ind_sel _ _ _ _ _ _ (nf_of_s1_loop _ _ _ Nu) (fun H => E_s1ind_loop _ _ _ _ _ _ H) G D).
  Qed.

  (** A neutral scrutinee: the [s1ind] of the readbacks, reflected. *)
  Lemma gs1ind_ne e L P E : ~ s1sel e -> crnf X e -> gs1_head e -> nf_of Delta TS1 x' e ->
    glu L (ty_subst1 x C) rho delta P E -> E Delta (ty_subst1 x' C0) (s1ind C0 b' l' x') c.
  Proof.
    intros He Ct Hh Nu D.
    pose proof (nf_of_s1_ne _ _ _ Nu He Hh) as Hne.
    pose proof (crnf_ext _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ RX)) Ct) as Hb.
    destruct IC as (lC & ICl).
    (* The motive's normal type. *)
    pose proof (ICl _ _ _ _ (genv_motive_s1 _ _ _ _ _ _ Hg)) as Hm.
    rewrite ty_motive_eq in Hm.
    pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ (cper_vvar0 _ delta (cereg_ren S _ (cereg_shift dvar _ Gr)))))
      (cereg_ren S _ (cereg_shift dvar _ Gr))) as Gm.
    destruct (gty_at _ _ _ _ _ _ Gm Hm) as (Pm & Em & Dm & Hpm).
    destruct (glu_tyof _ _ _ _ _ _ _ Dm Gm _ _ Hpm) as (TC & Rm & Nm & _).
    (* The branches' normal forms, and the [s1ind]'s reading. *)
    destruct (gl_branch_const _ _ _ _ _ _ _ _ _ _ (W_s1 _ _ HG) HC (T_base _ _ HG) Tb (gsem_W_s1 _ _)
      (ex_intro _ lC ICl) (gsem_T_base _ _) Ib Hg eq_refl
      (cper_base_eval _ _ _ Gr creg_vbase (fun s => crnf_vbase s))) as (tb & H1 & N1).
    destruct (gl_loop_branch _ _ _ _ _ _ _ _ HC Tl (ex_intro _ lC ICl) Il Hg) as (tl & H2 & N2).
    pose proof (no_s1ind _ _ _ _ _ _ _ _ _ gs1ind_has_ty Nm Hne N1 N2) as Hn.
    pose proof (rcof_s1ind_ne C b l x rho delta dvar e TC tb tl Gr He Hb Rm H1 H2) as Rc.
    (* Reflection, at the motive's closure under the scrutinee. *)
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_s1 _ _) Ix _ _ _ _ Hg) as (lu & Gu).
    pose proof (ICl _ _ _ _ (genv_cons _ _ _ _ _ _ _ _ _ _ Hg (W_s1 _ _ HG) Px
      (genv_tm_tie _ _ _ _ _ _ _ _ Tx Hg) Gu)) as Hu.
    rewrite <- ty_subst1_up in Hu.
    pose proof (cereg_ccons _ _ RX Gr) as Gc.
    destruct (gty_at _ _ _ _ _ _ Gc Hu) as (P1 & E1 & D1 & Hp1).
    pose proof (cereg_ccons _ _ (creg_shift dvar _ RX) (cereg_shift dvar _ Gr)) as Gs.
    pose proof (ceenv_ccons _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ RX))
      (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))) as Es.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Sd.
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ (T_s1ind _ _ _ _ _ _ HC Tb Tl Tl0 Tl1 Tx) Hg) as Pc.
    destruct (genv_family_at _ _ _ _ _ _ _ _ _ HC Tx Hg) as (k & C2).
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gc (cteq_sym _ _ _ _ _ _ _ Gc Gr C2)) Pc) as Pc1.
    pose proof (glu_reflect _ _ _ _ _ _ _ _ _ _ _ (glu_ext _ _ _ _ _ _ _ _ Gc Gs Es Sd D1) Gs Hp1 Hn
      (cper_eenv _ _ _ _ _ _ _ Gc Gs Es Sd Pc1) Rc) as Hr.
    exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gr C2 Pc D1 D Hr).
  Qed.

  (** At a scrutinee reading any normal form that a clause of the circle holds. *)
  Theorem gs1ind_nf t L P E : crnf X t -> gs1_head t -> nf_of Delta TS1 x' t ->
    glu L (ty_subst1 x C) rho delta P E -> E Delta (ty_subst1 x' C0) (s1ind C0 b' l' x') c.
  Proof.
    intros Ht Hh Nu D.
    assert (Hk : s1sel t \/ ~ s1sel t).
    { unfold s1sel; destruct t; try (right; intros [H | (j & H)]; discriminate);
        try (left; left; reflexivity); destruct d; try (left; right; eexists; reflexivity);
        right; intros [H | (j & H)]; discriminate. }
    destruct Hk as [[-> | (j & ->)] | Hk].
    - exact (gs1ind_base _ _ _ Ht Nu D).
    - exact (gs1ind_loop _ _ _ _ Ht Nu D).
    - exact (gs1ind_ne _ _ _ _ Hk Ht Hh Nu D).
  Qed.
End S1ind.

(** * Examples *)

(** [s1ind] at [base] with constant branches is glued in the empty context. *)
Example gs1_s1ind_base rho : cereg rho ->
  gs1 [] (s1ind TS1 tbase tbase tbase) (ceval (s1ind TS1 tbase tbase tbase) rho dvar).
Proof.
  intros Gr; pose proof (C_nil []) as Hc.
  assert (HC : wf_ty [] [TS1] TS1) by (apply W_s1; constructor; [exact Hc | apply W_s1, Hc]).
  assert (Tb : has_ty [] [] tbase TS1) by (apply T_base, Hc).
  assert (El : tm_eq [] [] tbase tbase TS1) by exact (Typing.E_refl _ _ _ _ Tb).
  assert (D : glu 0 TS1 rho dvar (tyof TS1 rho dvar)
      (fun Gamma T u c => gbase TS1 rho dvar Gamma T u c /\ gs1 Gamma u c))
    by (apply glu_s1; [apply gty_same_refl | apply gtm_same_refl]).
  refine (proj2 (gs1ind_nf [] [] TS1 tbase tbase tbase HC Tb Tb El El Tb (gsem_W_s1 _ _) (gsem_T_base _ _)
    (gsem_T_base _ _) (gsem_T_base _ _) [] var rho dvar (genv_nil _ Gr) tbase 0 _ _ _ I
    (nf_base _ _ El) D)).
  exists 1; intros [| m] Hm; [inversion Hm | reflexivity].
Qed.
