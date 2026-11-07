(** The weak glue ([wglue], ComGlue.v) in C4's gluing family (Gluing.v): given the fiber and the
    [unglue] glued and tied where their cofibrations hold, and the parts of the Glue type's clause,
    [wglue] is glued and tied to its value where the Kan predicate of gluing holds at the constant
    line of the base ([gl_wglue_at]). Part (n4e5d2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingWglueAt.v (CartesianCircle), [glued_wglue_eval].
    Departure: where the cofibration holds the fiber's first component is read at the Glue closure's
    [T], and elsewhere the term is [gglue_tm] at the clause's parts, with the [unglue]'s value read in
    the completeness model; the tie is GluingTieUnglue.v's [gtie_of_unglue].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingWglueHcom.
From Loquat.CartesianUniverses Require Import GluingGlueStage GluingKanGlueLine GluingTieUnglue NbeGlueEval NbeKanExt Presupposition GluingKanPathEnd.
Import ListNotations.

(** * A fiber's first component *)

Lemma gl_fiber_fst l T B F v E D Gamma Y X u c : cereg E -> creg c -> gty l T E D Gamma Y ->
  gl l (hfiber T B F v) E D Gamma X u c -> gl l T E D Gamma Y (fst u) (cfst c).
Proof.
  intros Gr Rc GY Hf.
  destruct (gl_fst_id _ _ _ _ _ _ _ _ _ Gr Rc Hf) as (T1 & H1).
  exact (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr GY H1).
Qed.

Lemma gtie_fiber_fst Gamma T B F v u c : has_ty [] Gamma u (hfiber T B F v) -> creg c ->
  gtie Gamma (hfiber T B F v) u c -> gtie Gamma T (fst u) (cfst c).
Proof.
  intros Tu Rc Y.
  exact (gtie_fst _ _ _ _ _ _ (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Tu)) Rc Y).
Qed.

(** * The weak glue *)

Section Wglue.
Variables (l : nat) (ac cc : cof) (Tc : ty) (Fc : tm) (Bc : ty) (H Bb G0 : tm) (rho : cenv) (delta : stage) (Delta : list ty)
  (T B : ty) (f h b g : tm) (PB : stage -> gtype) (EB : stage -> gterm) (PT : stage -> gtype) (ET : stage -> gterm)
  (PF : stage -> gtype) (EF : stage -> gterm).

Local Notation Es s := (cenv_shift s rho).
Local Notation Ds s := (dcomp s delta).
Local Notation a1 := (csubst delta ac).
Local Notation c1 := (csubst delta cc).
Local Notation Fib := (hfiber T B (equiv_fun f) b).
Local Notation Fibc := (hfiber Tc Bc (equiv_fun Fc) Bb).
Local Notation X := (TGlue a1 T f B).
Local Notation Xc := (TGlue ac Tc Fc Bc).
Local Notation hi := (hcom B d1 d0 (cor a1 c1) (wglue_tube a1 f h c1 g) b).
Local Notation hc := (hcom Bc d1 d0 (cor ac cc) (wglue_tube ac Fc H cc G0) Bb).
Local Notation hv := (ceval hc rho delta).
Local Notation u := (wglue a1 f B h b c1 g).
Local Notation v := (ceval (wglue ac Fc Bc H Bb cc G0) rho delta).
Local Notation Fv := (ceval Fc rho delta).

Hypotheses (G : cereg rho) (WG : wf_ty [] Delta X)
  (Hh : has_ty [a1] Delta h Fib)
  (Hg : has_ty [c1] Delta g X)
  (Ev : tm_eq [c1] Delta (unglue a1 f g) b B)
  (Eh : tm_eq [c1; a1] Delta h (glue_to_fiber a1 f g) Fib)
  (DB : forall s, glu l Bc (Es s) (Ds s) (PB s) (EB s))
  (DT : forall s, decide [] (csubst (Ds s) ac) = true -> glu l Tc (Es s) (Ds s) (PT s) (ET s))
  (DF : forall s, decide [] (csubst (Ds s) ac) = true -> glu l (equiv Tc Bc) (Es s) (Ds s) (PF s) (EF s))
  (Pa : gglue_parts ac Tc Fc Bc rho delta PB PT EF Delta a1 T f B)
  (Ty : tyof Xc rho delta Delta X) (RX : gty_rel Delta X Xc rho delta)
  (HG : cteq l Xc rho delta Xc rho delta)
  (HF : forall s, decide [] (csubst (Ds s) ac) = true -> forall x x',
     cper Tc (Es s) (Ds s) x x' ->
     cper Bc (Es s) (Ds s) (capp (cfst (ceval Fc (Es s) (Ds s))) x) (capp (cfst (ceval Fc (Es s) (Ds s))) x'))
  (Gh : forall s, Semantics.sat (Ds s) ac ->
     gl l Fibc (Es s) (Ds s) (dctx s Delta) (ty_dsubst s Fib) (tm_dsubst s h) (ceval H (Es s) (Ds s)))
  (Yh : forall s, Semantics.sat (Ds s) ac ->
     gtie (dctx s Delta) (ty_dsubst s Fib) (tm_dsubst s h) (ceval H (Es s) (Ds s)))
  (Gb : gl l Bc rho delta Delta B b (ceval Bb rho delta)) (Yb : gtie Delta B b (ceval Bb rho delta))
  (Pb : cper Bc rho delta (ceval Bb rho delta) (ceval Bb rho delta))
  (Gu : forall s, Semantics.sat (Ds s) cc ->
     gl l Bc (Es s) (Ds s) (dctx s Delta) (ty_dsubst s B) (tm_dsubst s (unglue a1 f g)) (ceval (unglue ac Fc G0) (Es s) (Ds s)))
  (Yu : forall s, Semantics.sat (Ds s) cc ->
     gtie (dctx s Delta) (ty_dsubst s B) (tm_dsubst s (unglue a1 f g)) (ceval (unglue ac Fc G0) (Es s) (Ds s)))
  (W : wt_hyps l Bc Bc Tc ac ac cc Fc Fc H H G0 G0 Bb rho rho delta)
  (K : forall s, ckan_at l (ty_dshift Bc) (ty_dshift Bc) (Es s) (Es s) (Ds s))
  (KG : gkan l (ty_dshift Bc) rho delta) (KT : gkan_tie (ty_dshift Bc) rho delta).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let Rv : creg v := creg_eval _ _ _ G.
Let K0 : ckan_at l (ty_dshift Bc) (ty_dshift Bc) rho rho delta :=
  ckan_at_ext _ _ _ _ _ _ _ _ _ (GS dvar) (GS dvar) G G (ceenv_shift_dvar _ G) (ceenv_shift_dvar _ G) (dcomp_id_l _) (K dvar).
Let Tb : has_ty [] Delta b B := gl_typed _ _ _ _ _ _ _ _ Gb.
Let Tu : has_ty [] Delta u X := has_ty_wglue _ _ _ _ _ _ _ _ _ _ WG Hh Tb Hg Ev Eh.
Let Hk := kan_ok_wglue _ _ _ _ _ _ _ _ _ _ WG Hh Tb Hg Ev Eh.

Let Ea s : decide [] (csubst (Ds s) ac) = true -> entails [] (csubst s a1).
Proof. intros Hs; rewrite csubst_comp; exact (decide_sound _ _ Hs). Qed.

Let GB : gty l Bc rho delta Delta B := gglue_parts_gty _ _ _ _ _ _ _ _ _ _ _ DB _ _ _ _ _ Pa.

Let Hfun s (Hs : decide [] (csubst (Ds s) ac) = true) :=
  gglue_parts_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s G WG Pa Hs.

Let RB : gty_rel Delta B Bc rho delta :=
  gty_rel_glue_base _ _ _ _ _ _ _ _ _ _ _ G (proj1 Pa) (proj1 (proj2 Pa)) RX (fun s Hs => proj1 (Hfun s Hs)).

Let Hc := gl_wglue_hcom l ac cc Tc Fc Bc H Bb G0 rho delta Delta T B f h b g G WG Hh Hg Ev Eh GB RB Gh Yh Gb Yb Pb Gu Yu W K0 KG KT.

Let Pv : cper Xc rho delta v v :=
  cper_wglue l ac ac cc cc Tc Bc Bc Fc Fc H H Bb Bb G0 G0 rho rho delta G G W (fun _ => iff_refl _) HG HF Pb K0 K.

Let Ph : cper Bc rho delta hv hv :=
  proj1 (wglue_hcom l ac ac cc cc Tc Bc Bc Fc Fc H H Bb Bb G0 G0 rho rho delta G G W (fun _ => iff_refl _) Pb K0).

Let BB : cteq l Bc rho delta Bc rho delta :=
  cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS _) (GS _) G G (ceenv_shift_dvar _ G) (dcomp_id_l _) (ceenv_shift_dvar _ G) (dcomp_id_l _) (proj1 W dvar).

(** The [unglue] of the value is the composition's, in the model. *)
Let beta : cper Bc rho delta (cunglue ac rho delta Fv v) hv.
Proof.
  rewrite wglue_unfold.
  refine (cper_unglue_glue l Bc rho delta ac ac Fc rho (fst H) hc rho hv G G G BB Ph (fun _ => eq_refl) _ _).
  - exact (wglue_fus l ac ac cc cc Tc Bc Bc Fc Fc H H Bb Bb G0 G0 rho rho delta G G W (fun _ => iff_refl _) Pb K).
  - intros s _; exact (cper_shift _ _ _ _ _ s G Ph).
Qed.

(** In the terms, too. *)
Let Thi : has_ty [] Delta hi B.
Proof.
  destruct Hk as (H1 & H2 & H3 & H4).
  pose proof (T_com _ _ _ d1 d0 _ _ _ H1 H2 H3 H4) as Hc0; rewrite ty_dsubst1_shift in Hc0; exact Hc0.
Qed.

Let Eun : tm_eq [] Delta (unglue a1 f u) hi B :=
  E_unglue_beta _ _ _ _ _ _ _ _ WG Thi (T_fst _ _ _ _ _ Hh) (wglue_fun_eq _ _ _ _ _ _ _ _ _ _ WG Hh Tb Hg Ev Eh).

(** Where the cofibration holds, the value is the fiber's first component, and so is the term. *)
Let fst_on s (Hs : decide [] (csubst (Ds s) ac) = true) :
  cper Tc (Es s) (Ds s) (cfst (ceval H (Es s) (Ds s))) (comp_shift s v).
Proof.
  pose proof (GS s) as GE.
  pose proof W as (_ & _ & Hf0 & _).
  pose proof (proj1 (cper_hfiber_parts _ _ _ _ _ _ _ _ GE (Hf0 s (proj1 (decide_csubst _ _) Hs)))) as P0.
  refine (cper_r_eq _ _ _ _ _ _ GE (creg_shift _ _ Rv) (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G)) _).
  refine (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) _ P0).
  rewrite wglue_unfold.
  exact (ccof_trans _ _ _ (ccof_sym _ _ (ccof_eval_fst _ _ _ GE)) (ccof_sym _ _ (ccof_glue_on _ _ _ _ _ GE Hs))).
Qed.

Let face s (Hs : decide [] (csubst (Ds s) ac) = true) :
  ty_eq [] (dctx s Delta) (ty_dsubst s X) (ty_dsubst s T) /\
  tm_eq [] (dctx s Delta) (tm_dsubst s u) (fst (tm_dsubst s h)) (ty_dsubst s T).
Proof.
  pose proof (has_ty_dsubst s _ _ _ Tu) as Tus.
  pose proof (TE_glue_face _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Tus) (Ea s Hs)) as Q.
  exact (conj Q (E_conv _ _ _ _ _ _ (E_glue_face _ _ _ _ _ _ _ _ Tus (Ea s Hs)) Q)).
Qed.

(** Glued, where the cofibration holds. *)
Let gl_on (Hon : decide [] (csubst delta ac) = true) : gl_one l Xc rho delta Delta X u v.
Proof.
  assert (Hs : decide [] (csubst (Ds dvar) ac) = true) by (rewrite (csubst_seq _ _ _ (dcomp_id_l _)); exact Hon).
  pose proof (GS dvar) as GE.
  pose proof (gl_fiber_fst _ _ _ _ _ _ _ _ _ _ _ _ GE (creg_eval _ _ _ GE)
    (gglue_parts_part _ _ _ _ _ _ _ _ _ _ _ G DT _ _ _ _ _ dvar Pa Hs) (Gh dvar (proj1 (decide_csubst _ _) Hs))) as G1.
  destruct (face dvar Hs) as (Q & E1).
  pose proof (gl_one_of_gl _ _ _ _ _ _ _ _ GE (creg_fst _ (creg_eval _ _ _ GE)) G1) as O.
  destruct O as (P0 & E0 & D0 & He).
  pose proof (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ GE (fst_on dvar Hs) D0 (ex_intro _ P0 (ex_intro _ E0 (conj D0 He)))) as He1.
  pose proof (gl_one_conv _ _ _ _ _ _ _ _ _ _ GE (ex_intro _ P0 (ex_intro _ E0 (conj D0 He1))) (TE_sym _ _ _ _ Q) (E_sym _ _ _ _ _ E1)) as O1.
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in O1.
  pose proof (gl_one_ext _ _ _ _ _ _ _ _ _ _ _ GE G (ceenv_shift_dvar _ G) (dcomp_id_l _) Rv (comp_eq_shift_dvar _ Rv) O1) as (P2 & E2 & D2 & He2).
  exists P2, E2; split; [exact (glu_glue_on _ _ _ _ _ _ _ _ _ _ Hon D2) | exact He2].
Qed.

(** Glued, elsewhere: at the clause's parts, its [unglue] is the composition's. *)
Let gl_off (Hoff : decide [] (csubst delta ac) = false) : gl_one l Xc rho delta Delta X u v.
Proof.
  exists (gglue_ty ac Tc Fc Bc rho delta PB PT EF), (gglue_tm ac Tc Fc Bc rho delta PB EB PT EF).
  split; [exact (glu_glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hoff DB DT DF (gty_same_refl _) (gtm_same_refl _)) |].
  split; [exact (conj Rv (conj Tu Ty)) |].
  exists a1, T, f, B; split; [exact (TE_refl _ _ _ WG) | split; [exact Pa |]].
  pose proof (proj1 Hc) as O; pose proof O as (P0 & E0 & D0 & _).
  pose proof (gl_one_along _ _ _ _ _ _ _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G beta) D0 O) as He.
  pose proof (gl_one_conv _ _ _ _ _ _ _ _ _ _ G (ex_intro _ P0 (ex_intro _ E0 (conj D0 He)))
    (TE_refl _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ (tm_eq_ty_refl _ _ _ _ Eun)))) (E_sym _ _ _ _ _ Eun)) as (P1 & E1 & D1 & He1).
  pose proof (glu_ext _ _ _ _ _ _ _ _ G (GS dvar) (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ (dcomp_id_l _)) D1) as D2.
  exact (proj1 (proj2 (glu_irrel _ _ _ _ _ _ _ _ D2 (DB dvar) (GS dvar)) _ _ _ _) He1).
Qed.

(** The tie, where the cofibration holds. *)
Let tie_on s (Hs : decide [] (csubst (Ds s) ac) = true) :
  gtie (dctx s Delta) (ty_dsubst s T) (tm_dsubst s u) (comp_shift s v).
Proof.
  pose proof (GS s) as GE.
  destruct (face s Hs) as (Q & E1).
  pose proof (Yh s (proj1 (decide_csubst _ _) Hs)) as Y0.
  pose proof (gl_typed _ _ _ _ _ _ _ _ (Gh s (proj1 (decide_csubst _ _) Hs))) as Th.
  rewrite ty_dsubst_hfiber in Y0, Th.
  pose proof (gtie_fiber_fst _ _ _ _ _ _ _ Th (creg_eval _ _ _ GE) Y0) as Y1.
  pose proof (gtie_conv _ _ _ _ _ _ (TE_sym _ _ _ _ Q) (E_sym _ _ _ _ _ E1) Y1) as Y2.
  pose proof (gty_rel_dsubst s _ _ _ _ _ G RX) as Rs.
  pose proof (gtie_along _ _ _ _ _ _ _ _ GE Rs (proj2 (cper_glue_on _ _ _ _ _ _ _ _ GE Hs) (fst_on s Hs)) Y2) as Y3.
  exact (gtie_ty _ _ _ _ _ Q Y3).
Qed.

(** [wglue] is glued and tied to its value. *)
Theorem gl_wglue_at : gl_one l Xc rho delta Delta X u v /\ gtie Delta X u v.
Proof.
  split.
  - pose proof gl_on as On; pose proof gl_off as Off.
    destruct (decide [] (csubst delta ac)); [exact (On eq_refl) | exact (Off eq_refl)].
  - refine (gtie_of_unglue _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Rv Tu (TE_refl _ _ _ WG) (proj1 Pa) (proj1 (proj2 Pa))
      (fun s Hs => proj2 (Hfun s Hs)) RX Pv tie_on _).
    exact (gtie_conv _ _ _ _ _ _ (TE_refl _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ (tm_eq_ty_refl _ _ _ _ Eun)))) (E_sym _ _ _ _ _ Eun)
      (gtie_along _ _ _ _ _ _ _ _ G RB (cper_sym _ _ _ _ _ G beta) (proj2 Hc))).
Qed.

End Wglue.

(** * Examples *)

(** At the booleans, a tie of a fiber's element ties its first component. *)
Example gtie_fiber_fst_bool Gamma F v u c : has_ty [] Gamma u (hfiber TBool TBool F v) -> creg c ->
  gtie Gamma (hfiber TBool TBool F v) u c -> gtie Gamma TBool (fst u) (cfst c).
Proof. apply gtie_fiber_fst. Qed.
