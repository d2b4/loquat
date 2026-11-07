(** The line of the composition that [s1ind] reads at a stuck composition in the circle
    ([s1ind_comt], NbeHcomS1ind.v), in C4's gluing family (Gluing.v): the motive at the filler
    of the scrutinee's tube and base, under their environment ([cs1env]). The filler glued at the
    line's generic point (GluingS1indFill.v's premises, by GluingKanStage.v's [gfill_gl]) extends
    the motive's glued substitution there ([genv_s1line]); the line is equal in the model to the
    motive at that substitution's environment, at every renaming and stage ([s1line_cteq]), by
    the motive's semantic judgment at the line's dimensions. So the line is valid
    ([s1line_valid]), related to its instance ([s1line_rel]) and, for a glued motive, glued at
    every point ([s1line_glued]): the parts of the Kan predicate's premises ([gcom_prem]) that
    read the line. Part (n4d7b3b2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after C3's GluingS1indLine.v ([glued_ty_s1ind_line], CartesianCircle),
    which glues the line at its generic point through the order on substitutions; here the line
    is crossed to the motive along the completeness model's equality of closures, at every
    renaming and stage, since validity and the relation to the instance read it there.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingS1indFill.
From Loquat.CartesianUniverses Require Import GluingKanLeaves GluingKanMotiveValidPi NbeCsemSubst KanTyping
  NbeSbS1 GluingKanTieValid NbeSemComplete.
Import ListNotations.

(** * The line as a substitution *)

(** The line of [s1ind_comt] at a motive read at the stage [δ]: the motive under the stage
    [dshift ∘ δ], with the filler for its variable and the environment's variables past
    [s1ind_comt]'s four. *)
Lemma s1ind_line_subst F delta C :
  ty_subst1 F (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta C)))
  = ty_subst (scons F (fun k => var (4 + k))) (ty_dsubst (dcomp dshift delta) C).
Proof.
  unfold ty_subst1, ty_dshift; rewrite ty_dsubst_ren, ty_dsubst_comp, ty_subst_ren.
  apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

(** The line's instance: the motive's instance under the filler of the term's parts. *)
Lemma s1ind_line_inst Fi tau delta C :
  ty_subst (scons Fi (fun n => tm_ren (fun k => k) (tm_dsubst dshift (tau n)))) (ty_dsubst (dcomp dshift delta) C)
  = ty_subst1 Fi (ty_dshift (ty_subst (up tau) (ty_dsubst delta C))).
Proof.
  unfold ty_subst1, ty_dshift; rewrite ty_dsubst_subst, ty_dsubst_comp, ty_subst_comp.
  apply ty_subst_ext; intros [| n]; cbn; [reflexivity |].
  rewrite tm_ren_id, tm_dsubst_ren, tm_subst_ren; symmetry; apply tm_subst_id.
Qed.

Section Line.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (tau : nat -> tm) (delta : stage)
  (Delta : list ty) (u : tm) (X wb wl : comp) (rho : cenv) (r r' : dim) (a : cof) (t b : tm).
Hypotheses (HC : wf_ty phi (TS1 :: Gamma) C) (Hg : genv phi Gamma Delta tau rho delta)
  (RX : creg X) (Rb : creg wb) (Rl : creg wl)
  (Hc : chcom X r r' a) (Y : gtie Delta TS1 u X)
  (Ha : decide [] a = false) (Hu : tm_eq [] Delta u (com TS1 r r' a t b) TS1)
  (HK : kan_ok [] Delta TS1 r r' a t b)
  (Ht : forall theta, decide [] (csubst theta (cshift a)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (comp_shift theta (chtube X)))
  (Hb : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase X))).

Local Notation env := (cs1env X wb wl rho).
Local Notation E1 := (cenv_shift dshift env).
Local Notation D1 := (dup dvar).
Local Notation F := (fill TS1 r a (papp (var 1) (dvar 0)) (var 0)).
Local Notation Fv := (ceval F E1 D1).
Local Notation Fi := (fill TS1 r a t b).
Local Notation zeta := (dcomp dshift delta).
Local Notation R1 := (ccons Fv (cenv_shift dshift rho)).
Local Notation L := (ty_subst1 F (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta C)))).
Local Notation A' := (ty_subst1 Fi (ty_dshift (ty_subst (up tau) (ty_dsubst delta C)))).

Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 Hg)).
Let G : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
Let E : cereg env := cereg_cs1env _ _ _ _ RX Rb Rl G.
Let GE1 : cereg E1 := cereg_shift _ _ E.
Let GR1 : cereg R1 := cereg_ccons _ _ (creg_eval _ _ _ GE1) (cereg_shift _ _ G).

(** The filler at the line's generic point, related to itself. *)
Lemma s1line_fill_self : cper TS1 E1 D1 Fv Fv.
Proof.
  exact (proj1 (fill_s1 X wb wl (chtube X) (chbase X) wb wl rho rho r a a G G RX
    (proj1 (creg_tube_base _ RX)) (proj2 (creg_tube_base _ RX)) Rb Rb Rl Rl
    (stuck_self Delta u X r r' a HD RX Hc Y) dshift (dvar 0))).
Qed.

(** The motive's glued substitution extended by the filler, at the line's generic point. *)
Lemma genv_s1line : genv phi (TS1 :: Gamma) (dshift_ctx Delta)
  (scons Fi (fun n => tm_ren (fun k => k) (tm_dsubst dshift (tau n))))
  (ccons Fv (cenv_ren (fun k => k) (cenv_shift dshift rho))) zeta.
Proof.
  pose proof (genv_stage dshift _ _ _ _ _ _ Hg) as Hg1.
  pose proof Hg1 as (_ & HG & _ & G1 & _).
  pose proof (gcom_prem_s1 Delta u X wb wl rho r r' a t b 0 HD G RX Rb Rl Hc Y Ha Hu HK Ht Hb) as P.
  pose proof (gfill_gl _ _ _ _ _ _ _ _ _ _ _ _ _ E P (fun s => gkan_s1 _ _ _ (cereg_shift _ _ GE1))) as Gf.
  pose proof (gfill_tie _ _ _ _ _ _ _ _ _ _ _ _ _ E P) as Yf.
  rewrite dsubst_id, csubst_id in Gf, Yf; cbn [ty_dsubst] in Gf.
  rewrite <- dctx_dshift in Gf, Yf.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GE1 G1 (cteq_s1 0 _ _ _ zeta)) s1line_fill_self) as Pf.
  apply (genv_cons _ _ _ _ _ _ _ _ _ 0 Hg1 (W_s1 _ _ HG) Pf); cbn [ty_dsubst ty_subst].
  - exact Yf.
  - exact (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ E) G1 (cteq_s1 0 _ _ _ _) Pf Gf).
Qed.

(** * The line in the model *)

(** The line equal to the motive at the extended environment, at every renaming and stage. *)
Theorem s1line_cteq : exists k, forall l, k <= l -> forall xi s,
  cteq l L (cenv_ren xi (cenv_shift s E1)) (dcomp s D1) C (cenv_ren xi (cenv_shift s R1)) (dcomp s zeta).
Proof.
  pose proof (genv_stage dshift _ _ _ _ _ _ Hg) as (Hs1 & _).
  pose proof Hg as (Hs & HG & _ & _ & Hp & _).
  destruct (csem_of_wf _ _ (wf_ty_inst _ _ _ _ HC Hs1)) as (HGc & k & Kl).
  exists k; intros l Hl xi s.
  set (Er := cenv_ren xi (cenv_shift s E1)).
  set (d' := dcomp s D1).
  set (Et := cenv_ren xi (cenv_shift s (cenv_shift dshift rho))).
  assert (GEr : cereg Er) by (apply cereg_ren, cereg_shift, GE1).
  assert (GEt : cereg Et) by (apply cereg_ren, cereg_shift, cereg_shift, G).
  assert (RF : creg (ceval F Er d')) by (apply creg_eval, GEr).
  assert (GRr : cereg (ccons (ceval F Er d') Et)) by (apply cereg_ccons; assumption).
  (* The tail: the motive's environment at the line's dimensions. *)
  assert (P0 : csub_per (dctx zeta Gamma) d' var Et var Et).
  { destruct (csem_kripke _ _ _ _ _ _ _ xi (dcomp s dshift) (csem_ctx_of _ _ HG) Hs G G Hp) as (_ & G2 & _ & P2).
    assert (Q : ceenv (cenv_ren xi (cenv_shift (dcomp s dshift) rho)) Et)
      by exact (ceenv_ren xi _ _ (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G))).
    pose proof (csub_per_ext _ _ _ _ _ _ _ _ _ G2 GEt G2 GEt Q Q (seq_refl _) P2) as P3.
    refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (csub_per_dsubst _ _ d' zeta _ _ _ _ GEt GEt _ P3));
      [intros n; reflexivity | intros n; reflexivity |].
    intros n; unfold dcomp, d'; cbn; rewrite <- !dsubst_dcomp; reflexivity. }
  assert (Hsub : csub_per (TS1 :: dctx zeta Gamma) d' (scons F (fun k => var (4 + k))) Er var (ccons (ceval F Er d') Et)).
  { split.
    - pose proof (csub_per_wk _ _ _ _ _ _ (Er 3) (ceval F Er d') GEt GEt (GEr 3) RF P0) as P1.
      pose proof (csub_per_wk_l _ _ _ _ _ _ (Er 2) (cereg_ccons _ _ (GEr 3) GEt) (cereg_ccons _ _ RF GEt) (GEr 2) P1) as P2.
      pose proof (csub_per_wk_l _ _ _ _ _ _ (Er 1) (cereg_ccons _ _ (GEr 2) (cereg_ccons _ _ (GEr 3) GEt))
        (cereg_ccons _ _ RF GEt) (GEr 1) P2) as P3.
      pose proof (csub_per_wk_l _ _ _ _ _ _ (Er 0)
        (cereg_ccons _ _ (GEr 1) (cereg_ccons _ _ (GEr 2) (cereg_ccons _ _ (GEr 3) GEt)))
        (cereg_ccons _ _ RF GEt) (GEr 0) P3) as P4.
      refine (csub_per_ext _ _ _ _ _ _ _ _ _ _ GEr GRr GRr _ (ceenv_refl _) (seq_refl _) P4);
        [repeat apply cereg_ccons; auto |].
      intros [| [| [| [| n]]]]; apply comp_eq_refl.
    - cbn [ty_subst scons]; refine (cper_r_ccof _ _ _ _ _ _ GEr (creg_eval _ _ _ GRr) (ccof_sym _ _ (ccof_var 0 _ d' GRr)) _).
      pose proof (cper_kripke 0 _ _ _ xi s _ _ _ _ _ GE1 GEr (cteq_s1 0 _ _ Er d') s1line_fill_self) as Pk.
      exact (cper_ext _ _ _ _ _ _ _ GEr (comp_eq_eval_kripke _ _ _ _ _ GE1) (comp_eq_eval_kripke _ _ _ _ _ GE1) RF RF Pk). }
  pose proof (Kl d' _ _ _ _ (Instances.sat_nil _) GEr GRr Hsub) as C1.
  rewrite <- s1ind_line_subst, ty_subst_id in C1.
  rewrite <- (ty_dsubst_id L) in C1.
  apply (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ GEr GRr)) in C1.
  apply (cteq_cumu _ _ _ _ _ _ _ _ Hl).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GEr GRr GEr _ (ceenv_refl _) (dcomp_id_r _) _ _ C1).
  - apply cereg_ren, cereg_shift, GR1.
  - intros [| n]; [exact (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ GE1)) | apply comp_eq_refl].
  - intros n; unfold dcomp, d'; cbn; rewrite <- !dsubst_dcomp; reflexivity.
Qed.

(** * What the premises read of the line *)

(** The line is valid. *)
Theorem s1line_valid : exists k, forall l, k <= l -> kvalid l L E1 D1.
Proof.
  destruct s1line_cteq as (k & K); exists k; intros l Hl.
  apply (kvalid_of _ _ _ _ GE1); intros xi.
  exists C, (cenv_ren xi (cenv_shift dvar R1)), (dcomp dvar zeta); split; [apply cereg_ren, cereg_shift, GR1 |].
  assert (G2 : cereg (cenv_ren xi (cenv_shift dvar E1))) by (apply cereg_ren, cereg_shift, GE1).
  assert (G3 : cereg (cenv_ren xi (cenv_shift dvar R1))) by (apply cereg_ren, cereg_shift, GR1).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G2 G3 (cereg_ren _ _ GE1) G3 (ceenv_ren xi _ _ (ceenv_shift_dvar _ GE1))
    (dcomp_id_l _) (ceenv_refl _) (seq_refl _) (K l Hl xi dvar)).
Qed.

(** The line's instance is related to it. *)
Theorem s1line_rel : gty_rel (dshift_ctx Delta) A' L E1 D1.
Proof.
  pose proof (genv_ty_rel _ _ _ _ _ _ _ HC genv_s1line) as H.
  rewrite s1ind_line_inst in H.
  apply (gty_rel_eenv _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_eval _ _ _ GE1) (cereg_ren _ _ (cereg_shift _ _ G))) GR1
    (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_ren_id _)) (seq_refl _)) in H.
  destruct s1line_cteq as (k & K).
  intros s xi Theta Hxi HT; destruct (H s xi Theta Hxi HT) as (l0 & C0).
  pose proof (cereg_cenv_ctx Theta (fun k => k)) as GT.
  assert (G2 : cereg (cenv_ren xi (cenv_shift s E1))) by (apply cereg_ren, cereg_shift, GE1).
  assert (G3 : cereg (cenv_ren xi (cenv_shift s R1))) by (apply cereg_ren, cereg_shift, GR1).
  exists (max l0 k).
  exact (cteq_trans _ _ _ _ _ _ _ _ _ _ GT G3 G2 (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) C0)
    (cteq_sym _ _ _ _ _ _ _ G2 G3 (K _ (Nat.le_max_r _ _) xi s))).
Qed.

(** A glued motive is glued along the line, at every point of every later stage. *)
Theorem s1line_glued : gsem_ty phi (TS1 :: Gamma) C -> exists k, forall l, k <= l -> forall sigma x,
  gty_one l L (cenv_shift sigma env) (dscons x (dcomp sigma dvar)) (dctx sigma Delta) (ty_dsubst (dscons x sigma) A').
Proof.
  intros (m & IC).
  pose proof (IC _ _ _ _ genv_s1line) as Gm; rewrite s1ind_line_inst in Gm.
  apply (gty_ext _ _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_eval _ _ _ GE1) (cereg_ren _ _ (cereg_shift _ _ G))) GR1
    (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_ren_id _)) (seq_refl _)) in Gm.
  destruct s1line_cteq as (k & K).
  assert (G2 : cereg (cenv_ren (fun k => k) (cenv_shift dvar E1))) by (apply cereg_ren, cereg_shift, GE1).
  assert (G3 : cereg (cenv_ren (fun k => k) (cenv_shift dvar R1))) by (apply cereg_ren, cereg_shift, GR1).
  pose proof (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G2 G3 GE1 GR1
    (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ GE1)) (dcomp_id_l _)
    (ceenv_trans _ _ _ (ceenv_ren_id _) (ceenv_shift_dvar _ GR1)) (dcomp_id_l _) (K k (le_n k) (fun k => k) dvar)) as CT.
  pose proof (gty_model _ _ _ _ _ _ _ _ _ _ GR1 GE1 (cteq_sym _ _ _ _ _ _ _ GE1 GR1 CT) Gm) as Gl.
  exists (max m k); intros l Hl sigma x.
  destruct (Gl (dscons x sigma)) as (P & Q & D & Hp).
  rewrite dctx_dscons_dshift in Hp.
  apply (gty_one_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ GE1) (cereg_shift _ _ E) (gu_env _ E sigma x) (gu_seq _ sigma x)).
  exists P, Q; split; [exact (glu_cumu _ _ _ _ _ _ _ Hl D) | exact Hp].
Qed.

End Line.

(** * Examples *)

(** The line of a constant motive at the circle is the circle. *)
Example s1ind_line_const F delta :
  ty_subst1 F (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta TS1))) = TS1.
Proof. reflexivity. Qed.
