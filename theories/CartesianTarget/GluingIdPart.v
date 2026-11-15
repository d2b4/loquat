(** Pairs in C5's gluing family at an identity type, for part
    (n5d5c6c2) of C5's Norm (docs/plans/c5-norm.md). A term glued at
    [TId A a0 a1] whose computation reads a pair is the pair of a
    cofibration equivalent to the reading's and of a path constant under
    it and glued at the path type ([gl_id_pair]). For a composition at
    [TId A a0 a1] whose line's instance is the identity type of [L], [e0]
    and [e1] ([gid_line_parts]), a term of the line at a point reading a
    pair is the pair of a path glued at the line's path type, constant at
    [e0] under the cofibration ([gip_part]): the line's type of endpoints
    and the pair's agree as types of [A] ([tyof_unique]), so the
    endpoints agree by the path's ends, and the constant paths by
    [E_plam]. The tube on the cofibration and the base, where they read
    pairs, are such pairs ([gip_tube], [gip_base]).

    Source: Written here, following C5's GluingSumPart.v ([gl_sum_part],
    [gsp_part], [gsp_tube] and [gsp_base], payloads of injections), with
    a pair's path in place of an injection's payload.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingKanAt.
From Loquat.CartesianTarget Require Import Presupposition NbeSemIdJRead.
Import ListNotations.

Lemma gl_id_pair l A a0 a1 E D Gamma T u c cf' : cereg E -> creg c ->
  gl l (TId A a0 a1) E D Gamma T u c -> cidp c cf' ->
  exists T1 t0 t1 cf p, ty_eq [] Gamma T (TId T1 t0 t1) /\ tyof A E D Gamma T1 /\ entails [cf] cf' /\ entails [cf'] cf /\
    tm_eq [] Gamma u (idpair cf p) (TId T1 t0 t1) /\
    tm_eq [cf] Gamma p (plam (tm_dshift t0)) (TPath (ty_dshift T1) t0 t1) /\
    gl l (TPath (ty_dshift A) a0 a1) E D Gamma (TPath (ty_dshift T1) t0 t1) p (cidpath c).
Proof.
  intros Gr Rc Hu Hp.
  pose proof (cereg_shift dvar _ Gr) as G0.
  pose proof (ceenv_shift_dvar _ Gr) as E0.
  destruct (Hu dvar) as (P & Q & Dg & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  destruct (glu_id_inv _ _ _ _ _ _ _ _ _ Dg) as (PA & EA & PP & EP & HA & HP & _ & HE).
  apply HE in He; destruct He as (_ & T1 & t0 & t1 & EqT & (_ & Hpa & _) & Hc).
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ G0)) as G1.
  assert (Ee : ceenv (cenv_ren (fun n => n) (cenv_shift dvar (cenv_shift dvar E))) E)
    by exact (ceenv_trans _ _ _ (ceenv_ren_id_shift _ G0) E0).
  assert (Ed : seq (dcomp dvar (dcomp dvar D)) D) by exact (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _)).
  assert (Ty : tyof A E D Gamma T1).
  { assert (Wc : wf_ctx [] Gamma) by exact (wf_ty_wf_ctx _ _ _ (proj1 (ty_eq_wf_ty _ _ _ _ EqT))).
    assert (Hxi0 : ren_ok (fun n => n) (dctx dvar Gamma) Gamma) by (rewrite dctx_id; apply ren_ok_id).
    destruct (Hpa dvar _ _ Hxi0 Wc) as [Pa _]; rewrite ty_ren_id, ty_dsubst_id in Pa.
    exact (tyof_ext _ _ _ _ _ _ _ Ee Ed (glu_tyof _ _ _ _ _ _ _ (HA _ dvar) G1 _ _ Pa)). }
  pose proof (comp_eq_shift_dvar _ Rc) as Ec.
  pose proof (cidp_ext _ _ _ (comp_eq_sym _ _ Ec) Hp) as Hp0.
  pose proof (proj1 (creg_shift dvar _ Rc)) as M0.
  destruct Hc as [(cf & cf'' & p & Hi & H1 & H2 & Eu & Ep & Hv) | (e & Hn & _)].
  - rewrite (cidp_unique _ M0 _ _ Hi Hp0) in H1, H2.
    exists T1, t0, t1, cf, p; split; [exact EqT | split; [exact Ty | split; [exact H1 | split; [exact H2 | split; [exact Eu | split; [exact Ep |]]]]]].
    pose proof (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ G0 HP Hv) as H3.
    exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ G1 Gr Ee Ed (creg_idpath _ Rc) (comp_eq_idpath _ _ Ec) H3).
  - exfalso; exact (cidp_cneut _ M0 _ _ Hp0 (cneut_id_cneut _ _ Hn)).
Qed.

Section Line.
Variables (l : nat) (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TId A a0 a1) rho delta Delta A' r r' a t b T Bm).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Theorem gid_line_parts : exists L e0 e1 PA EA PP EP,
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s)) /\
  (forall xi s, glu l (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PP xi s) (EP xi s)) /\
  ty_eq [] (dshift_ctx Delta) A' (TId L e0 e1) /\ gid_parts A a0 a1 Eg Dg PA EA PP (dshift_ctx Delta) L e0 e1.
Proof.
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)) as (P & E & D & Hp).
  rewrite ty_dsubst_dscons_shift, dctx_dshift in Hp.
  destruct (glu_id_inv _ _ _ _ _ _ _ _ _ D) as (PA & EA & PP & EP & DA & DP & SP & _).
  destruct (proj1 (SP _ _) Hp) as (_ & L & e0 & e1 & Q & Hf).
  exists L, e0, e1, PA, EA, PP, EP; split; [exact DA | split; [exact DP | split; [exact Q | exact Hf]]].
Qed.

Variables (L : ty) (e0 e1 : tm) (PA PP : (nat -> nat) -> stage -> gtype) (EA EP : (nat -> nat) -> stage -> gterm).
Hypotheses (DA : forall xi s, glu l A (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s))
  (DP : forall xi s, glu l (TPath (ty_dshift A) a0 a1) (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PP xi s) (EP xi s))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TId L e0 e1))
  (Hs : gid_parts A a0 a1 Eg Dg PA EA PP (dshift_ctx Delta) L e0 e1).

Local Notation Y := (TPath (ty_dshift A) a0 a1).
Local Notation X := (TPath (ty_dshift L) e0 e1).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).

Let GS s : cereg (Es s) := cereg_shift s _ G.

Lemma gip_wf s : wf_ctx [] (dctx s Delta).
Proof.
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & Hb0 & _).
  exact (proj1 judg_dsubst _ _ (has_ty_wf_ctx _ _ _ _ Hb0) s).
Qed.

Lemma gip_env s x : ceenv (cenv_ren (fun n => n) (cenv_shift (dscons x s) Eg)) (Es s).
Proof. exact (ceenv_trans _ _ _ (line_env rho G _ s x) (ceenv_shift _ _ _ (ceenv_ren_id_shift _ G))). Qed.

Lemma gip_seq s x : seq (dcomp (dscons x s) Dg) (Dp s x).
Proof. exact (fun i => eq_trans (line_seq delta s x i) (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl s) (dcomp_id_l delta)) i)). Qed.

Let Gx s x : cereg (cenv_ren (fun n => n) (cenv_shift (dscons x s) Eg)).
Proof. exact (cereg_ren _ _ (cereg_shift _ _ (cereg_shift _ _ G))). Qed.

Let Hr s x : ren_ok (fun n => n) (dctx (dscons x s) (dshift_ctx Delta)) (dctx s Delta).
Proof. rewrite dctx_dscons_dshift; apply ren_ok_id. Qed.

(** The line's path type at a point. *)
Lemma gip_line s x : gty_one l Y (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) X).
Proof.
  destruct (proj1 (proj2 Hs) _ _ _ (Hr s x) (gip_wf s)) as (_ & Hp).
  rewrite ty_ren_id in Hp.
  exact (gty_one_ext _ _ _ _ _ _ _ _ (Gx s x) (GS s) (gip_env s x) (gip_seq s x)
    (ex_intro _ _ (ex_intro _ _ (Logic.conj (DP _ _) Hp)))).
Qed.

Lemma gip_gty s x : gty l Y (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) X).
Proof. exact (gty_of_stages _ _ _ _ _ _ G gip_line s x). Qed.

(** The line's type of endpoints at a point is a type of the closure [A]. *)
Lemma gip_tyof s x : tyof A (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) L).
Proof.
  destruct (proj1 (proj2 Hs) _ _ _ (Hr s x) (gip_wf s)) as (Hp & _).
  rewrite ty_ren_id in Hp.
  exact (tyof_ext _ _ _ _ _ _ _ (gip_env s x) (gip_seq s x) (glu_tyof _ _ _ _ _ _ _ (DA _ _) (Gx s x) _ _ Hp)).
Qed.

(** A term of the line glued to a computation reading a pair is the pair
    of a cofibration equivalent to the reading's and of a path glued at
    the line's path type, constant under the cofibration. *)
Lemma gip_part s x u c cf' : creg c ->
  gl l (TId A a0 a1) (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) A') u c -> cidp c cf' ->
  exists cf p, entails [cf] cf' /\ entails [cf'] cf /\
    tm_eq [] (dctx s Delta) u (idpair cf p) (ty_dsubst (dscons x s) (TId L e0 e1)) /\
    tm_eq [cf] (dctx s Delta) p (tm_dsubst (dscons x s) (plam (tm_dshift e0))) (ty_dsubst (dscons x s) X) /\
    gl l Y (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) X) p (cidpath c).
Proof.
  intros Rc Hu Hp.
  destruct (gl_id_pair _ _ _ _ _ _ _ _ _ _ _ (GS s) Rc Hu Hp) as (T1 & t0 & t1 & cf & p & EqT & Ty & H1 & H2 & Eu & Ep & Hg).
  pose proof (ty_eq_dsubst (dscons x s) _ _ _ QL) as Q; rewrite dctx_dscons_dshift in Q.
  pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ (GS s) (gip_gty s x) Hg) as Hg'.
  exists cf, p; split; [exact H1 | split; [exact H2 | split]].
  { exact (E_conv _ _ _ _ _ _ Eu (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EqT) Q)). }
  split; [| exact Hg'].
  pose proof (gl_typed _ _ _ _ _ _ _ _ Hg) as Hp1.
  pose proof (gl_typed _ _ _ _ _ _ _ _ Hg') as Hp2.
  rewrite ty_dsubst_tpath_shift in Hp2 |- *; rewrite tm_dsubst_plam_const.
  set (L' := ty_dsubst (dscons x s) L) in *.
  set (e0' := tm_dsubst (dscons x s) e0) in *; set (e1' := tm_dsubst (dscons x s) e1) in *.
  set (Gs := dctx s Delta) in *.
  (* The types of endpoints, and the endpoints, agree. *)
  pose proof (tyof_unique _ _ _ _ _ _ _ _ (GS s) (ceenv_refl _) (seq_refl _) Ty (gip_tyof s x)) as EqA.
  pose proof (E_papp0 _ _ _ _ _ _ Hp1) as F0; pose proof (E_papp0 _ _ _ _ _ _ Hp2) as F0'.
  pose proof (E_papp1 _ _ _ _ _ _ Hp1) as F1; pose proof (E_papp1 _ _ _ _ _ _ Hp2) as F1'.
  rewrite ty_dsubst1_shift in F0, F0', F1, F1'.
  assert (E0 : tm_eq [] Gs t0 e0' L')
    by exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ F0 EqA)) F0').
  assert (E1 : tm_eq [] Gs t1 e1' L')
    by exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (E_conv _ _ _ _ _ _ F1 EqA)) F1').
  assert (EqP : ty_eq [] Gs (TPath (ty_dshift T1) t0 t1) (TPath (ty_dshift L') e0' e1')).
  { apply TE_path; [exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ EqA dshift) | |]; rewrite ty_dsubst1_shift.
    - exact (E_conv _ _ _ _ _ _ E0 (TE_sym _ _ _ _ EqA)).
    - exact (E_conv _ _ _ _ _ _ E1 (TE_sym _ _ _ _ EqA)). }
  assert (Lc : cof_le [cf] []) by exact (fun _ (H : In _ []) => match H with end).
  pose proof (E_conv _ _ _ _ _ _ Ep (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EqP _ Lc)) as Ep'.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ E0 _ Lc) as E0w.
  exact (E_trans _ _ _ _ _ _ Ep' (E_plam _ _ _ _ _ _ _ (proj2 (tm_eq_has_ty _ _ _ _ _ Ep')) (tm_eq_dshift _ _ _ _ _ E0w))).
Qed.

(** The tube on the cofibration, where it reads a pair. *)
Lemma gip_tube s x cf' : Semantics.sat (dcomp s delta) a -> cidp (ctube T rho delta s x) cf' ->
  exists cf p, entails [cf] cf' /\ entails [cf'] cf /\
    tm_eq [] (dctx s Delta) (tm_dsubst (dscons x s) t) (idpair cf p) (ty_dsubst (dscons x s) (TId L e0 e1)) /\
    tm_eq [cf] (dctx s Delta) p (tm_dsubst (dscons x s) (plam (tm_dshift e0))) (ty_dsubst (dscons x s) X) /\
    gl l Y (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) X) p (cidpath (ctube T rho delta s x)).
Proof.
  intros Ha Hp; refine (gip_part s x _ _ _ _ (gp_tube_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H s x Ha) Hp).
  apply creg_eval, GS.
Qed.

Local Notation q := (dsubst delta r).

(** The base, where it reads a pair. *)
Lemma gip_base cb' : cidp (ceval Bm rho delta) cb' ->
  exists cb b0, entails [cb] cb' /\ entails [cb'] cb /\
    tm_eq [] Delta b (idpair cb b0) (ty_dsubst1 q (TId L e0 e1)) /\
    tm_eq [cb] Delta b0 (tm_dsubst1 q (plam (tm_dshift e0))) (ty_dsubst1 q X) /\
    gl l Y (Es dvar) (Dp dvar q) Delta (ty_dsubst1 q X) b0 (cidpath (ceval Bm rho delta)).
Proof.
  intros Hp; pose proof (gip_part dvar q _ _ _ (creg_eval _ _ _ G) (gp_base_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H) Hp) as K.
  rewrite dctx_id in K; exact K.
Qed.

End Line.
