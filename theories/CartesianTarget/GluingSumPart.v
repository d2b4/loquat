(** Payloads of a composition at a sum in C5's gluing family, at a part.
    A term glued at a sum whose computation reads an injection into the
    part [bp] is the injection of a payload glued at the part
    ([gl_sum_part]). For a composition at [TSum A B] whose line's
    instance is a sum of [L1] and [L2] ([gsum_line_parts]), the line's
    part at each point is glued to the part ([gsp_line]) and equals the
    part [part_ty δ (spart bp A B)] renamed past two payloads and
    substituted by the composition's stage ([cteq_part_r], [gsp_to_part],
    as NbeSumPart.v's [part_cteq_iff] in the completeness model). Where
    the base and the tube on the cofibration read injections into [bp],
    their payloads are glued at that part, under the payloads of the base
    and of the tube ([part_env]), to the base and the tube of the
    composition at the part, and tied to them ([gsp_base], [gsp_tube]). A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingKanSigmaFst.v
    ([gl_sigma_fst] and the line's parts, for a Σ line's first
    components) and NbeSumPrem.v (the part's premises in the
    completeness model).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Export GluingKanAt.
From Loquat.CartesianTarget Require Import NbeKanSumNe NbeRbSum NbeSumPrem GluingReflectSum Presupposition
  GluingPathParts.
Import ListNotations.

(** * A term glued at a sum reading an injection *)

Lemma gl_sum_part l bp A B E D Gamma T u c : cereg E -> creg c ->
  gl l (TSum A B) E D Gamma T u c -> cpart bp c ->
  exists T1 T2 v, ty_eq [] Gamma T (TSum T1 T2) /\ tm_eq [] Gamma u (sinj bp v) (TSum T1 T2) /\
    gl l (spart bp A B) E D Gamma (spart bp T1 T2) v (cout c).
Proof.
  intros Gr Rc Hu Hp.
  pose proof (cereg_shift dvar _ Gr) as G0.
  pose proof (ceenv_shift_dvar _ Gr) as E0.
  destruct (Hu dvar) as (P & Q & Dg & He).
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in He.
  destruct (glu_sum_inv _ _ _ _ _ _ _ _ Dg) as (PA & EA & PB & EB & HA & HB & _ & HE).
  apply HE in He; destruct He as (_ & T1 & T2 & EqT & _ & Hc).
  pose proof (comp_eq_shift_dvar _ Rc) as Ec.
  pose proof (cpart_ext _ _ _ (comp_eq_sym _ _ Ec) Hp) as Hp0.
  pose proof (proj1 (creg_shift dvar _ Rc)) as M0.
  assert (Back : forall X PX EX v, (forall xi s, glu l X (cenv_ren xi (cenv_shift s (cenv_shift dvar E)))
        (dcomp s (dcomp dvar D)) (PX xi s) (EX xi s)) ->
      gout EX (fun n => n) dvar Gamma (spart bp T1 T2) v (cout (comp_shift dvar c)) ->
      gl l X E D Gamma (spart bp T1 T2) v (cout c)).
  { intros X PX EX v HX Hv.
    pose proof (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ G0 HX Hv) as H1.
    pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ G0)) as G1.
    refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ G1 Gr _ _ (creg_out _ Rc) (comp_eq_out _ _ Ec) H1).
    - exact (ceenv_trans _ _ _ (ceenv_ren_id_shift _ G0) E0).
    - exact (seq_trans _ _ _ (dcomp_id_l _) (dcomp_id_l _)). }
  exists T1, T2.
  destruct Hc as [(Hl & v & Ev & Hv) | [(Hl & v & Ev & Hv) | (e & Hn & _)]].
  - destruct bp.
    + exists v; split; [exact EqT | split; [exact Ev | exact (Back _ _ _ _ HA Hv)]].
    + exfalso; exact (cpart_excl false _ abort M0 Hp0 (or_introl Hl)).
  - destruct bp.
    + exfalso; exact (cpart_excl true _ abort M0 Hp0 (or_introl Hl)).
    + exists v; split; [exact EqT | split; [exact Ev | exact (Back _ _ _ _ HB Hv)]].
  - exfalso; exact (cpart_excl bp _ e M0 Hp0 (or_intror (cneut_sum_cneut _ _ Hn))).
Qed.

Lemma spart_dsubst sigma bp (X1 X2 : ty) :
  ty_dsubst sigma (spart bp X1 X2) = spart bp (ty_dsubst sigma X1) (ty_dsubst sigma X2).
Proof. destruct bp; reflexivity. Qed.

(** * The part of a sum at a stage, renamed past two payloads *)

(** A closure equal to a part at the point of [d] is equal to the part
    renamed past two payloads and substituted by [d]. *)
Lemma cteq_part_r l Z rz dz Y R E d D : cereg rz -> cereg R -> cereg E -> ceenv E (fun k => R (S (S k))) ->
  cteq l Z rz dz Y E (dcomp D (dup d)) -> cteq l Z rz dz (part_ty d Y) R D.
Proof.
  intros Gz GR GE Q C; unfold part_ty.
  apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gz GR)).
  assert (G2 : cereg (fun k => R (S (S k)))) by (intros k; apply GR).
  apply (cteq_dsubst_r _ _ _ _ _ _ _ _ Gz G2).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gz GE Gz G2 (ceenv_refl _) (seq_refl _) Q (seq_refl _) C).
Qed.

(** * The line's parts *)

Section Line.
Variables (l : nat) (A B : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TSum A B) rho delta Delta A' r r' a t b T Bm).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Theorem gsum_line_parts : exists L1 L2 PA EA PB EB,
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s)) /\
  (forall xi s, glu l B (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PB xi s) (EB xi s)) /\
  ty_eq [] (dshift_ctx Delta) A' (TSum L1 L2) /\ gsum_parts A B Eg Dg PA PB (dshift_ctx Delta) L1 L2.
Proof.
  destruct (gp_line _ _ _ _ _ _ _ _ _ _ _ _ _ H dshift (dvar 0)) as (P & E & D & Hp).
  rewrite ty_dsubst_dscons_shift, dctx_dshift in Hp.
  destruct (glu_sum_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & SP & _).
  destruct (proj1 (SP _ _) Hp) as (_ & L1 & L2 & Q & Hf).
  exists L1, L2, PA, EA, PB, EB; split; [exact DA | split; [exact DB | split; [exact Q | exact Hf]]].
Qed.

Variables (bp : bool) (L1 L2 : ty) (PA PB : (nat -> nat) -> stage -> gtype) (EA EB : (nat -> nat) -> stage -> gterm).
Hypotheses (DA : forall xi s, glu l A (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s))
  (DB : forall xi s, glu l B (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PB xi s) (EB xi s))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TSum L1 L2))
  (Hs : gsum_parts A B Eg Dg PA PB (dshift_ctx Delta) L1 L2).

Local Notation Y := (spart bp A B).
Local Notation X := (spart bp L1 L2).
Local Notation Es s := (cenv_shift s rho).
Local Notation Dp s x := (dscons x (dcomp s delta)).

Let GS s : cereg (Es s) := cereg_shift s _ G.

Lemma gsp_wf s : wf_ctx [] (dctx s Delta).
Proof.
  pose proof (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & Hb0 & _).
  exact (proj1 judg_dsubst _ _ (has_ty_wf_ctx _ _ _ _ Hb0) s).
Qed.

Lemma gsp_env s x : ceenv (cenv_ren (fun n => n) (cenv_shift (dscons x s) Eg)) (Es s).
Proof. exact (ceenv_trans _ _ _ (line_env rho G _ s x) (ceenv_shift _ _ _ (ceenv_ren_id_shift _ G))). Qed.

Lemma gsp_seq s x : seq (dcomp (dscons x s) Dg) (Dp s x).
Proof. exact (fun i => eq_trans (line_seq delta s x i) (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl s) (dcomp_id_l delta)) i)). Qed.

(** The part of the line at a point. *)
Lemma gsp_line s x : gty_one l Y (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) X).
Proof.
  assert (Hr : ren_ok (fun n => n) (dctx (dscons x s) (dshift_ctx Delta)) (dctx s Delta))
    by (rewrite dctx_dscons_dshift; apply ren_ok_id).
  destruct (proj2 (proj2 Hs) _ _ _ Hr (gsp_wf s)) as (HpA & HpB).
  rewrite ty_ren_id in HpA, HpB.
  assert (Gx : cereg (cenv_ren (fun n => n) (cenv_shift (dscons x s) Eg)))
    by exact (cereg_ren _ _ (cereg_shift _ _ (cereg_shift _ _ G))).
  destruct bp; cbn [spart].
  - exact (gty_one_ext _ _ _ _ _ _ _ _ Gx (GS s) (gsp_env s x) (gsp_seq s x)
      (ex_intro _ _ (ex_intro _ _ (Logic.conj (DA _ _) HpA)))).
  - exact (gty_one_ext _ _ _ _ _ _ _ _ Gx (GS s) (gsp_env s x) (gsp_seq s x)
      (ex_intro _ _ (ex_intro _ _ (Logic.conj (DB _ _) HpB)))).
Qed.

Lemma gsp_gty s x : gty l Y (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) X).
Proof. exact (gty_of_stages _ _ _ _ _ _ G gsp_line s x). Qed.

(** The part of the line equals itself at every point. *)
Lemma gsp_self s x : cteq l Y (Es s) (Dp s x) Y (Es s) (Dp s x).
Proof. exact (cteq_sum_part _ bp _ _ _ _ _ _ _ _ (GS s) (GS s) (gp_self _ _ _ _ _ _ _ _ _ _ _ _ _ H s x)). Qed.

(** A term of the line glued to a computation reading an injection into the
    part is the injection of a payload glued at the part. *)
Lemma gsp_part s x u c : creg c ->
  gl l (TSum A B) (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) A') u c -> cpart bp c ->
  exists v, tm_eq [] (dctx s Delta) u (sinj bp v) (ty_dsubst (dscons x s) (TSum L1 L2)) /\
    gl l Y (Es s) (Dp s x) (dctx s Delta) (ty_dsubst (dscons x s) X) v (cout c).
Proof.
  intros Rc Hu Hp.
  destruct (gl_sum_part _ bp _ _ _ _ _ _ _ _ (GS s) Rc Hu Hp) as (T1 & T2 & v & EqT & Ev & Hg).
  pose proof (ty_eq_dsubst (dscons x s) _ _ _ QL) as Q; rewrite dctx_dscons_dshift in Q.
  exists v; split.
  - exact (E_conv _ _ _ _ _ _ Ev (TE_trans _ _ _ _ _ (TE_sym _ _ _ _ EqT) Q)).
  - exact (gl_at_type _ _ _ _ _ _ _ _ _ _ (GS s) (gsp_gty s x) Hg).
Qed.

(** * Payloads at the part *)

Hypotheses (Hw : cpart bp (ceval Bm rho delta))
  (Hf : forall s x, Semantics.sat (dcomp s delta) a -> cpart bp (ctube T rho delta s x)).

Local Notation Ep := (part_env Bm T rho delta).
Local Notation Xp := (part_ty delta Y).
Local Notation q := (dsubst delta r).

Let GE : cereg Ep := cereg_part_env Bm T rho delta G.

(** The part at a point of the line equals the part at the point of the
    composition's own stage. *)
Lemma gsp_to_part s x : cteq l Y (Es s) (Dp s x) Xp (cenv_shift s Ep) (dscons x (dcomp s dvar)).
Proof.
  apply (cteq_part_r _ _ _ _ _ _ (Es s) _ _ (GS s) (cereg_shift _ _ GE) (GS s) (ceenv_refl _)).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (GS s) (GS s) (GS s) (GS s) (ceenv_refl _) (seq_refl _) (ceenv_refl _)
    (seq_sym _ _ (seq_part delta s x)) (gsp_self s x)).
Qed.

(** The tube on the cofibration is an injection whose payload is glued at
    the part to the tube of the composition at the part, and tied to it. *)
Lemma gsp_tube s x : Semantics.sat (dcomp s delta) a -> exists v,
  tm_eq [] (dctx s Delta) (tm_dsubst (dscons x s) t) (sinj bp v) (ty_dsubst (dscons x s) (TSum L1 L2)) /\
  gl l Xp (cenv_shift s Ep) (dscons x (dcomp s dvar)) (dctx s Delta) (ty_dsubst (dscons x s) X) v
    (ctube (papp (var 1) (dvar 0)) Ep dvar s x) /\
  gtie (dctx s Delta) (ty_dsubst (dscons x s) X) v (ctube (papp (var 1) (dvar 0)) Ep dvar s x).
Proof.
  intros Ha.
  assert (Rc : creg (ctube T rho delta s x)) by apply creg_eval, GS.
  assert (GSE : cereg (cenv_shift s Ep)) by apply cereg_shift, GE.
  destruct (gsp_part s x _ _ Rc (gp_tube_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H s x Ha) (Hf s x Ha)) as (v & Ev & Hg).
  exists v; split; [exact Ev | split].
  - destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & _ & PT & _).
    destruct (cper_sum_part bp _ _ _ _ _ _ (GS s) (PT s x Ha) (Hf s x Ha)) as (_ & Pc).
    apply (proj2 (part_cper_iff _ _ _ _ _ _ _ _ _ (creg_part_b Bm rho delta G) (creg_part_t T rho delta G) G)) in Pc.
    pose proof (cper_r_ccof _ _ _ _ _ _ GSE (creg_eval _ _ _ GSE) (part_tube_cof Bm T rho delta s x G) Pc) as Pc2.
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ (GS s) GSE (gsp_to_part s x) Pc2 Hg) as M.
    rewrite Nat.max_id in M; exact M.
  - pose proof (ty_eq_dsubst (dscons x s) _ _ _ QL) as Q; rewrite dctx_dscons_dshift in Q; cbn [ty_dsubst] in Q, Ev.
    pose proof (gtie_out bp _ _ _ _ _ _ _ Q Ev Rc (gp_tube_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H s x Ha)) as Y1.
    rewrite <- spart_dsubst in Y1.
    exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ GSE) (part_tube_cof Bm T rho delta s x G) Y1).
Qed.

(** The base is an injection whose payload is glued at the part to the
    base of the composition at the part, and tied to it. *)
Lemma gsp_base : exists b0,
  tm_eq [] Delta b (sinj bp b0) (ty_dsubst1 q (TSum L1 L2)) /\
  gl l Xp Ep (dscons q dvar) Delta (ty_dsubst1 q X) b0 (ceval (var 0) Ep dvar) /\
  gtie Delta (ty_dsubst1 q X) b0 (ceval (var 0) Ep dvar).
Proof.
  assert (RB : creg (ceval Bm rho delta)) by apply creg_eval, G.
  pose proof (gp_base_gl _ _ _ _ _ _ _ _ _ _ _ _ _ G H) as Hb.
  destruct (gsp_part dvar q _ _ RB Hb Hw) as (v & Ev & Hg).
  rewrite dctx_id in Ev, Hg.
  exists v; split; [exact Ev | split].
  - destruct (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & _ & MB & _).
    destruct (cper_sum_part bp _ _ _ _ _ _ G MB Hw) as (_ & Pc).
    assert (G0 : cereg (cenv_shift dvar rho)) by (apply cereg_shift, G).
    pose proof (cper_eenv _ _ _ _ _ _ _ G G0 (ceenv_sym _ _ (ceenv_shift_dvar _ G)) (seq_sym _ _ (seq_dvar_cons _ delta)) Pc)
      as P1.
    apply (proj2 (part_cper_iff _ _ _ _ _ _ _ _ _ (creg_part_b Bm rho delta G) (creg_part_t T rho delta G) G)) in P1.
    apply (cper_eenv _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (ceenv_shift_dvar _ GE) (seq_dvar_cons _ _)) in P1.
    pose proof (cper_r_ccof _ _ _ _ _ _ GE (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_var 0 Ep dvar GE)) P1) as P2.
    assert (C : cteq l Y (Es dvar) (Dp dvar q) Xp Ep (dscons q dvar)).
    { exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G0 (cereg_shift _ _ GE) G0 GE (ceenv_refl _) (seq_refl _)
        (ceenv_shift_dvar _ GE) (seq_dvar_cons _ _) (gsp_to_part dvar q)). }
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G0 GE C P2 Hg) as M.
    rewrite Nat.max_id in M; exact M.
  - pose proof (ty_eq_dsubst1 [] Delta _ _ q QL) as Q; cbn [ty_dsubst1 ty_dsubst] in Q, Ev.
    pose proof (gtie_out bp _ _ _ _ _ _ _ Q Ev RB (gp_base_tie _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Y1.
    change (ty_dsubst1 q X) with (ty_dsubst (dscons q dvar) (spart bp L1 L2)); rewrite spart_dsubst.
    exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ GE) (ccof_sym _ _ (ccof_var 0 Ep dvar GE)) Y1).
Qed.

End Line.
