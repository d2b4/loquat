(** [idJ] glued under a glued substitution at which its scrutinee
    reads a pair: at the stage's instance of the identity type's data,
    the guarded instance of [idJ_under] at the read path is glued
    (GluingGuardIdJUnder.v's [ggsem_idJ_under], at the guarded glued
    substitution of GluingGuardRead.v's [gid_head_guard]); the model
    moves it to [idJ]'s computation at the motive's instance at the
    scrutinee (NbeSemIdJGuard.v's [idJ_guard_model]); and in the terms,
    [idJ] at the scrutinee equals [idJ_pair] at the read pair, by [J]'s
    computation rule at a pair ([E_idJ_pair]) after the pair's
    cofibration is moved to the read one ([E_idpair]) ([gidJ_pair]).
    The unguarded judgments at a stage's instance of their context
    ([gsem_ty_dsubst], [gsem_tm_dsubst]) give [ggsem_idJ_under]'s
    premises there. Part (n5d5e4c4c2b) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSumrecInj.v
    ([sumrec_ih_inj]), and GluingGuardDsubst.v ([ggsem_ty_dsubst],
    [ggsem_tm_dsubst]) for the judgments at a stage's instance. C4 has
    no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeSemIdJGuard GluingGuardIdJUnder NbeSimClo NbeKanLeftSubst NbeKanPair
  NbeIdJPair NbeSemIdJRead NbeSemIdJPair NbeSemGuardIdJ Presupposition.
Import ListNotations.

(** * The judgments at a stage's instance *)

Lemma gsem_ty_dsubst zeta phi Gamma A : wf_ty phi Gamma A -> gsem_ty phi Gamma A ->
  gsem_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A).
Proof.
  intros WA (l & IA); destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ WA)) as (m & HC).
  exists (max l m); intros Delta tau rho delta Hg.
  pose proof (genv_dsubst zeta _ _ _ _ _ _ (wf_ty_wf_ctx _ _ _ WA) Hg) as Hg'.
  pose proof Hg as (_ & _ & _ & Gr & _).
  rewrite ty_dsubst_comp.
  exact (gty_model _ _ _ _ _ _ _ _ _ _ Gr Gr (cteq_dsubst_r _ _ _ _ _ zeta _ _ Gr Gr (HC _ _ _ _ Hg')) (IA _ _ _ _ Hg')).
Qed.

Lemma gsem_tm_dsubst zeta phi Gamma t A : has_ty phi Gamma t A -> gsem_tm phi Gamma t A ->
  gsem_tm (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t) (ty_dsubst zeta A).
Proof.
  intros Tt It Delta tau rho delta Hg.
  pose proof (genv_dsubst zeta _ _ _ _ _ _ (has_ty_wf_ctx _ _ _ _ Tt) Hg) as Hg'.
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Tt))) as (m & HC).
  destruct (It _ _ _ _ Hg') as (l & T & G).
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tt Hg') as Pc.
  apply (proj2 (cper_ty_dsubst A zeta _ _ _ _ Gr)) in Pc.
  exists (max l m), T; rewrite tm_dsubst_comp.
  refine (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr (cteq_dsubst_r _ _ _ _ _ zeta _ _ Gr Gr (HC _ _ _ _ Hg')) _ G).
  exact (proj2 (cper_csim_iff _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (creg_eval _ _ _ Gr)
    (creg_eval _ _ _ Gr) (creg_eval _ _ _ Gr) (csim_refl _) (csim_dsubst_at _ _ _ _)) Pc).
Qed.

Section Pair.

Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm) (C : ty) (c s : tm).
Hypothesis HU : forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta.
Hypothesis WA : wf_ty phi Gamma A.
Hypothesis T0 : has_ty phi Gamma a0 A.
Hypothesis T1 : has_ty phi Gamma a1 A.
Hypothesis IA : gsem_ty phi Gamma A.
Hypothesis I0 : gsem_tm phi Gamma a0 A.
Hypothesis I1 : gsem_tm phi Gamma a1 A.
Hypothesis H0 : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0)
  (ty_dsubst zeta A).
Hypothesis H1 : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1)
  (ty_dsubst zeta A).
Hypothesis KA : ckp phi Gamma A A.
Hypothesis HS : wf_ty phi Gamma (singleton A a1).
Hypothesis KC : ckp phi (singleton A a1 :: Gamma) C C.
Hypothesis WC : wf_ty phi (singleton A a1 :: Gamma) C.
Hypothesis IC : gsem_ty phi (singleton A a1 :: Gamma) C.
Hypothesis Tc : has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C).
Hypothesis Ic : gsem_tm phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C).
Hypothesis Hc : forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta c)
  (ty_dsubst zeta (ty_subst1 (pair a1 (trefl a1)) C)).
Hypothesis Ts : has_ty phi Gamma s (TId A a0 a1).
Hypothesis IT : gsem_ty phi Gamma (ty_subst1 (pair a0 s) C).

Lemma ty_dsubst_base delta :
  ty_dsubst delta (ty_subst1 (pair a1 (trefl a1)) C)
  = ty_subst1 (pair (tm_dsubst delta a1) (trefl (tm_dsubst delta a1))) (ty_dsubst delta C).
Proof. rewrite ty_dsubst_subst1; cbn [tm_dsubst]; rewrite IdentityLaws.tm_dsubst_trefl; reflexivity. Qed.

(** [ggsem_idJ_under] at the stage's instance of the data. *)
Lemma ggsem_idJ_under_at delta cf :
  ggsem_tm (map (csubst delta) phi) (dctx delta Gamma)
    (TPath (ty_dshift (ty_dsubst delta A)) (tm_dsubst delta a0) (tm_dsubst delta a1)) cf
    (plam (tm_dshift (tm_dsubst delta a0)))
    (idJ_under (ty_dsubst delta A) (ty_dsubst delta C) (tm_dsubst delta c) cf)
    (ty_subst1 (pair (tm_ren S (tm_dsubst delta a0)) (idpair cf (var 0))) (ty_ren (up_ren S) (ty_dsubst delta C))).
Proof.
  pose proof (proj1 (proj2 judg_dsubst)) as JW; pose proof (proj1 (proj2 (proj2 judg_dsubst))) as JT.
  pose proof (JW _ _ _ HS delta) as HSd; rewrite TypingLaws.ty_dsubst_singleton in HSd.
  pose proof (JW _ _ _ WC delta) as WCd; cbn [map] in WCd; rewrite TypingLaws.ty_dsubst_singleton in WCd.
  pose proof (gsem_ty_dsubst delta _ _ _ WC IC) as ICd; cbn [dctx map] in ICd;
    rewrite TypingLaws.ty_dsubst_singleton in ICd.
  pose proof (JT _ _ _ _ Tc delta) as Tcd; rewrite ty_dsubst_base in Tcd.
  pose proof (gsem_tm_dsubst delta _ _ _ _ Tc Ic) as Icd; rewrite ty_dsubst_base in Icd.
  pose proof (ckp_dsubst delta _ _ _ _ KC) as KCd; cbn [map] in KCd; rewrite TypingLaws.ty_dsubst_singleton in KCd.
  assert (Hcd : forall zeta, csem_has_ty (map (csubst zeta) (map (csubst delta) phi)) (dctx zeta (dctx delta Gamma))
      (tm_dsubst zeta (tm_dsubst delta c))
      (ty_dsubst zeta (ty_subst1 (pair (tm_dsubst delta a1) (trefl (tm_dsubst delta a1))) (ty_dsubst delta C))))
    by (intros zeta; rewrite <- ty_dsubst_base; exact (csem_has_ty_dc_dsubst delta _ _ _ _ Hc zeta)).
  exact (ggsem_idJ_under _ _ _ _ _ cf _ _ HU (JW _ _ _ WA delta) (JT _ _ _ _ T0 delta) (JT _ _ _ _ T1 delta)
    (gsem_ty_dsubst delta _ _ _ WA IA) (gsem_tm_dsubst delta _ _ _ _ T0 I0) (gsem_tm_dsubst delta _ _ _ _ T1 I1)
    (csem_has_ty_dc_dsubst delta _ _ _ _ H0) (csem_has_ty_dc_dsubst delta _ _ _ _ H1) (ckp_dsubst delta _ _ _ _ KA)
    HSd KCd WCd ICd Tcd Icd Hcd).
Qed.

Local Notation A' tau delta := (ty_subst tau (ty_dsubst delta A)).
Local Notation a0' tau delta := (tm_subst tau (tm_dsubst delta a0)).
Local Notation a1' tau delta := (tm_subst tau (tm_dsubst delta a1)).

(** Under a glued substitution at which the scrutinee reads a pair, with
    the guarded glued substitution consing its path, [idJ] is glued at
    the motive's instance at the scrutinee. *)
Theorem gidJ_pair Delta tau rho delta cf cf' p :
  genv phi Gamma Delta tau rho delta -> cidp (ceval s rho delta) cf' -> entails [cf] cf' -> entails [cf'] cf ->
  tm_eq [] Delta (tm_subst tau (tm_dsubst delta s)) (idpair cf p) (TId (A' tau delta) (a0' tau delta) (a1' tau delta)) ->
  ggenv (map (csubst delta) phi) (dctx delta Gamma) (ty_dsubst delta (TPath (ty_dshift A) a0 a1)) cf'
    (tm_dsubst delta (plam (tm_dshift a0))) Delta (scons p tau) (ccons (cidpath (ceval s rho delta)) rho) dvar ->
  exists l, gl l (ty_subst1 (pair a0 s) C) rho delta Delta (ty_subst tau (ty_dsubst delta (ty_subst1 (pair a0 s) C)))
    (tm_subst tau (tm_dsubst delta (idJ A C c s))) (ceval (idJ A C c s) rho delta).
Proof.
  intros Hg Hx F1 F2 Eu Gg.
  pose proof Hg as (Hs & HG & HD & Gr & Er & _); change (csub_per Gamma delta var rho var rho) in Er.
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Ts Hg) as P.
  pose proof (proj1 (cper_reg _ _ _ _ _ P)) as RX.
  assert (Gw : cereg (ccons (cidpath (ceval s rho delta)) rho)) by (apply cereg_ccons; [apply creg_idpath, RX | exact Gr]).
  (* The guarded instance, glued, moved in the model to [idJ]. *)
  destruct (idJ_guard_model _ _ _ _ _ _ _ s HU KA H0 H1 KC Hc delta rho cf' Hs Gr Er P Hx) as (k & TM & PM).
  rewrite ty_dsubst_tpath_shift, tm_dsubst_plam_const in Gg.
  pose proof Gg as (_ & _ & Hh).
  destruct (ggsem_idJ_under_at delta cf' _ _ _ _ Gg) as (l & T & G).
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gw Gr TM PM G) as G1.
  destruct IT as (lT & ITl).
  pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (ITl _ _ _ _ Hg) G1) as G2.
  exists (max l k).
  pose proof (T_idJ _ _ _ _ _ _ _ _ Ts WA HS WC Tc (has_ty_wf_ty _ _ _ _ Ts)) as Tid.
  refine (gl_conv _ _ _ _ _ _ _ _ _ _ Gr G2 (TE_refl _ _ _ (genv_wf_ty _ _ _ _ _ _ Hg _ (has_ty_wf_ty _ _ _ _ Tid))) _).
  (* In the terms: [idJ] at the scrutinee is [idJ_pair] at the read pair. *)
  set (A2 := A' tau delta) in *; set (a02 := a0' tau delta) in *; set (a12 := a1' tau delta) in *.
  set (C2 := ty_subst (up tau) (ty_dsubst delta C)); set (c2 := tm_subst tau (tm_dsubst delta c)).
  set (u := tm_subst tau (tm_dsubst delta s)) in *.
  replace (tm_subst (scons p tau) (tm_dsubst dvar (idJ_under (ty_dsubst delta A) (ty_dsubst delta C)
      (tm_dsubst delta c) cf'))) with (idJ_pair A2 C2 c2 cf' p)
    by (rewrite tm_dsubst_id, <- tm_subst1_up, tm_subst_up_idJ_under, tm_subst1_idJ_under; reflexivity).
  change (tm_subst tau (tm_dsubst delta (idJ A C c s))) with (idJ A2 C2 c2 u).
  rewrite ty_inst_subst1; change (tm_subst tau (tm_dsubst delta (pair a0 s))) with (pair a02 u).
  (* The parts' typings at [Δ]. *)
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ WA) as WA2.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ HS) as HS2; rewrite TypingLaws.ty_dsubst_singleton, TypingLaws.ty_subst_singleton in HS2.
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Tc) as Tc2; rewrite ty_inst_subst1 in Tc2.
  cbn [tm_dsubst tm_subst] in Tc2; rewrite IdentityLaws.tm_dsubst_trefl, IdentityLaws.tm_subst_trefl in Tc2.
  pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ T0) as T02.
  assert (HDs : wf_ctx [] (singleton A2 a12 :: Delta)) by (constructor; [exact HD | exact HS2]).
  assert (WC2 : wf_ty [] (singleton A2 a12 :: Delta) C2).
  { pose proof (wf_ty_inst _ _ _ _ WC Hs) as W; cbn [dctx map] in W; rewrite TypingLaws.ty_dsubst_singleton in W.
    refine (wf_ty_subst _ _ _ _ _ W _ HDs).
    pose proof (subst_ok_up _ _ _ _ (singleton (ty_dsubst delta A) (tm_dsubst delta a1)) (genv_ok _ _ _ _ _ _ Hg)) as O.
    rewrite TypingLaws.ty_subst_singleton in O; exact (O HDs). }
  (* The path: typed, and constant under the pair's cofibration. *)
  pose proof Gg as (Gh & _).
  pose proof Gh as (_ & HGP & _).
  pose proof (genv_has_ty _ _ _ _ _ _ Gh _ _ (T_var _ _ _ _ HGP (in_here _ _))) as Tp.
  unfold ghead in Hh; rewrite ?csubst_id, ?tm_dsubst_id, ?ty_dsubst_id, tm_subst_ren, ty_subst_ren in Hh.
  rewrite ty_dsubst_id, ty_subst_ren in Tp.
  change (fun n => scons p tau (S n)) with tau in Hh, Tp.
  rewrite tm_subst_plam_const, ty_subst_tpath_shift in Hh; rewrite ty_subst_tpath_shift in Tp.
  cbn [tm_subst scons] in Hh, Tp.
  assert (Ep : tm_eq [cf] Delta p (plam (tm_dshift a02)) (TPath (ty_dshift A2) a02 a12)).
  { assert (Lc : cof_le [cf] [cf']) by (intros c' [<- | []]; exact F1).
    exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Hh _ Lc). }
  pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ Eu)) as Tq.
  assert (Eu' : tm_eq [] Delta u (idpair cf' p) (TId A2 a02 a12))
    by exact (E_trans _ _ _ _ _ _ Eu (E_idpair _ _ _ _ _ _ _ _ _ Tq (Logic.conj F1 F2) (Typing.E_refl _ _ _ _ Tp) Ep)).
  (* [J]'s congruence, its computation at the read pair, and the motive along the pair. *)
  pose proof (E_idJ _ _ _ _ _ _ _ _ _ _ _ _ (TE_refl _ _ _ WA2) Eu' HS2 (TE_refl _ _ _ WC2) (Typing.E_refl _ _ _ _ Tc2))
    as E1.
  pose proof (E_idJ_pair _ _ _ _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Tq) Tp Hh WA2 HS2 WC2 Tc2) as E2.
  assert (Ty : ty_eq [] Delta (ty_subst1 (pair a02 u) C2) (ty_subst1 (pair a02 (idpair cf' p)) C2)).
  { assert (Ep2 : tm_eq [] Delta (pair a02 u) (pair a02 (idpair cf' p)) (singleton A2 a12)).
    { assert (HDA : wf_ctx [] (A2 :: Delta)) by (constructor; [exact HD | exact WA2]).
      assert (Q : ty_subst1 a02 (TId (ty_ren S A2) (var 0) (tm_ren S a12)) = TId A2 a02 a12).
      { unfold ty_subst1; cbn [ty_subst tm_subst scons].
        fold (ty_subst1 a02 (ty_ren S A2)) (tm_subst1 a02 (tm_ren S a12)).
        rewrite ty_subst1_shift, tm_subst1_shift; reflexivity. }
      unfold singleton; apply E_pair; [exact WA2 | | exact (Typing.E_refl _ _ _ _ T02) | rewrite Q; exact Eu'].
      apply W_id; [exact (wf_ty_ren _ _ _ _ _ (ren_ok_shift Delta A2) HDA WA2) |
        exact (T_var _ _ _ _ HDA (in_here _ _)) |
        exact (has_ty_ren _ _ _ _ _ _ (ren_ok_shift Delta A2) HDA (genv_has_ty _ _ _ _ _ _ Hg _ _ T1))]. }
    exact (ty_eq_subst1_arg _ _ _ _ _ _ HD WC2 (proj1 (tm_eq_has_ty _ _ _ _ _ Ep2)) Ep2). }
  exact (E_sym _ _ _ _ _ (E_trans _ _ _ _ _ _ E1 (E_conv _ _ _ _ _ _ E2 (TE_sym _ _ _ _ Ty)))).
Qed.

End Pair.
