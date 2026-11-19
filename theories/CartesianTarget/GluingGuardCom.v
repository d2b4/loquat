(** The rule of composition in C5's guarded gluing judgments
    (GluingGuard.v), given the line's hypotheses at guarded instances:
    an instance of a composition at a guarded glued substitution holds
    the premises [gcom_prem] of the Kan predicate (GluingKan.v)
    ([ggsem_com_prem]), read from the guarded judgments of its line, its
    tube and its base, from the guarded model (NbeSemGuardCom.v's
    [cgsem_com_prem]) and from the instance's typing ([ggtm_eq]); so
    the composition is glued where the line is glued, valid and Kan at
    each guarded instance ([ggsem_com_at]), as [transport] in
    [idJ_pair] asks. Part (n5d5e4c3f1) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingComRule.v
    ([gsem_com_prem], [gsem_com_at]), restated over guarded glued
    substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingComRule GluingGuardPathParts NbeSemGuardCom.
From Loquat.CartesianTarget Require Import Presupposition GluingIcomFiberPoint.
Import ListNotations.

(** * The premises at a guarded instance *)

Section Prem.
Variables (l : nat) (phi : list cof) (Gamma : list ty) (PT : ty) (cg : cof) (kg : tm) (A : ty)
  (r r' : dim) (a : cof) (t b : tm) (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
Hypotheses (Hc : ggtm_eq phi Gamma PT cg kg (com A r r' a t b) (com A r r' a t b) (ty_dsubst1 r' A))
  (IA : forall Delta tau rho delta, ggenv (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
     (tm_dshift kg) Delta tau rho delta -> gty l A rho delta Delta (ty_subst tau (ty_dsubst delta A)))
  (CA : cgline_lvl phi Gamma PT cg kg l A A)
  (HA : forall zeta, cgsem_ty_eq (map (csubst zeta) (cshift_ctx phi)) (dctx zeta (dshift_ctx Gamma))
     (ty_dsubst zeta (ty_dshift PT)) (csubst zeta (cshift cg)) (tm_dsubst zeta (tm_dshift kg))
     (ty_dsubst zeta A) (ty_dsubst zeta A))
  (It : ggsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) t A)
  (Vt : cgv_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) t t A)
  (Ib : ggsem_tm phi Gamma PT cg kg b (ty_dsubst1 r A))
  (Vb : cgv_eq phi Gamma PT cg kg b b (ty_dsubst1 r A))
  (Ctb : cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A))
  (Hg : ggenv phi Gamma PT cg kg Delta tau rho delta).

Local Notation A' := (ty_subst (dlift tau) (ty_dsubst (dup delta) A)).
Local Notation ti := (tm_subst (dlift tau) (tm_dsubst (dup delta) t)).
Local Notation bi := (tm_subst tau (tm_dsubst delta b)).
Local Notation r1 := (dsubst delta r).
Local Notation r2 := (dsubst delta r').

Let G : cereg rho := proj1 (proj2 (proj2 (proj2 (proj1 Hg)))).

Let GS s : cereg (cenv_shift s rho) := cereg_shift s _ G.
Let GR s : cereg (cenv_ren (fun k => k) (cenv_shift s rho)) := cereg_ren _ _ (GS s).

(** The guarded glued substitution at a later stage and a point of the line. *)
Let Hl s x := ggenv_line x _ _ _ _ _ _ _ _ _ (ggenv_stage s _ _ _ _ _ _ _ _ _ Hg).

Let Ty s x : ty_subst (fun n => tm_ren (fun k => k) (tm_dsubst s (tau n))) (ty_dsubst (dscons x (dcomp s delta)) A) = ty_dsubst (dscons x s) A'.
Proof. rewrite <- ty_line_later, ty_ren_id; reflexivity. Qed.

Let Tm s x u : tm_subst (fun n => tm_ren (fun k => k) (tm_dsubst s (tau n))) (tm_dsubst (dscons x (dcomp s delta)) u)
  = tm_dsubst (dscons x s) (tm_subst (dlift tau) (tm_dsubst (dup delta) u)).
Proof. rewrite <- tm_line_later, tm_ren_id; reflexivity. Qed.

(** The line. *)
Let Line s x : gty l A (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Delta) (ty_dsubst (dscons x s) A').
Proof.
  pose proof (IA _ _ _ _ (Hl s x)) as H; rewrite Ty in H.
  intros s1; destruct (H s1) as (P & E & D & Hp).
  exists P, E; split; [| exact Hp].
  exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ (GR s)) (cereg_shift _ _ (GS s)) (ceenv_shift _ _ _ (ceenv_ren_id _)) (seq_refl _) D).
Qed.

Let Line1 s x : gty_one l A (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Delta) (ty_dsubst (dscons x s) A') :=
  gty_at _ _ _ _ _ _ (GS s) (Line s x).

(** The stage at a point where the tube's cofibration holds. *)
Let Hon s x (Hs : Semantics.sat (dcomp s delta) a) :
  ggenv (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) (dctx s Delta) (fun n => tm_ren (fun k => k) (tm_dsubst s (tau n)))
    (cenv_ren (fun k => k) (cenv_shift s rho)) (dscons x (dcomp s delta)).
Proof.
  apply ggenv_cof; [exact (Hl s x) |].
  unfold cshift; rewrite csubst_comp; rewrite <- (proj2 (NbeStageCases.decide_csat _ _) Hs); f_equal.
Qed.

Let Ev s x u : comp_eq (ceval u (cenv_ren (fun k => k) (cenv_shift s rho)) (dscons x (dcomp s delta))) (ctube u rho delta s x).
Proof. exact (comp_eq_eval _ _ _ _ _ (ceenv_ren_id _) (seq_refl _)). Qed.

Let Pt s x (Hs : Semantics.sat (dcomp s delta) a) :
  cper A (cenv_shift s rho) (dscons x (dcomp s delta)) (ctube t rho delta s x) (ctube t rho delta s x).
Proof.
  pose proof (creg_eval t _ (dscons x (dcomp s delta)) (GS s)) as Rc.
  exact (cper_move _ _ _ _ _ _ _ _ _ (GR s) (GS s) (ceenv_ren_id _) (seq_refl _) (Ev s x t) (Ev s x t) Rc Rc
    (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ (cgv_at _ _ _ _ _ _ _ _ Vt) (Hon s x Hs))).
Qed.

(** The tube where its cofibration holds. *)
Let Tube s x (Hs : Semantics.sat (dcomp s delta) a) :
  gl_one l A (cenv_shift s rho) (dscons x (dcomp s delta)) (dctx s Delta) (ty_dsubst (dscons x s) A')
    (tm_dsubst (dscons x s) ti) (ctube t rho delta s x).
Proof.
  destruct (It _ _ _ _ (Hon s x Hs)) as (k & X & Gx).
  pose proof (creg_eval t _ (dscons x (dcomp s delta)) (GS s)) as Rc.
  pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ (GR s) (GS s) (ceenv_ren_id _) (seq_refl _) Rc (Ev s x t) Gx) as G1.
  rewrite Tm in G1.
  exact (gl_id _ _ _ _ _ _ _ _ (GS s) Rc (gl_lower _ _ _ _ _ _ _ _ _ _ (GS s) (Pt s x Hs) (Line s x) G1)).
Qed.

Let TubeTie s x (Hs : Semantics.sat (dcomp s delta) a) :
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') (tm_dsubst (dscons x s) ti) (ctube t rho delta s x).
Proof.
  pose proof (ggenv_tm_tie _ _ _ _ _ _ _ _ _ _ _ Vt (Hon s x Hs)) as H.
  rewrite Ty, Tm in H.
  exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (GS s)) (Ev s x t) H).
Qed.

(** The base. *)
Let Hz := ggenv_line r1 _ _ _ _ _ _ _ _ _ Hg.

Let Base : gl l A rho (dscons r1 delta) Delta (ty_dsubst1 r1 A') bi (ceval b rho delta).
Proof.
  destruct (Ib _ _ _ _ Hg) as (k & X & Gx).
  pose proof Hz as ((Hs & _ & _ & _ & _ & _) & _).
  pose proof (CA _ _ _ _ _ Hs G G (ggenv_cgsub _ _ _ _ _ _ _ _ _ Hz)) as C; rewrite ty_subst_id in C.
  pose proof (proj1 (cper_ty1 _ _ _ _ _ _ G) (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ (cgv_at _ _ _ _ _ _ _ _ Vb) Hg))
    as P.
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G G (cteq_sym _ _ _ _ _ _ _ G G (cteq_point_ty1 _ _ _ _ _ G C)) P Gx) as G1.
  pose proof (IA _ _ _ _ Hz) as Y; rewrite <- ty_line_inst in Y.
  exact (gl_lower _ _ _ _ _ _ _ _ _ _ G P Y G1).
Qed.

Let BaseTie : gtie Delta (ty_dsubst1 r1 A') bi (ceval b rho delta).
Proof.
  pose proof (ggenv_tm_tie _ _ _ _ _ _ _ _ _ _ _ Vb Hg) as H.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1 in H; exact H.
Qed.

(** The model. *)
Let Hid : forall X, ty_subst (dlift var) X = X.
Proof. intros X; rewrite (ty_subst_ext X (dlift var) var) by (intros n; reflexivity); apply ty_subst_id. Qed.

Let Hmd : forall u, tm_subst (dlift var) u = u.
Proof. intros u; rewrite (tm_subst_ext u (dlift var) var) by (intros n; reflexivity); apply tm_subst_id. Qed.

Let Model : ckan_prem l A A rho rho delta r r r' r' a a t t b b.
Proof.
  pose proof Hg as ((Hs & _) & _).
  pose proof (cgsem_com_prem phi Gamma PT cg kg l A A r r r' r' a a t t b b delta var rho var rho CA
    (Entailment.E_refl _ _) (Entailment.E_refl _ _) (Entailment.entails_head _ _) (Entailment.entails_head _ _)
    (cgv_at _ _ _ _ _ _ _ _ Vt) (cgv_at _ _ _ _ _ _ _ _ Vb) Ctb Hs G G (ggenv_cgsub _ _ _ _ _ _ _ _ _ Hg)) as M.
  rewrite Hid, Hmd, tm_subst_id in M; exact M.
Qed.

(** The line's generic instance, related to its closure. *)
Let Rel : gty_rel (dshift_ctx Delta) A' A (cenv_shift dshift rho) (dup delta).
Proof.
  pose proof (ggenv_ty_rel _ _ _ _ _ _ _ _ _ _ HA (Hl dshift (dvar 0))) as H.
  rewrite Ty, ty_dsubst_dscons_shift, dctx_dshift in H.
  exact (gty_rel_eenv _ _ _ _ _ _ _ (GR dshift) (GS dshift) (ceenv_ren_id _) (seq_refl _) H).
Qed.

Let HK : kan_ok [] Delta A' r1 r2 (csubst delta a) ti bi.
Proof.
  pose proof (proj1 (tm_eq_has_ty _ _ _ _ _ (Hc _ _ _ _ Hg))) as T1; cbn [tm_dsubst tm_subst] in T1.
  exact (com_inv _ _ _ _ _ _ _ _ _ T1).
Qed.

Theorem ggsem_com_prem : gcom_prem l A rho delta Delta A' r r' a ti bi t b.
Proof.
  constructor;
    [exact Line1 | exact HK | exact Tube | exact TubeTie | exact Base | exact BaseTie | exact Model | exact Rel].
Qed.

End Prem.

(** * The rule *)

(** The composition of the rule [T_com] is glued where its line is
    glued, valid and Kan at each guarded instance, at a level of the
    line. *)
Theorem ggsem_com_at l phi Gamma PT cg kg A r r' a t b :
  ggtm_eq phi Gamma PT cg kg (com A r r' a t b) (com A r r' a t b) (ty_dsubst1 r' A) ->
  cgsem_tm_eq phi Gamma PT cg kg (com A r r' a t b) (com A r r' a t b) (ty_dsubst1 r' A) ->
  (forall Delta tau rho delta, ggenv (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg)
     (tm_dshift kg) Delta tau rho delta -> gty l A rho delta Delta (ty_subst tau (ty_dsubst delta A))) ->
  cgline_lvl phi Gamma PT cg kg l A A ->
  (forall zeta, cgsem_ty_eq (map (csubst zeta) (cshift_ctx phi)) (dctx zeta (dshift_ctx Gamma))
     (ty_dsubst zeta (ty_dshift PT)) (csubst zeta (cshift cg)) (tm_dsubst zeta (tm_dshift kg))
     (ty_dsubst zeta A) (ty_dsubst zeta A)) ->
  ggsem_tm (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) t A ->
  cgv_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift PT) (cshift cg) (tm_dshift kg) t t A ->
  ggsem_tm phi Gamma PT cg kg b (ty_dsubst1 r A) -> cgv_eq phi Gamma PT cg kg b b (ty_dsubst1 r A) ->
  cgsem_tm_eq (a :: phi) Gamma PT cg kg (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  (forall Delta tau rho delta, ggenv phi Gamma PT cg kg Delta tau rho delta ->
     kvalid l A (cenv_shift dshift rho) (dup delta)) ->
  (forall Delta tau rho delta, ggenv phi Gamma PT cg kg Delta tau rho delta -> gkanv l A rho delta) ->
  ggsem_tm phi Gamma PT cg kg (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros Hc Cc IA CA HA It Vt Ib Vb Ctb Kv K.
  apply (ggsem_tm_intro _ _ _ _ _ _ _ l); intros Delta tau rho delta Hg.
  pose proof Hg as ((_ & _ & _ & G & _) & _).
  pose proof (K _ _ _ _ Hg (Kv _ _ _ _ Hg) _ _ _ _ _ _ _ _ _
    (ggsem_com_prem l phi Gamma PT cg kg A r r' a t b Delta tau rho delta Hc IA CA HA It Vt Ib Vb Ctb Hg)) as Gc.
  pose proof (ggenv_line (dsubst delta r') _ _ _ _ _ _ _ _ _ Hg) as Hz; pose proof Hz as ((Hs & _) & _).
  pose proof (CA _ _ _ _ _ Hs G G (ggenv_cgsub _ _ _ _ _ _ _ _ _ Hz)) as C; rewrite ty_subst_id in C.
  pose proof (proj1 (cper_ty1 _ _ _ _ _ _ G) (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Cc Hg)) as P.
  cbn [tm_dsubst tm_subst]; rewrite ty_dsubst_dsubst1, ty_subst_dsubst1.
  destruct (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ G G (cteq_point_ty1 _ _ _ _ _ G C) (proj2 (cper_ty1 _ _ _ _ _ _ G) P) Gc)
    as (P1 & E1 & D1 & He).
  exists P1, E1; exact (Logic.conj D1 He).
Qed.
