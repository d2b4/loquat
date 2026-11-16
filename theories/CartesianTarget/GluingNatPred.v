(** The predecessor of a scrutinee of C5's natural numbers that reads a
    successor, in C5's gluing (Gluing.v), toward the rule of [natrec]
    (GluingSemantic.v's judgments). Where a computation [X] reads a
    successor at the identity stage, it reads one at every stage
    ([cnf_succ_all]), and its predecessor [cpred X] (NbeNeNatrec.v) is
    glued to the predecessor [tpred u] (GluingComNat.v) of a term [u]
    glued to [X] ([gnf_pred], [gl_pred]): at each stage [u] equals the
    successor of a term with the normal form of the predecessor
    ([nf_of_succ_inv]), which [tpred u] equals. The evaluation of
    [tpred] is cofinal with the predecessor of the evaluated scrutinee
    ([ccof_eval_tpred]), uniformly over the stages since the scrutinee
    reads only successors, so [tpred u] is tied to [cpred X]
    ([gtie_pred]), and a glued substitution whose head is [u] glued to
    [X] moves to one whose head is [tpred u] glued to [cpred X]
    ([genv_pred]). Part (n5d5e2a) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemNatrecStage.v
    ([nat_rel_pred]) and GluingS1indExt.v ([genv_s1_ext]). C4 has no
    natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import GluingComNat GluingBaseRules NbeNeNatrec NbeSemNatrecStage
  NbeS1Agree NbeRenLaws NbeSemComplete GluingWeaken.
Import ListNotations.

(** * Readings of a scrutinee that reads successors *)

Lemma rle_nf_l v b : rle (RNf v) b -> b = RNf v.
Proof. destruct b; cbn; intros H; try contradiction; try discriminate; congruence. Qed.

(** A monotone computation that reads a successor at every stage reads
    only successors. *)
Lemma cnf_succ_read x m s v : cmono x -> (forall s, exists t, cnf x s (tsucc t)) -> x m s = RNf v ->
  exists t, v = tsucc t.
Proof.
  intros M Hs E; destruct (Hs s) as (t & m0 & H); exists t.
  specialize (H (Nat.max m m0) ltac:(lia)).
  pose proof (M m (Nat.max m m0) ltac:(lia) s) as L; rewrite E in L.
  rewrite (rle_nf_l _ _ L) in H; cbn in H; congruence.
Qed.

(** A numeral that reads a successor at the identity stage reads one at
    every stage. *)
Lemma cnf_succ_all X t : creg X -> cnumeric X -> cnf X dvar (tsucc t) -> forall s, exists u, cnf X s (tsucc u).
Proof.
  intros R N H s; destruct (cnf_succ_later X dvar t N H s) as (u & Hu).
  exists u; exact (cnf_seq _ _ _ _ R (dcomp_id_r s) Hu).
Qed.

(** * The evaluation of [tpred] *)

(** [natrec] whose step is the predecessor's variable, over a scrutinee
    that reads only successors, is cofinal with its predecessor, with a
    fuel offset uniform over the stages. *)
Lemma ccof_cnatrec_pred E delta wz x : creg x -> (forall m s, rnfs (x m s)) ->
  (forall s, exists t, cnf x s (tsucc t)) -> ccof (cnatrec TNat (var 1) E delta wz x) (cpred x).
Proof.
  intros Rx B Hs; pose proof (proj1 Rx) as M.
  assert (Hx : forall m s, x m (dcomp dvar s) = RBot \/
    exists u, x m (dcomp dvar s) = RNf (tsucc u) /\ x m s = RNf (tsucc u)).
  { intros m s; destruct (B m (dcomp dvar s)) as [E1 | (v & E1)]; [now left | right].
    destruct (cnf_succ_read _ _ _ _ M Hs E1) as (u & ->); exists u; split; [exact E1 |].
    exact (creg_nf _ _ _ _ _ Rx (dcomp_id_l s) E1). }
  split; intros m.
  - exists m; intros sigma.
    destruct m as [| [| n]]; [exact I | exact I |].
    cbn [cnatrec vnatrec vshift].
    change (vshift sigma (x (S n)) dvar) with (x (S n) (dcomp dvar sigma)).
    destruct (Hx (S n) sigma) as [E1 | (u & E1 & E2)]; rewrite E1; [exact I |].
    destruct n as [| n]; [exact I |].
    change (rle (vpred (vshift sigma (x (S (S n)))) dvar) (vpred (x (S (S (S n)))) sigma)).
    unfold vpred, vshift; rewrite E1.
    pose proof (M (S (S n)) (S (S (S n))) ltac:(lia) sigma) as L; rewrite E2 in L.
    rewrite (rle_nf_l _ _ L); exact (rle_refl _).
  - exists (S (S (S m))); intros sigma.
    change (rle (vpred (x m) sigma) (cnatrec TNat (var 1) E delta wz x (S (S (S m))) sigma)).
    destruct (B m sigma) as [E1 | (v & E1)]; unfold vpred at 1; rewrite E1; [exact I |].
    destruct (cnf_succ_read _ _ _ _ M Hs E1) as (u & ->).
    pose proof (M m (S (S m)) ltac:(lia) sigma) as L; rewrite E1 in L.
    pose proof (creg_nf _ _ _ _ _ Rx (seq_sym _ _ (dcomp_id_l sigma)) (rle_nf_l _ _ L)) as E2.
    cbn [cnatrec vnatrec].
    change (vshift sigma (x (S (S m))) dvar) with (x (S (S m)) (dcomp dvar sigma)); rewrite E2.
    cbn [eval econs]; unfold vpred, vshift; rewrite E2; exact (rle_refl _).
Qed.

Lemma ccof_eval_tpred v E delta : cereg E -> (forall m s, rnfs (ceval v E delta m s)) ->
  (forall s, exists t, cnf (ceval v E delta) s (tsucc t)) ->
  ccof (ceval (tpred v) E delta) (cpred (ceval v E delta)).
Proof.
  intros G B Hs; refine (ccof_trans _ _ _ (ccof_natrec _ _ _ _ _ _ G) _).
  exact (ccof_cnatrec_pred _ _ _ _ (creg_eval _ _ _ G) B Hs).
Qed.

(** The predecessor of a renamed computation reading normal forms. *)
Lemma comp_eq_cpred_ren xi c : (forall m s, rnfs (c m s)) -> comp_eq (cpred (cren xi c)) (cren xi (cpred c)).
Proof.
  intros B m s; unfold cpred, cren, vpred, vren.
  destruct (B m s) as [E1 | (v & E1)]; rewrite E1; [apply req_refl |].
  destruct v; cbn; apply req_refl.
Qed.

(** * The predecessor glued and tied *)

(** At the identity stage. *)
Lemma gnf_pred Delta u x : cmono x -> (forall m s, rnfs (x m s)) -> (forall s, exists t, cnf x s (tsucc t)) ->
  gnf Delta TNat u x -> gnf Delta TNat (tpred u) (cpred x).
Proof.
  intros M B Hs H m; destruct (H m) as (_ & F); unfold cpred, vpred.
  destruct (B m dvar) as [E1 | (v & E1)]; rewrite E1; [split; [exact I | intros t Ht; discriminate] |].
  destruct (cnf_succ_read _ _ _ _ M Hs E1) as (w & ->).
  split; [exact I |]; intros t Ht; injection Ht as <-.
  rewrite E1 in F; destruct (nf_of_succ_inv _ _ _ (F _ eq_refl)) as (v & Ev & Nv).
  pose proof (nf_of_typed _ _ _ _ Nv) as Tv.
  pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Tv) as HD.
  refine (nf_conv _ _ _ _ _ _ Nv _ (TE_refl _ _ _ (W_nat _ _ HD))).
  exact (E_sym _ _ _ _ _ (E_trans _ _ _ _ _ _ (tpred_cong _ _ _ _ Ev) (tpred_succ _ _ _ Tv))).
Qed.

(** At every stage, at any closure of the natural numbers. *)
Lemma gl_pred l rho delta rho' delta' Delta u X : creg X -> cnumeric X -> (forall s, exists t, cnf X s (tsucc t)) ->
  gl l TNat rho delta Delta TNat u X -> gl l TNat rho' delta' Delta TNat (tpred u) (cpred X).
Proof.
  intros RX NX HX H sigma; destruct (H sigma) as (P & E & D & He).
  destruct (glu_nat_inv _ _ _ _ _ _ D) as (_ & SE).
  destruct (proj1 (SE _ _ _ _) He) as ((_ & Tu & _) & Nu).
  pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Tu) as HD.
  eexists; eexists; split; [apply glu_nat; [apply gty_same_refl | apply gtm_same_refl] |].
  split; [split; [| split; [| exact (tyof_nat_self _ _ _ HD)]] |].
  - exact (creg_shift sigma _ (creg_cpred _ RX)).
  - exact (tpred_typed _ _ _ Tu).
  - exact (gnf_pred _ _ (comp_shift sigma X) (proj1 (creg_shift sigma _ RX)) (fun m s => proj1 NX m (dcomp s sigma))
      (fun s => HX (dcomp s sigma)) Nu).
Qed.

(** Tied: under every stage and renaming, the evaluation of [tpred u] is
    related at [nat] to the predecessor of the computation [u] is tied
    to. *)
Lemma gtie_pred Delta u X : creg X -> cnumeric X -> (forall s, exists t, cnf X s (tsucc t)) ->
  gtie Delta TNat u X -> gtie Delta TNat (tpred u) (cpred X).
Proof.
  intros RX NX HX Y tau xi D Hxi HD; specialize (Y tau xi D Hxi HD); cbn [ty_ren ty_dsubst] in Y |- *.
  pose proof (cereg_cenv_ctx D (fun k => k)) as Gi.
  set (a := ceval (tm_ren xi (tm_dsubst tau u)) (cenv_id D) dvar) in Y.
  set (b := cren xi (comp_shift tau X)) in Y.
  pose proof (proj1 (cper_nat_iff _ _ _ _ Gi) Y) as Hn; pose proof Hn as (Ra & Rb & Na & Nb & _).
  assert (Hb : forall s, exists t, cnf b s (tsucc t)).
  { intros s; destruct (HX (dcomp s tau)) as (t & Ht); exists (tm_ren xi t); exact (cnf_ren xi _ _ _ Ht). }
  assert (Ha : forall s, exists t, cnf a s (tsucc t)).
  { intros s; destruct (Hb s) as (t & Ht); exists t; exact (proj2 (nat_rel_cnf _ _ _ _ Hn) Ht). }
  destruct (Ha dvar) as (t0 & H0).
  pose proof (nat_rel_pred a b dvar t0 Hn H0) as Hp.
  pose proof (proj2 (cper_nat_iff (cenv_id D) dvar _ _ Gi) Hp) as P.
  pose proof (creg_cpred _ Ra) as Rpa; pose proof (creg_cpred _ Rb) as Rpb.
  apply (cper_ext _ _ _ _ _ _ _ Gi (comp_eq_shift_dvar _ Rpa) (comp_eq_shift_dvar _ Rpb) Rpa Rpb) in P.
  refine (cper_l_ccof _ _ _ _ _ _ Gi (creg_eval _ _ _ Gi) (ccof_sym _ _ (ccof_eval_tpred _ _ _ Gi (proj1 Na) Ha)) _).
  refine (cper_ext _ _ _ _ _ _ _ Gi (comp_eq_refl _) (comp_eq_cpred_ren xi _ (fun m s => proj1 NX m (dcomp s tau)))
    Rpa _ P).
  exact (creg_ren xi _ (creg_cpred _ (creg_shift tau _ RX))).
Qed.

(** * A glued substitution moved to the predecessor *)

Theorem genv_pred phi Gamma Delta tau rho delta u X t :
  genv phi (TNat :: Gamma) Delta (scons u tau) (ccons X rho) delta -> cnf X dvar (tsucc t) ->
  genv phi (TNat :: Gamma) Delta (scons (tpred u) tau) (ccons (cpred X) rho) delta.
Proof.
  intros Hg Ht; pose proof Hg as (_ & HG & _ & Gr & _ & H).
  pose proof (genv_tail _ _ _ _ _ _ _ Hg) as Hg1; pose proof Hg1 as (_ & HG1 & _ & Gt & _).
  destruct (H 0 TNat (in_here _ _)) as (Y & l & Gu); cbn in Y, Gu.
  pose proof (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg) as P; cbn in P.
  pose proof (proj1 (cper_nat_iff _ _ _ _ Gr) P) as Hn; pose proof Hn as (RX & _ & NX & _).
  pose proof (cnf_succ_all _ _ RX NX Ht) as HX.
  pose proof (creg_cpred _ RX) as Rp.
  assert (Pp : cper TNat (fun k => ccons X rho (S k)) delta (cpred X) (cpred X)).
  { pose proof (nat_rel_pred X X dvar t Hn Ht) as Hp.
    apply (proj2 (cper_nat_iff _ delta _ _ Gt)) in Hp.
    exact (cper_ext _ _ _ _ _ _ _ Gt (comp_eq_shift_dvar _ Rp) (comp_eq_shift_dvar _ Rp) Rp Rp Hp). }
  exact (genv_cons _ _ _ _ _ _ _ _ _ l Hg1 (W_nat _ _ HG1) Pp (gtie_pred _ _ _ RX NX HX Y)
    (gl_pred _ _ _ _ _ _ _ _ RX NX HX Gu)).
Qed.

(** * Examples *)

(** The predecessor of one, read as the constant one, is related to zero at the identity
    stage. *)
Example gnf_pred_one : gnf [] TNat (tpred (tsucc tzero)) (cpred (fun _ _ => RNf (tsucc tzero))).
Proof.
  pose proof (C_nil []) as Hc.
  assert (T0 : has_ty [] [] tzero TNat) by exact (T_zero _ _ Hc).
  apply gnf_pred.
  - intros m m' _ s; exact (rle_refl _).
  - intros m s; right; eexists; reflexivity.
  - intros s; exists tzero, 0; intros m _; reflexivity.
  - intros m; split; [exact I |]; intros t Ht; injection Ht as <-.
    exact (nf_succ _ _ _ _ (Typing.E_refl _ _ _ _ (T_succ _ _ _ T0)) (nf_zero _ _ (Typing.E_refl _ _ _ _ T0))).
Qed.
