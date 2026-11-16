(** The induction that glues C5's [natrec]: GluingNatrecIh.v's motive
    [natrec_ih] holds at every scrutinee ([natrec_ih_glued]). A glued
    substitution whose head is the scrutinee [u] glued to [X] says that
    [X] is a regular numeric computation, reading a normal form at the
    identity stage that [u] has ([natrec_ih_head]); the cases at zero, at
    a neutral and at a successor are [natrec_ih_zero], [natrec_ih_ne] and
    GluingNatrecSucc.v's [natrec_ih_succ], the last from the motive at the
    predecessor at every later stage. That comes by induction on [nwf] of
    the readings ([natrec_ih_wf]), up to a stage the readings are shifted
    by, since the predecessor at a later stage reads what the scrutinee
    reads there. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemNatrec.v ([natrec_nwf])
    and GluingS1indInd.v ([s1ind_ih_gs1]), whose headers give the
    sources. C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingNatrecSucc GluingNatrecIh GluingNatPred GluingComNat GluingBaseRules NbeNeNatrec
  NbeSemNatrecStage GluingWeaken NbeRenSumId.
Import ListNotations.

Section Ind.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (z s : tm).
Hypotheses (HC : wf_ty phi (TNat :: Gamma) C) (Tz : has_ty phi Gamma z (ty_subst1 tzero C))
  (Ts : has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C))
  (IC : gsem_ty phi (TNat :: Gamma) C) (Iz : gsem_tm phi Gamma z (ty_subst1 tzero C))
  (Is : gsem_tm phi (C :: TNat :: Gamma) s (natrec_step_ty C)).

(** A glued substitution's head reads a normal form at the identity stage
    that the scrutinee has. *)
Lemma natrec_ih_head Delta u X tau rho delta :
  genv phi (TNat :: Gamma) Delta (scons u tau) (ccons X rho) delta ->
  creg X /\ cnumeric X /\ exists t, cnf X dvar t /\ nf_of Delta TNat u t.
Proof.
  intros Hg; pose proof Hg as (_ & _ & _ & Gx & _ & H).
  pose proof (proj1 (cper_nat_iff _ _ _ _ Gx) (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg)) as (RX & _ & NX & _ & Hnf).
  cbn in RX, NX, Hnf.
  split; [exact RX | split; [exact NX |]].
  destruct (Hnf dvar) as (t & Ht & _); exists t; split; [exact Ht |].
  destruct (H 0 TNat (in_here _ _)) as (_ & l & Gu); cbn in Gu.
  destruct (Gu dvar) as (P & E & D & He).
  destruct (glu_nat_inv _ _ _ _ _ _ D) as (_ & SE).
  destruct (proj1 (SE _ _ _ _) He) as (_ & Nu).
  destruct (cnf_ext _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ RX)) Ht) as (m0 & Hm).
  destruct (Nu m0) as (_ & F).
  pose proof (F t ltac:(rewrite (Hm m0 (le_n _)); reflexivity)) as N.
  rewrite dctx_id, tm_dsubst_id in N; exact N.
Qed.

(** By induction on [nwf], where the scrutinee's readings, shifted by a
    stage, are within the predicate. *)
Lemma natrec_ih_wf P : nwf P -> (forall s s' t, seq s s' -> P s t -> P s' t) ->
  forall Delta u X tau0, (forall s t, cnf X s t -> P (dcomp s tau0) t) -> natrec_ih phi Gamma C z s Delta u X.
Proof.
  intros HP; induction HP as [P _ IH]; intros HPs Delta u X tau0 HX tau rho delta Hg L Pg Eg D.
  destruct (natrec_ih_head _ _ _ _ _ _ Hg) as (RX & NX & t & Ht & Nu).
  assert (Hc : t = tzero \/ (exists w, t = tsucc w) \/ (t <> tzero /\ forall w, t <> tsucc w))
    by (destruct t; eauto; right; right; split; intros; discriminate).
  destruct Hc as [-> | [(w & ->) | (Hz & Hs)]].
  - exact (natrec_ih_zero phi Gamma C z s HC Tz Ts IC Iz Is Delta u X Ht Nu tau rho delta Hg L Pg Eg D).
  - refine (natrec_ih_succ phi Gamma C z s HC Tz Ts IC Iz Is Delta u X w Ht Nu _ tau rho delta Hg L Pg Eg D).
    (* The predecessor at every later stage reads within the predicate after the successor. *)
    intros sigma; refine (IH (dcomp dvar tau0) w (HX _ _ Ht) _ _ _ _ sigma _).
    + intros s1 s2 t1 H12 H1; exact (HPs _ _ _ (dcomp_seq _ _ _ _ H12 (seq_refl _)) H1).
    + intros s0 u0 H0.
      destruct (cnf_succ_all _ _ RX NX Ht sigma) as (w' & Hw').
      pose proof (cnumeric_pred _ _ _ RX NX Hw') as Np.
      change (cnf (cren (fun k => k) (cpred (comp_shift sigma X))) s0 u0) in H0.
      destruct (cnf_ren_inv _ _ _ _ (proj1 (creg_cpred _ (creg_shift sigma _ RX))) (fun m => proj1 Np m s0) H0)
        as (t1 & H1 & ->).
      rewrite tm_ren_id.
      pose proof (HX _ _ (proj1 (cpred_cnf_iff X sigma w' NX Hw' s0 t1) H1)) as HP1.
      exact (HPs _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) (seq_sym _ _ (dcomp_id_l tau0))) HP1).
  - exact (natrec_ih_ne phi Gamma C z s HC Tz Ts IC Iz Is Delta u X t Hz Hs Ht tau rho delta Hg L Pg Eg D).
Qed.

(** The motive at every scrutinee. *)
Theorem natrec_ih_glued Delta u X : natrec_ih phi Gamma C z s Delta u X.
Proof.
  intros tau rho delta Hg.
  destruct (natrec_ih_head _ _ _ _ _ _ Hg) as (RX & NX & _).
  exact (natrec_ih_wf _ (proj2 (proj2 NX)) (fun s0 s' t Hs H => cnf_seq _ _ _ _ RX Hs H) Delta u X dvar
    (fun s0 t H => cnf_seq _ _ _ _ RX (seq_sym _ _ (dcomp_id_r s0)) H) tau rho delta Hg).
Qed.

End Ind.

(** * Examples *)

(** The motive of the predecessor's induction holds at every scrutinee. *)
Example natrec_ih_pred Delta u X : natrec_ih [] [] TNat tzero (var 1) Delta u X.
Proof.
  pose proof (C_nil []) as Hc.
  assert (HC : wf_ty [] [TNat] TNat) by (apply W_nat; constructor; [exact Hc | apply W_nat, Hc]).
  exact (natrec_ih_glued [] [] TNat tzero (var 1) HC (T_zero _ _ Hc) (tpred_step _ _ Hc) (gsem_W_nat _ _)
    (gsem_T_zero _ _) (gsem_var _ _ _ _ (in_there _ _ TNat _ (in_here [] TNat))) Delta u X).
Qed.
