(** The rule [T_s1ind] in C5's semantic judgments (GluingSemantic.v):
    [gsem_T_s1ind]. Under a glued substitution, the scrutinee's glued
    computation extends it (GluingEnvExtend.v's [genv_cons]) and is
    glued at the circle, so GluingS1indInd.v's [s1ind_ih_gs1] glues the
    [s1ind] at the motive there to the evaluation of the [s1ind] of the
    variable at the extended environment. That evaluation is similar to
    the [s1ind] at the scrutinee read through the extended environment
    ([csim_s1ind_var0]), which is cofinal with the [s1ind] at the
    scrutinee ([ccof_s1ind_var0]); so the model relates the two, and
    GluingEquivFun.v's [glu_along] moves the gluing to the instance's
    closure. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingS1indRule.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Export GluingS1indInd.
From Loquat.CartesianTarget Require Import EvalStageExt NbeSimClo GluingKanAt GluingKanLeaves Presupposition.
Import ListNotations.

(** * The [s1ind] of the variable in the model *)

Section Var0.

Variables (C : ty) (b l x : tm) (rho : cenv) (delta : stage).
Hypothesis (G : cereg rho).

Local Notation X := (ceval x rho delta).

(** The [s1ind] at the scrutinee, its scrutinee read as the variable of the extended
    environment. *)
Definition s1ind_var0_mid : comp := fun m sigma => match m with
  | 0 => RBot
  | S n => vs1ind n C (venv sigma (cat rho (S n))) (dcomp sigma delta)
      (vshift sigma (eval n b (cat rho (S n)) delta)) (vshift sigma (eval n (plam l) (cat rho (S n)) delta))
      (vshift sigma (eval n (var 0) (cat (ccons X rho) (S n)) delta))
  end.

Let GX : cereg (ccons X rho) := cereg_ccons _ _ (creg_eval x _ delta G) G.

Lemma csim_s1ind_var0 :
  csim (ceval (s1ind (ty_ren (up_ren S) C) (tm_ren S b) (tm_ren S l) (var 0)) (ccons X rho) delta)
    s1ind_var0_mid.
Proof.
  intros [| n] sigma; [reflexivity |].
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sim n)))))))))))))) as Hs.
  specialize (Hs C S dvar); rewrite ty_dsubst_id in Hs.
  assert (Ee : env_sim S (cat (ccons X rho) (S n)) (cat rho (S n))) by (intros k; apply vsim_refl).
  assert (Et : forall t, vsim (eval n (tm_ren S t) (cat (ccons X rho) (S n)) delta) (eval n t (cat rho (S n)) delta)).
  { intros t; pose proof (proj1 (eval_sim n) t S dvar _ _ delta delta Ee (fun i => eq_refl)) as H.
    rewrite tm_dsubst_id in H; exact H. }
  apply Hs; [intros k; apply vsim_refl | intros i; reflexivity | intros s; apply Et | intros s; apply (Et (plam l))
    | intros s; apply vsim_refl].
Qed.

Lemma ccof_s1ind_var0 : ccof s1ind_var0_mid (ceval (s1ind C b l x) rho delta).
Proof.
  split; intros [| n]; [exists 0; intros s; exact I | | exists 0; intros s; exact I |];
    exists (S (S n)); intros sigma; rewrite ?ceval_cs1w; cbn [s1ind_var0_mid cs1w].
  all: apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono n (S n) ltac:(lia)))))))))))))));
    [apply env_le_venv, cat_le; [exact G | lia] | apply seq_refl
    | apply vle_shift; intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]]
    | apply vle_shift; intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]] | apply vle_shift; intros s].
  (* The scrutinee read through the extended environment is the scrutinee's computation, at one more fuel. *)
  - destruct n as [| n]; [exact I |].
    exact (eval_le (S (S n)) (S (S n)) x (cat rho (S (S n))) (cat rho (S (S (S n)))) delta s (le_n _)
      (cat_le _ _ _ G (le_S _ _ (le_n _)))).
  - exact (eval_le n (S (S n)) x (cat rho (S n)) (cat rho (S (S n))) delta s (le_S _ _ (le_S _ _ (le_n _)))
      (cat_le _ _ _ G (le_S _ _ (le_n _)))).
Qed.

Lemma creg_s1ind_var0_mid : creg s1ind_var0_mid.
Proof.
  split.
  - intros [| n] [| n'] Hn s; [exact I | exact I | lia |]; cbn [s1ind_var0_mid].
    pose proof (cat_le rho (S n) (S n') G ltac:(lia)) as L.
    pose proof (cat_le (ccons X rho) (S n) (S n') GX ltac:(lia)) as L'.
    apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono n n' ltac:(lia))))))))))))))).
    + apply env_le_venv, L.
    + apply seq_refl.
    + apply vle_shift; intros s'; apply eval_le; [lia | exact L].
    + apply vle_shift; intros s'; apply eval_le; [lia | exact L].
    + apply vle_shift; intros s'; apply eval_le; [lia | exact L'].
  - intros [| n] s s' Hs; [reflexivity |]; cbn [s1ind_var0_mid].
    assert (R : erel (cat rho (S n)) (cat rho (S n))) by (intros k; exact (proj2 (G k) (S n))).
    assert (R' : erel (cat (ccons X rho) (S n)) (cat (ccons X rho) (S n))) by (intros k; exact (proj2 (GX k) (S n))).
    assert (Ve : forall E t, erel E E -> vrel (eval n t E delta) (eval n t E delta))
      by (intros E t RE; apply (proj1 (eval_vrel n)); [exact RE | apply seq_refl]).
    apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_vrel n)))))))))))))).
    + apply erel_venv; [exact R | exact Hs].
    + apply dcomp_seq; [exact Hs | apply seq_refl].
    + apply vrel_shift; [apply Ve, R | exact Hs].
    + apply vrel_shift; [apply Ve, R | exact Hs].
    + apply vrel_shift; [apply Ve, R' | exact Hs].
Qed.

End Var0.

(** * The rule *)

Theorem gsem_T_s1ind phi Gamma C b l x : wf_ty phi (TS1 :: Gamma) C -> has_ty phi Gamma b (ty_subst1 tbase C) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
  tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) -> has_ty phi Gamma x TS1 ->
  gsem_ty phi (TS1 :: Gamma) C -> gsem_tm phi Gamma b (ty_subst1 tbase C) ->
  gsem_tm (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  gsem_tm phi Gamma x TS1 ->
  gsem_tm phi Gamma (s1ind C b l x) (ty_subst1 x C).
Proof.
  intros HC Tb Tl Tl0 Tl1 Tx IC Ib Il Ix.
  pose proof (has_ty_wf_ctx _ _ _ _ Tx) as HG.
  destruct (gsem_ty_subst1 _ _ _ _ _ (W_s1 _ _ HG) HC Tx (gsem_W_s1 _ _) IC Ix) as (L & HL).
  apply (gsem_tm_intro _ _ _ _ L); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (gty_at _ _ _ _ _ _ Gr (HL _ _ _ _ Hg)) as (P' & E' & D' & _).
  exists P', E'; split; [exact D' |].
  pose proof (creg_eval x _ delta Gr) as RX.
  pose proof (cereg_ccons _ _ RX Gr) as GX.
  (* The glued substitution extended by the scrutinee's glued computation. *)
  destruct (gsem_tm_inst _ _ _ _ (gsem_W_s1 _ _) Ix _ _ _ _ Hg) as (lu & Gu).
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tx Hg) as Px.
  pose proof (genv_cons _ _ _ _ _ _ _ _ _ _ Hg (W_s1 _ _ HG) Px (genv_tm_tie _ _ _ _ _ _ _ _ Tx Hg) Gu) as Hg1.
  pose proof (gl_one_s1 _ _ _ _ _ _ _ (gl_one_of_gl _ _ _ _ _ _ _ _ Gr RX Gu)) as Gs.
  (* The [s1ind] glued at the motive there, by the induction on [gs1]. *)
  pose proof IC as (lC & ICl).
  destruct (gty_at _ _ _ _ _ _ GX (ICl _ _ _ _ Hg1)) as (P & E & D & _).
  pose proof (s1ind_ih_gs1 phi Gamma C b l HC IC Tb Tl Tl0 Tl1 Ib Il Delta _ _ Gs tau rho delta Hg1 lC P E D) as R.
  (* Moved along the model to the instance's closure. *)
  destruct (genv_family_at _ _ _ _ _ _ _ _ _ HC Tx Hg) as (k & K).
  pose proof (genv_tm_cper _ _ _ _ _ _ _ _ (T_s1ind _ _ _ _ _ _ HC Tb Tl Tl0 Tl1 Tx) Hg) as P0.
  destruct (ccof_s1ind_var0 C b l x rho delta Gr) as (L1 & L2).
  pose proof (cper_l_ccof _ _ _ _ _ _ Gr (creg_s1ind_var0_mid C b l x rho delta Gr) (Logic.conj L2 L1) P0) as P1.
  pose proof (cper_csim _ _ _ _ _ _ _ Gr (creg_eval _ _ delta GX) (creg_eval _ _ delta Gr)
    (csim_s1ind_var0 C b l x rho delta) (csim_refl _) P1) as P2.
  rewrite ty_inst_subst1; cbn [tm_dsubst tm_subst].
  exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ GX Gr K P2 D D' R).
Qed.

(** * Examples *)

(** [s1ind] at [base] with constant branches is glued in the empty context. *)
Example gsem_s1ind_base : gsem_tm [] [] (s1ind TBool ttrue ttrue tbase) TBool.
Proof.
  pose proof (C_nil []) as Hc.
  pose proof (C_cons _ _ _ Hc (W_s1 _ _ Hc)) as Hc1.
  refine (gsem_T_s1ind [] [] TBool ttrue ttrue tbase (W_bool _ _ Hc1) (T_true _ _ Hc) _ _ _ (T_base _ _ Hc)
    (gsem_W_bool _ _) (gsem_T_true _ _) (gsem_T_true _ _) (gsem_T_base _ _)).
  - exact (T_true _ _ Hc).
  - exact (Typing.E_refl _ _ _ _ (T_true _ _ Hc)).
  - exact (Typing.E_refl _ _ _ _ (T_true _ _ Hc)).
Qed.
