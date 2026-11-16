(** The rule of [natrec] in C5's semantic judgments (GluingSemantic.v),
    under a glued substitution, at a scrutinee that reads zero at the
    identity stage and is related to zero: the [natrec] is glued as its
    base, along its computation rule at zero ([E_natrec_zero]). A part
    of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, in the form of C5's GluingS1indNf.v
    ([gs1ind_sel], [gs1ind_base]) and GluingIf.v ([gif_const]), whose
    headers give the sources. C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingBranch GluingBaseRules GluingComNat NbeNeNatrec
  NbeSemNatrecStage NbeSemNatrecNe Presupposition GluingReflectPath.
Import ListNotations.

Section NatrecZero.
  Variables (phi : list cof) (Gamma : list ty) (C : ty) (z s x : tm).
  Hypotheses (HC : wf_ty phi (TNat :: Gamma) C) (Tz : has_ty phi Gamma z (ty_subst1 tzero C))
    (Ts : has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C)) (Tx : has_ty phi Gamma x TNat)
    (IC : gsem_ty phi (TNat :: Gamma) C) (Iz : gsem_tm phi Gamma z (ty_subst1 tzero C)).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
  Local Notation z' := (tm_subst tau (tm_dsubst delta z)).
  Local Notation s' := (tm_subst (up (up tau)) (tm_dsubst delta s)).
  Local Notation x' := (tm_subst tau (tm_dsubst delta x)).
  Local Notation X := (ceval x rho delta).
  Local Notation c := (ceval (natrec C z s x) rho delta).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 Hg)).
  Let HG : wf_ctx phi Gamma := proj1 (proj2 Hg).
  Let RX : creg X := creg_eval x _ delta Gr.
  Let Px : cper TNat rho delta X X := genv_tm_cper _ _ _ _ _ _ _ _ Tx Hg.

  Lemma gnatrec_has_ty : has_ty [] Delta (natrec C0 z' s' x') (ty_subst1 x' C0).
  Proof.
    pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ (T_natrec _ _ _ _ _ _ HC Tz Ts Tx)) as H.
    rewrite ty_inst_subst1 in H; exact H.
  Qed.

  Lemma gnatrec_wf : wf_ty [] (TNat :: Delta) C0.
  Proof. exact (proj1 (natrec_inv _ _ _ _ _ _ _ gnatrec_has_ty)). Qed.

  (** A scrutinee equal to a term that selects the base or the step: the
      [natrec] is glued as what it computes to. *)
  Lemma gnatrec_sel t v k L P E : tm_eq [] Delta x' t TNat ->
    (has_ty [] Delta (natrec C0 z' s' t) (ty_subst1 t C0) ->
     tm_eq [] Delta (natrec C0 z' s' t) v (ty_subst1 t C0)) ->
    gl k (ty_subst1 x C) rho delta Delta (ty_subst1 t C0) v c ->
    glu L (ty_subst1 x C) rho delta P E ->
    E Delta (ty_subst1 x' C0) (natrec C0 z' s' x') c.
  Proof.
    intros Eu Hred G D.
    pose proof gnatrec_has_ty as Hs.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD gnatrec_wf (proj1 (tm_eq_has_ty _ _ _ _ _ Eu)) Eu) as Ty.
    destruct (natrec_inv _ _ _ _ _ _ _ Hs) as (_ & Hz' & Hs' & _).
    assert (Es : tm_eq [] Delta (natrec C0 z' s' x') (natrec C0 z' s' t) (ty_subst1 x' C0))
      by exact (E_natrec _ _ _ _ _ _ _ _ _ _ gnatrec_wf (TE_refl _ _ _ gnatrec_wf) (Typing.E_refl _ _ _ _ Hz')
        (Typing.E_refl _ _ _ _ Hs') Eu).
    pose proof (E_conv _ _ _ _ _ _ Es Ty) as Es'.
    pose proof (E_trans _ _ _ _ _ _ Es' (Hred (proj2 (tm_eq_has_ty _ _ _ _ _ Es')))) as Er.
    pose proof (gl_conv _ _ _ _ _ _ _ _ _ _ Gr G (TE_sym _ _ _ _ Ty) (E_sym _ _ _ _ _ Er)) as G'.
    exact (gl_self _ _ _ _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) D G').
  Qed.

  (** A scrutinee reading zero at the identity stage reads it at every stage. *)
  Lemma gnatrec_zero_all : cnf X dvar tzero -> forall s0, cnf X s0 tzero.
  Proof.
    intros Hc s0.
    destruct (proj1 (cper_nat_iff _ _ _ _ Gr) Px) as (_ & _ & NX & _).
    destruct (proj1 (proj2 NX) dvar s0 tzero Hc) as (t' & Ht' & Hs); cbn in Hs; subst t'.
    exact (cnf_seq _ _ _ _ RX (dcomp_id_r s0) Ht').
  Qed.

  (** A scrutinee reading zero: the [natrec] is glued as its base. *)
  Lemma gnatrec_zero L P E : cnf X dvar tzero -> nf_of Delta TNat x' tzero ->
    glu L (ty_subst1 x C) rho delta P E -> E Delta (ty_subst1 x' C0) (natrec C0 z' s' x') c.
  Proof.
    intros Hc Nu D.
    pose proof (gnatrec_zero_all Hc) as Hall.
    (* In the model, the scrutinee is related to zero, and the [natrec] to its base. *)
    assert (H0 : cper TNat rho delta X (ceval tzero rho delta)).
    { pose proof (cper_nat_rnf tzero _ delta Gr) as P0; destruct (cper_reg _ _ _ _ _ P0) as (R0 & _).
      refine (cper_r_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (ccof_eval_zero _ _) _).
      apply (cper_nat_iff _ _ _ _ Gr); pose proof (proj1 (cper_nat_iff _ _ _ _ Gr) P0) as (_ & _ & _ & N0 & _).
      pose proof (proj1 (cper_nat_iff _ _ _ _ Gr) Px) as (_ & _ & Nx & _).
      split; [exact RX | split; [exact R0 | split; [exact Nx | split; [exact N0 |]]]].
      intros s0; exists tzero; split; [exact (Hall s0) | exists 0; reflexivity]. }
    assert (Hb : cper (ty_subst1 x C) rho delta (ceval z rho delta) (ceval z rho delta) ->
      cper (ty_subst1 x C) rho delta c (ceval z rho delta)).
    { intros Pz.
      refine (cper_l_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (ccof_sym _ _ (ccof_natrec C z s x rho delta Gr)) _).
      exact (cper_cnatrec_zero _ _ _ C s rho delta _ X Gr Gr (creg_eval _ _ _ Gr) RX Hall Pz). }
    destruct (gl_branch_scrut _ _ _ _ _ _ _ _ _ _ _ _ (W_nat _ _ HG) HC Tx (T_zero _ _ HG) Tz (gsem_W_nat _ _) IC
      (gsem_T_zero _ _) Iz Hg H0 Hb) as (l & G).
    cbn [tm_dsubst tm_subst] in G.
    exact (gnatrec_sel _ _ _ _ _ _ (nf_of_zero_eq _ _ Nu) (fun H => E_natrec_zero _ _ _ _ _ H) G D).
  Qed.
End NatrecZero.

(** * Examples *)

(** The predecessor of zero, a [natrec] at zero into the natural numbers, is
    glued in the empty context. *)
Example gnf_natrec_zero rho : cereg rho ->
  gnf [] TNat (natrec TNat tzero (var 1) tzero) (ceval (natrec TNat tzero (var 1) tzero) rho dvar).
Proof.
  intros Gr; pose proof (C_nil []) as Hc.
  assert (HC : wf_ty [] [TNat] TNat) by (apply W_nat; constructor; [exact Hc | apply W_nat, Hc]).
  assert (Tz : has_ty [] [] tzero TNat) by (apply T_zero, Hc).
  assert (Z : cnf (ceval tzero rho dvar) dvar tzero) by (exists 1; intros [| m] Hm; [inversion Hm | reflexivity]).
  assert (D : glu 0 TNat rho dvar (tyof TNat rho dvar)
      (fun Gamma T u c => gbase TNat rho dvar Gamma T u c /\ gnf Gamma TNat u c))
    by (apply glu_nat; [apply gty_same_refl | apply gtm_same_refl]).
  exact (proj2 (gnatrec_zero [] [] TNat tzero (var 1) tzero HC Tz (tpred_step _ _ Hc) Tz (gsem_W_nat _ _)
    (gsem_T_zero _ _) [] var rho dvar (genv_nil _ Gr) 0 _ _ Z
    (nf_zero _ _ (Typing.E_refl _ _ _ _ Tz)) D)).
Qed.
