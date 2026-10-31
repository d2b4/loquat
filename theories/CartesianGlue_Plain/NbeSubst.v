(** Related substitutions for C2-Plain's completeness model: pairs of a
    substitution of terms and an environment of computations, related
    at a context when each substituted variable evaluates under its
    environment to computations related at the substituted type, read
    under the left environment; validity of a context for them; their
    symmetry and transitivity, their Kripke and weakening laws, the
    lifted substitution [up], on both sides or on the left only, and
    the identity substitution, at which the relation is NbeCtx.v's
    relation of environments.

    Source: Written here, following C2's NbeSubst.v and the first part
    of C2's NbeSemMotive.v (CartesianGlue) for the fragment, with
    C2-Plain's similarity (NbeSim.v). C2's files follow the validity of
    LogRel-Coq's logical relation (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), whose valid
    substitutions are syntactic, and Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46), whose related environments of a context
    these pair with a substitution. A judgment closed under
    substitution gives the rules of [if] and of [unglue] where the
    cofibration holds, whose equivalence's function is applied by
    substitution, without evaluation of substituted terms.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeSim, CartesianGlue_Plain.NbeCtx,
    CartesianGlue_Plain.NbePerRen, CartesianGlue_Plain.NbeReify,
    CartesianGlue.SubstLaws, CartesianGlue.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianGlue Require Import SubstLaws ContextLaws.
From Loquat.CartesianGlue_Plain Require Export NbeSim NbeCtx NbePerRen NbeReify.

(** * Related substitutions *)

Definition stl (tau : nat -> tm) : nat -> tm := fun k => tau (S k).

(** [csub_per Γ δ τ ρ τ' ρ']: [τ] under [ρ] and [τ'] under [ρ'] are
    equal at [Γ], each type substituted by the left substitution of the
    context before it and read under [ρ]. *)
Fixpoint csub_per (Gamma : list ty) (delta : stage) (tau : nat -> tm) (rho : cenv)
  (tau' : nat -> tm) (rho' : cenv) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      csub_per Gamma delta (stl tau) rho (stl tau') rho' /\
      cper (ty_subst (stl tau) A) rho delta (ceval (tau 0) rho delta) (ceval (tau' 0) rho' delta)
  end.

(** [Γ] is valid at [δ] for related substitutions. *)
Fixpoint csctx (Gamma : list ty) (delta : stage) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      csctx Gamma delta /\
      forall tau rho tau' rho', cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
        cteq (ty_subst tau A) rho delta (ty_subst tau' A) rho' delta
  end.

Theorem csub_per_sym Gamma delta : csctx Gamma delta ->
  forall tau rho tau' rho', cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta tau' rho' tau rho.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG tau rho tau' rho' G G' H; [exact I |].
  destruct HG as (HG & HA), H as (H1 & H2).
  pose proof (HA _ _ _ _ G G' H1) as T.
  split; [apply IH; assumption |].
  apply (cper_teq _ _ _ _ _ _ _ _ T), (cper_sym _ _ _ _ _ _ _ _ T), H2.
Qed.

Theorem csub_per_trans Gamma delta : csctx Gamma delta ->
  forall tau rho tau' rho' tau'' rho'', cereg rho -> cereg rho' -> cereg rho'' ->
  csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta tau' rho' tau'' rho'' ->
  csub_per Gamma delta tau rho tau'' rho''.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG tau rho tau' rho' tau'' rho'' G G' G'' H H';
    [exact I |].
  destruct HG as (HG & HA), H as (H1 & H2), H' as (H1' & H2').
  pose proof (HA _ _ _ _ G G' H1) as T.
  split; [exact (IH HG _ _ _ _ _ _ G G' G'' H1 H1') |].
  eapply (cper_trans _ _ _ _ _ _ _ _ _ T); [exact H2 |].
  apply (cper_teq _ _ _ _ _ _ _ _ T), H2'.
Qed.

Lemma csub_per_refl_l Gamma delta tau rho tau' rho' : csctx Gamma delta -> cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta tau rho tau rho.
Proof.
  intros HG G G' H; eapply csub_per_trans; [exact HG | exact G | exact G' | exact G | exact H |].
  apply csub_per_sym; assumption.
Qed.

Lemma csub_per_refl_r Gamma delta tau rho tau' rho' : csctx Gamma delta -> cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> csub_per Gamma delta tau' rho' tau' rho'.
Proof.
  intros HG G G' H; eapply csub_per_trans; [exact HG | exact G' | exact G | exact G' | | exact H].
  apply csub_per_sym; assumption.
Qed.

(** Pointwise equal substitutions are related alike. *)
Lemma csub_per_sext Gamma delta tau1 tau2 rho tau1' tau2' rho' :
  (forall n, tau1 n = tau2 n) -> (forall n, tau1' n = tau2' n) ->
  csub_per Gamma delta tau1 rho tau1' rho' -> csub_per Gamma delta tau2 rho tau2' rho'.
Proof.
  revert tau1 tau2 tau1' tau2'; induction Gamma as [| A Gamma IH];
    intros tau1 tau2 tau1' tau2' E E' H; [exact I |].
  destruct H as (H1 & H2); split; [exact (IH _ _ _ _ (fun n => E (S n)) (fun n => E' (S n)) H1) |].
  rewrite <- (ty_subst_ext A (stl tau1) (stl tau2) (fun n => E (S n))), <- (E 0), <- (E' 0).
  exact H2.
Qed.

(** * Kripke and weakening laws *)

Lemma comp_eq_eval_kripke t xi sigma rho delta : cereg rho ->
  comp_eq (cren xi (comp_shift sigma (ceval t rho delta)))
    (ceval t (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)).
Proof.
  intros G; eapply comp_eq_trans;
    [apply comp_eq_ren, comp_eq_eval_shift, G | apply comp_eq_ren_eval].
Qed.

Lemma csub_per_kripke Gamma delta tau rho tau' rho' xi sigma : cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' ->
  csub_per Gamma (dcomp sigma delta) tau (cenv_ren xi (cenv_shift sigma rho))
    tau' (cenv_ren xi (cenv_shift sigma rho')).
Proof.
  revert tau tau'; induction Gamma as [| A Gamma IH]; intros tau tau' G G' H; [exact I |].
  destruct H as (H1 & H2); split; [apply IH; assumption |].
  pose proof (cper_ren _ _ _ _ _ xi (cereg_shift sigma _ G)
    (cper_shift _ _ _ _ _ sigma G H2)) as H3.
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by cregs.
  assert (G1' : cereg (cenv_ren xi (cenv_shift sigma rho'))) by cregs.
  exact (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) (seq_refl _)
    (comp_eq_eval_kripke _ _ _ _ _ G) (comp_eq_eval_kripke _ _ _ _ _ G')
    (creg_eval _ _ _ G1) (creg_eval _ _ _ G1') H3).
Qed.

(** Related substitutions at a shifted stage. *)
Lemma csub_per_shift Gamma delta tau rho tau' rho' sigma : cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' ->
  csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho) tau' (cenv_shift sigma rho').
Proof.
  intros G G'; revert tau tau'; induction Gamma as [| A Gamma IH]; intros tau tau' H; [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  assert (G1 : cereg (cenv_shift sigma rho)) by cregs.
  assert (G1' : cereg (cenv_shift sigma rho')) by cregs.
  exact (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) (seq_refl _)
    (comp_eq_eval_shift _ _ _ _ G) (comp_eq_eval_shift _ _ _ _ G')
    (creg_eval _ _ _ G1) (creg_eval _ _ _ G1') (cper_shift _ _ _ _ _ sigma G H2)).
Qed.

(** Weakening: the renamed substitutions under the environments
    extended by any computations; on both sides, or on the left. *)
Lemma csub_per_wk Gamma delta tau rho tau' rho' a a' : cereg rho -> cereg rho' ->
  creg a -> creg a' -> csub_per Gamma delta tau rho tau' rho' ->
  csub_per Gamma delta (fun k => tm_ren S (tau k)) (ccons a rho)
    (fun k => tm_ren S (tau' k)) (ccons a' rho').
Proof.
  intros G G' Ra Ra'; revert tau tau'; induction Gamma as [| A Gamma IH];
    intros tau tau' H; [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  assert (G1 : cereg (ccons a rho)) by cregs.
  assert (G1' : cereg (ccons a' rho')) by cregs.
  change (ty_subst (stl (fun k => tm_ren S (tau k))) A)
    with (ty_subst (fun k => tm_ren S (stl tau k)) A).
  rewrite <- ty_ren_subst; apply cper_ty_ren; [exact G1 |].
  exact (cper_lr_sim _ _ _ _ _ _ _ G (creg_eval _ _ _ G1) (creg_eval _ _ _ G1')
    (csim_eval_wk _ _ _ _) (csim_eval_wk _ _ _ _) H2).
Qed.

Lemma csub_per_wk_l Gamma delta tau rho tau' rho' a : cereg rho -> creg a ->
  csub_per Gamma delta tau rho tau' rho' ->
  csub_per Gamma delta (fun k => tm_ren S (tau k)) (ccons a rho) tau' rho'.
Proof.
  intros G Ra; revert tau tau'; induction Gamma as [| A Gamma IH];
    intros tau tau' H; [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  assert (G1 : cereg (ccons a rho)) by cregs.
  change (ty_subst (stl (fun k => tm_ren S (tau k))) A)
    with (ty_subst (fun k => tm_ren S (stl tau k)) A).
  rewrite <- ty_ren_subst; apply cper_ty_ren; [exact G1 |].
  exact (cper_l_sim _ _ _ _ _ _ G (creg_eval _ _ _ G1) (csim_eval_wk _ _ _ _) H2).
Qed.

(** The lifted substitutions under the environments extended by
    computations related at the substituted type. *)
Lemma csub_per_up Gamma delta tau rho tau' rho' A a a' : cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> cper (ty_subst tau A) rho delta a a' ->
  csub_per (A :: Gamma) delta (up tau) (ccons a rho) (up tau') (ccons a' rho').
Proof.
  intros G G' H Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (G1 : cereg (ccons a rho)) by cregs.
  assert (G1' : cereg (ccons a' rho')) by cregs.
  split; [exact (csub_per_wk _ _ _ _ _ _ _ _ G G' Ra Ra' H) |].
  change (stl (up tau)) with (fun k => tm_ren S (tau k)).
  rewrite <- ty_ren_subst; apply cper_ty_ren; [exact G1 |].
  apply (cper_cle _ rho rho delta a a'); auto using creg_eval.
  - split; apply cenv_le_refl.
  - apply ccof_sym, (ccof_var 0 _ _ G1).
  - apply ccof_sym, (ccof_var 0 _ _ G1').
Qed.

(** The lifted substitution under a computation related at the
    substituted type to the term that the other substitution conses. *)
Lemma csub_per_up_l Gamma A delta tau rho tau' rho' x s : cereg rho ->
  csub_per Gamma delta tau rho tau' rho' -> cper (ty_subst tau A) rho delta x (ceval s rho' delta) ->
  csub_per (A :: Gamma) delta (up tau) (ccons x rho) (scons s tau') rho'.
Proof.
  intros G H Hx; destruct (cper_reg _ _ _ _ _ Hx) as (Rx & _).
  assert (G1 : cereg (ccons x rho)) by cregs.
  split; [exact (csub_per_wk_l _ _ _ _ _ _ _ G Rx H) |].
  change (stl (up tau)) with (fun k => tm_ren S (tau k)).
  rewrite <- ty_ren_subst; apply cper_ty_ren; [exact G1 |].
  exact (cper_l_ccof _ rho _ _ _ _ G (creg_eval _ _ _ G1) (ccof_sym _ _ (ccof_var 0 _ _ G1)) Hx).
Qed.

(** * The identity substitution *)

Lemma ty_subst_var_ren xi A : ty_subst (fun k => var (xi k)) A = ty_ren xi A.
Proof. rewrite <- (ty_subst_id A) at 2; rewrite ty_ren_subst; reflexivity. Qed.

(** A renaming, as a substitution, relates environments that NbeCtx.v
    relates when read through it. *)
Lemma csub_per_cenv Gamma delta rho rho' : cereg rho -> cereg rho' ->
  forall xi, cenv_per Gamma delta (fun k => rho (xi k)) (fun k => rho' (xi k)) ->
  csub_per Gamma delta (fun k => var (xi k)) rho (fun k => var (xi k)) rho'.
Proof.
  intros G G'; induction Gamma as [| A Gamma IH]; intros xi H; [exact I |].
  destruct H as (H1 & H2); split; [exact (IH (fun k => xi (S k)) H1) |].
  change (stl (fun k => var (xi k))) with (fun k => var (xi (S k))).
  rewrite ty_subst_var_ren; apply cper_ty_ren; [exact G |].
  assert (Gx : cereg (ctl (fun k => rho (xi k)))) by (intros k; apply G).
  apply (cper_cle _ (ctl (fun k => rho (xi k))) _ delta (rho (xi 0)) (rho' (xi 0)));
    auto using creg_eval.
  - split; apply cenv_le_refl.
  - apply ccof_sym, ccof_var, G.
  - apply ccof_sym, ccof_var, G'.
Qed.

(** Validity for related substitutions gives validity of NbeCtx.v. *)
Lemma csctx_cctx Gamma delta : csctx Gamma delta -> cctx Gamma delta.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG; [exact I |].
  destruct HG as (HG & HA); split; [exact (IH HG) |].
  intros rho rho' G G' H.
  pose proof (HA _ _ _ _ G G' (csub_per_cenv _ _ _ _ G G' (fun k => k) H)) as T.
  change (fun k => var k) with var in T; rewrite ty_subst_id in T; exact T.
Qed.
