(** Related substitutions for C2's completeness model: pairs of a
    substitution of terms and an environment of computations, related
    at a context when each substituted variable evaluates under its
    environment to computations related at the substituted type, read
    under the left environment; validity of a context for them; their
    symmetry and transitivity, their Kripke and weakening laws, the
    lifted substitution [up], and the identity substitution, at which
    the relation is NbeCtx.v's relation of environments; and moving one
    side of a relation along cofinal, similar or equal computations.

    Source: Written here, following C1c's NbeSubst.v (CartesianPiSigma),
    unchanged but for its imports, since C2's completeness model keeps
    C1c's laws, with Glue cases, under the names its proofs use. C1c's
    file follows the validity of LogRel-Coq's logical relation (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), whose valid substitutions are syntactic, and Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, §4.4 (p. 46), whose related
    environments of a context these pair with a substitution. Why: a
    judgment closed under substitution gives the rules of [if] and β
    without evaluation of substituted terms (backlog, 2026-10-21).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeSim, CartesianGlue.NbeCofinal,
    CartesianGlue.NbeCtx, CartesianGlue.NbePerRen,
    CartesianGlue.SubstLaws, CartesianGlue.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export NbeSim NbeCofinal NbeCtx NbePerRen.
From Loquat.CartesianGlue Require Import SubstLaws ContextLaws.

(** * The relations at a renamed type *)

(** A renamed type is similar to the type under the environment read
    through the renaming. *)
Lemma cclo_sim_ren_r A xi rho delta :
  cclo_sim (ty_ren xi A) rho delta A (fun k => rho (xi k)) delta.
Proof.
  intros m; exists xi, dvar; rewrite ty_dsubst_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k s; apply rsim_refl]].
Qed.

Corollary cper_ty_ren A xi rho delta c c' : cereg rho ->
  cper (ty_ren xi A) rho delta c c' <-> cper A (fun k => rho (xi k)) delta c c'.
Proof.
  intros G.
  pose proof (fun R R' => proj1 (cper_cteq_sim A) _ _ _ _ _ c c' c c' G (fun k => G (xi k))
    (cclo_sim_ren_r A xi rho delta) R R' R R' (csim_refl c) (csim_refl c')) as E.
  split; intros H; destruct (cper_reg _ _ _ _ _ H) as (R & R'); apply (E R R'), H.
Qed.

(** Similar computations are related alike. *)
Lemma cper_csim_iff A rho delta c c' d d' : cereg rho -> creg c -> creg c' -> creg d -> creg d' ->
  csim c d -> csim c' d' -> cper A rho delta c c' <-> cper A rho delta d d'.
Proof.
  intros G Rc Rc' Rd Rd' Hc Hc'.
  refine (proj1 (cper_cteq_sim A) _ _ _ _ _ _ _ _ _ G G _ Rc Rc' Rd Rd' Hc Hc').
  intros m; exists (fun n => n), dvar; rewrite ty_dsubst_id, ty_ren_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k s; apply rsim_refl]].
Qed.

(** [cper] relates computations similar to related ones. *)
Corollary cper_csim A rho delta c c' d d' : cereg rho -> creg c -> creg c' ->
  csim c d -> csim c' d' -> cper A rho delta d d' -> cper A rho delta c c'.
Proof.
  intros G Rc Rc' Hc Hc' H; destruct (cper_reg _ _ _ _ _ H) as (Rd & Rd').
  exact (proj2 (cper_csim_iff A rho delta c c' d d' G Rc Rc' Rd Rd' Hc Hc') H).
Qed.

(** The converse of [cper_csim]. *)
Corollary cper_csim_r A rho delta c c' d d' : cereg rho -> creg d -> creg d' ->
  csim c d -> csim c' d' -> cper A rho delta c c' -> cper A rho delta d d'.
Proof.
  intros G Rd Rd' Hc Hc' H; destruct (cper_reg _ _ _ _ _ H) as (Rc & Rc').
  exact (proj1 (cper_csim_iff A rho delta c c' d d' G Rc Rc' Rd Rd' Hc Hc') H).
Qed.

(** Moving one side of a relation along cofinal, similar and equal
    computations, under one environment and stage. *)

Lemma cper_r_ccof X rho0 delta0 c d d' : cereg rho0 -> creg d' -> ccof d d' ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c d'.
Proof.
  intros G0 R' H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_cle _ _ _ _ _ _ _ _ G0 G0 (cenv_cof_refl _) (ccof_refl c) H Rc R' P).
Qed.

Lemma cper_r_sim X rho0 delta0 c d d' : cereg rho0 -> creg d' -> csim d' d ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c d'.
Proof.
  intros G0 R' H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_csim _ _ _ _ _ _ _ G0 Rc R' (csim_refl c) H P).
Qed.

Lemma cper_r_eq X rho0 delta0 c d d' : cereg rho0 -> creg d' -> comp_eq d d' ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c d'.
Proof.
  intros G0 R' H P; destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  exact (cper_ext _ _ _ _ _ _ _ _ _ G0 G0 (ceenv_refl _) (seq_refl _) (comp_eq_refl c) H Rc R' P).
Qed.

Lemma cper_l_ccof X rho0 delta0 c c2 d : cereg rho0 -> creg c2 -> ccof c c2 ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c2 d.
Proof.
  intros G0 R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_cle _ _ _ _ _ _ _ _ G0 G0 (cenv_cof_refl _) H (ccof_refl d) R2 Rd P).
Qed.

Lemma cper_l_sim X rho0 delta0 c c2 d : cereg rho0 -> creg c2 -> csim c2 c ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c2 d.
Proof.
  intros G0 R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_csim _ _ _ _ _ _ _ G0 R2 Rd H (csim_refl d) P).
Qed.

Lemma cper_l_eq X rho0 delta0 c c2 d : cereg rho0 -> creg c2 -> comp_eq c c2 ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c2 d.
Proof.
  intros G0 R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd).
  exact (cper_ext _ _ _ _ _ _ _ _ _ G0 G0 (ceenv_refl _) (seq_refl _) H (comp_eq_refl d) R2 Rd P).
Qed.

(** Both relations at equal environments and stages, both ways. *)
Corollary cper_ext_iff A rho rho' delta delta' c c' : cereg rho -> cereg rho' ->
  ceenv rho rho' -> seq delta delta' -> cper A rho delta c c' <-> cper A rho' delta' c c'.
Proof.
  intros G G' E Q; split; intros P; destruct (cper_reg _ _ _ _ _ P) as (R & R').
  - exact (cper_ext A _ _ _ _ _ _ _ _ G G' E Q (comp_eq_refl _) (comp_eq_refl _) R R' P).
  - exact (cper_ext A _ _ _ _ _ _ _ _ G' G (ceenv_sym _ _ E) (seq_sym _ _ Q)
      (comp_eq_refl _) (comp_eq_refl _) R R' P).
Qed.

Corollary cteq_ext_iff A A' rho1 rho1' delta1 delta1' rho2 rho2' delta2 delta2' :
  cereg rho1 -> cereg rho1' -> cereg rho2 -> cereg rho2' ->
  ceenv rho1 rho1' -> seq delta1 delta1' -> ceenv rho2 rho2' -> seq delta2 delta2' ->
  cteq A rho1 delta1 A' rho2 delta2 <-> cteq A rho1' delta1' A' rho2' delta2'.
Proof.
  intros G1 G1' G2 G2' E1 Q1 E2 Q2; split; intros P.
  - exact (cteq_ext A _ _ _ _ _ _ _ _ _ G1 G1' G2 G2' E1 Q1 E2 Q2 P).
  - exact (cteq_ext A _ _ _ _ _ _ _ _ _ G1' G1 G2' G2 (ceenv_sym _ _ E1) (seq_sym _ _ Q1)
      (ceenv_sym _ _ E2) (seq_sym _ _ Q2) P).
Qed.

(** Evaluation of a variable reads the environment, from fuel [1] on. *)
Lemma ccof_var n rho delta : cereg rho -> ccof (ceval (var n) rho delta) (rho n).
Proof.
  intros G; split; intros m.
  - exists m; destruct m as [| m]; intros s; [exact I | apply rle_refl].
  - exists (S m); apply (proj1 (G n)); auto.
Qed.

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

(** [Γ] is valid at [δ] for related substitutions: each type,
    substituted by related substitutions of the context before it,
    gives equal closures. *)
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
  assert (G1 : cereg (cenv_ren xi (cenv_shift sigma rho))) by (apply cereg_ren, cereg_shift, G).
  assert (G1' : cereg (cenv_ren xi (cenv_shift sigma rho')))
    by (apply cereg_ren, cereg_shift, G').
  exact (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) (seq_refl _)
    (comp_eq_eval_kripke _ _ _ _ _ G) (comp_eq_eval_kripke _ _ _ _ _ G')
    (creg_eval _ _ _ G1) (creg_eval _ _ _ G1') H3).
Qed.

(** Weakening: the renamed substitutions under the environments
    extended by any computations. *)
Lemma csub_per_wk Gamma delta tau rho tau' rho' a a' : cereg rho -> cereg rho' ->
  creg a -> creg a' -> csub_per Gamma delta tau rho tau' rho' ->
  csub_per Gamma delta (fun k => tm_ren S (tau k)) (ccons a rho)
    (fun k => tm_ren S (tau' k)) (ccons a' rho').
Proof.
  intros G G' Ra Ra'; revert tau tau'; induction Gamma as [| A Gamma IH];
    intros tau tau' H; [exact I |].
  destruct H as (H1 & H2); split; [apply IH, H1 |].
  assert (G1 : cereg (ccons a rho)) by (apply cereg_ccons; assumption).
  assert (G1' : cereg (ccons a' rho')) by (apply cereg_ccons; assumption).
  change (ty_subst (stl (fun k => tm_ren S (tau k))) A)
    with (ty_subst (fun k => tm_ren S (stl tau k)) A).
  rewrite <- ty_ren_subst; apply cper_ty_ren; [exact G1 |].
  refine (cper_csim _ _ _ _ _ _ _ G (creg_eval _ _ _ G1) (creg_eval _ _ _ G1') _ _ H2);
    intros m; apply eval_ren_sim.
Qed.

(** The lifted substitutions under the environments extended by
    computations related at the substituted type. *)
Lemma csub_per_up Gamma delta tau rho tau' rho' A a a' : cereg rho -> cereg rho' ->
  csub_per Gamma delta tau rho tau' rho' -> cper (ty_subst tau A) rho delta a a' ->
  csub_per (A :: Gamma) delta (up tau) (ccons a rho) (up tau') (ccons a' rho').
Proof.
  intros G G' H Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  assert (G1 : cereg (ccons a rho)) by (apply cereg_ccons; assumption).
  assert (G1' : cereg (ccons a' rho')) by (apply cereg_ccons; assumption).
  split; [exact (csub_per_wk _ _ _ _ _ _ _ _ G G' Ra Ra' H) |].
  change (stl (up tau)) with (fun k => tm_ren S (tau k)).
  rewrite <- ty_ren_subst; apply cper_ty_ren; [exact G1 |].
  apply (cper_cle _ rho rho delta a a'); auto using creg_eval.
  - split; apply cenv_le_refl.
  - apply ccof_sym, (ccof_var 0 _ _ G1).
  - apply ccof_sym, (ccof_var 0 _ _ G1').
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
