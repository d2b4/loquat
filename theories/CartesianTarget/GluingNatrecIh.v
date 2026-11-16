(** The motive of the induction that glues C5's [natrec] (GluingSemantic.v's
    judgments), and its cases at a scrutinee reading zero and a neutral.
    The scrutinee is a term of [Δ] glued to a computation, not a term of
    [Γ], so the rule is read at the context extended by the scrutinee:
    its motive weakened under its binder, its base weakened, its step
    weakened under its two binders (GluingNatrecWk.v), and the scrutinee
    the variable [0]. [natrec_ih Δ u X] says that, under every glued
    substitution whose head is [u] glued to [X], the [natrec] of [u] is
    glued to the evaluation of that [natrec] of the variable; at a
    scrutinee reading zero at the identity stage it is
    GluingNatrecZero.v's [gnatrec_zero] at that context
    ([natrec_ih_zero]), and at one reading a neutral GluingNatrecNe.v's
    [gnatrec_ne] ([natrec_ih_ne]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingS1indIh.v ([s1ind_ih],
    [s1ind_ih_nf]), whose header gives the sources. C4 has no natural
    numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import GluingNatrecWk GluingNatrecZero GluingNatrecNe GluingWeaken GluingComNat GluingBaseRules
  Presupposition.
Import ListNotations.

Section Ih.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (z s : tm).
Hypotheses (HC : wf_ty phi (TNat :: Gamma) C) (Tz : has_ty phi Gamma z (ty_subst1 tzero C))
  (Ts : has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C))
  (IC : gsem_ty phi (TNat :: Gamma) C) (Iz : gsem_tm phi Gamma z (ty_subst1 tzero C))
  (Is : gsem_tm phi (C :: TNat :: Gamma) s (natrec_step_ty C)).

Local Notation C1 := (ty_ren (up_ren S) C).
Local Notation z1 := (tm_ren S z).
Local Notation s1 := (tm_ren (up_ren (up_ren S)) s).

(** * The motive *)

(** Under every glued substitution whose head is [u] glued to [X], the [natrec] of [u] is
    glued, at every closure of the motive at [X], to the evaluation of the [natrec] of the
    variable at the extended context. *)
Definition natrec_ih (Delta : list ty) (u : tm) (X : comp) : Prop :=
  forall tau rho delta, genv phi (TNat :: Gamma) Delta (scons u tau) (ccons X rho) delta ->
  forall L P E, glu L C (ccons X rho) delta P E ->
  E Delta (ty_subst1 u (ty_subst (up tau) (ty_dsubst delta C)))
    (natrec (ty_subst (up tau) (ty_dsubst delta C)) (tm_subst tau (tm_dsubst delta z))
      (tm_subst (up (up tau)) (tm_dsubst delta s)) u)
    (ceval (natrec C1 z1 s1 (var 0)) (ccons X rho) delta).

(** The rule's parts at the extended context. *)
Lemma natrec_ih_parts :
  wf_ty phi (TNat :: TNat :: Gamma) C1 /\ has_ty phi (TNat :: Gamma) z1 (ty_subst1 tzero C1) /\
  has_ty phi (C1 :: TNat :: TNat :: Gamma) s1 (natrec_step_ty C1) /\
  has_ty phi (TNat :: Gamma) (var 0) TNat /\
  gsem_ty phi (TNat :: TNat :: Gamma) C1 /\ gsem_tm phi (TNat :: Gamma) z1 (ty_subst1 tzero C1) /\
  gsem_tm phi (C1 :: TNat :: TNat :: Gamma) s1 (natrec_step_ty C1) /\
  gsem_tm phi (TNat :: Gamma) (var 0) TNat.
Proof.
  pose proof (has_ty_wf_ctx _ _ _ _ Tz) as HG.
  assert (HG1 : wf_ctx phi (TNat :: Gamma)) by (constructor; [exact HG | apply W_nat, HG]).
  assert (HG2 : wf_ctx phi (TNat :: TNat :: Gamma)) by (constructor; [exact HG1 | apply W_nat, HG1]).
  assert (HC1 : wf_ty phi (TNat :: TNat :: Gamma) C1)
    by exact (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ TNat (ren_ok_shift _ TNat)) HG2 HC).
  assert (HG3 : wf_ctx phi (C1 :: TNat :: TNat :: Gamma)) by (constructor; [exact HG2 | exact HC1]).
  pose proof (has_ty_ren _ _ _ _ _ _ (ren_ok_shift _ TNat) HG1 Tz) as Tz1.
  rewrite (ty_ren_subst1 S tzero C : _ = ty_subst1 tzero C1) in Tz1.
  pose proof (has_ty_ren _ _ _ _ _ _
    (ren_ok_up _ _ _ C (ren_ok_up _ _ _ TNat (ren_ok_shift _ TNat))) HG3 Ts) as Ts1.
  rewrite ty_ren_natrec_step in Ts1.
  pose proof (gsem_tm_wk _ _ TNat _ _ Tz Iz) as Iz1.
  rewrite (ty_ren_subst1 S tzero C : _ = ty_subst1 tzero C1) in Iz1.
  split; [exact HC1 | split; [exact Tz1 | split; [exact Ts1 | split; [exact (T_var _ _ _ _ HG1 (in_here _ _)) |]]]].
  split; [exact (gsem_ty_up_wk_nat _ _ _ HC IC) | split; [exact Iz1 | split]].
  - exact (gsem_step_wk _ _ _ _ HC Ts Is).
  - exact (gsem_var _ _ _ _ (in_here _ _)).
Qed.

(** The [natrec] of the variable, read at the substitution and the
    closure, is the rule's [natrec] of the scrutinee. *)
Lemma natrec_ih_inst u tau delta :
  ty_subst (up (scons u tau)) (ty_dsubst delta C1) = ty_subst (up tau) (ty_dsubst delta C) /\
  tm_subst (scons u tau) (tm_dsubst delta z1) = tm_subst tau (tm_dsubst delta z) /\
  tm_subst (up (up (scons u tau))) (tm_dsubst delta s1) = tm_subst (up (up tau)) (tm_dsubst delta s).
Proof.
  split; [rewrite ty_dsubst_ren, ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity |].
  split; [rewrite tm_dsubst_ren, tm_subst_ren; reflexivity |].
  rewrite tm_dsubst_ren, tm_subst_ren; apply tm_subst_ext; intros [| [| n]]; reflexivity.
Qed.

(** The variable reads what its entry reads. *)
Lemma cnf_var0 X rho delta t : cnf X dvar t -> cnf (ceval (var 0) (ccons X rho) delta) dvar t.
Proof. intros (m0 & Hm); exists (S m0); intros [| m] Hm'; [inversion Hm' | apply Hm; lia]. Qed.

(** * Its cases at zero and at a neutral *)

Theorem natrec_ih_zero Delta u X : cnf X dvar tzero -> nf_of Delta TNat u tzero -> natrec_ih Delta u X.
Proof.
  intros Hc Nu tau rho delta Hg L P E D.
  destruct natrec_ih_parts as (HC1 & Tz1 & Ts1 & Tv & IC1 & Iz1 & _ & _).
  assert (D1 : glu L (ty_subst1 (var 0) C1) (ccons X rho) delta P E)
    by (rewrite ty_subst1_var0_shift; exact D).
  pose proof (gnatrec_zero _ _ _ _ _ _ HC1 Tz1 Ts1 Tv IC1 Iz1 _ _ _ _ Hg L P E (cnf_var0 _ rho delta _ Hc) Nu D1) as R.
  destruct (natrec_ih_inst u tau delta) as (E1 & E2 & E3).
  rewrite E1, E2, E3 in R; exact R.
Qed.

Theorem natrec_ih_ne Delta u X e : e <> tzero -> (forall t, e <> tsucc t) -> cnf X dvar e ->
  natrec_ih Delta u X.
Proof.
  intros Hz Hs Hc tau rho delta Hg L P E D.
  destruct natrec_ih_parts as (HC1 & Tz1 & Ts1 & Tv & IC1 & Iz1 & Is1 & Iv).
  assert (D1 : glu L (ty_subst1 (var 0) C1) (ccons X rho) delta P E)
    by (rewrite ty_subst1_var0_shift; exact D).
  pose proof (gnatrec_ne _ _ _ _ _ _ HC1 Tz1 Ts1 Tv IC1 Iz1 Is1 Iv _ _ _ _ Hg e L P E Hz Hs
    (cnf_var0 _ rho delta _ Hc) D1) as R.
  destruct (natrec_ih_inst u tau delta) as (E1 & E2 & E3).
  rewrite E1, E2, E3 in R; exact R.
Qed.

End Ih.

(** * Examples *)

(** The motive of the predecessor's induction holds at zero. *)
Example natrec_ih_pred_zero :
  natrec_ih [] [] TNat tzero (var 1) [] tzero (fun _ _ => RNf tzero).
Proof.
  pose proof (C_nil []) as Hc.
  assert (HC : wf_ty [] [TNat] TNat) by (apply W_nat; constructor; [exact Hc | apply W_nat, Hc]).
  assert (Tz : has_ty [] [] tzero TNat) by (apply T_zero, Hc).
  assert (Z : cnf (fun _ _ => RNf tzero) dvar tzero) by (exists 0; intros m _; reflexivity).
  exact (natrec_ih_zero [] [] TNat tzero (var 1) HC Tz (tpred_step _ _ Hc) (gsem_W_nat _ _) (gsem_T_zero _ _)
    (gsem_var _ _ _ _ (in_there _ _ TNat _ (in_here [] TNat))) [] tzero _
    Z (nf_zero _ _ (Typing.E_refl _ _ _ _ Tz))).
Qed.
