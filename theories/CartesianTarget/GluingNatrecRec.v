(** The recursive call of C5's [natrec] at a successor (GluingSemantic.v's
    judgments), read at the context extended by the scrutinee as
    GluingNatrecIh.v reads it: where the scrutinee [u] glued to [X]
    reads a successor at the identity stage, and [natrec_ih] holds of
    its predecessor at every later stage, the [natrec] of the variable
    at the predecessor's substitution (GluingNatPred.v's [genv_pred]) is
    glued at the motive ([gl_natrec_rec]), so the glued substitution
    extends by the predecessor and the recursive call, at the step's
    context ([genv_natrec_rec]). Glued substitutions are read at
    pointwise equal terms ([genv_ext]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSemantic.v
    ([gsem_tm_intro], a judgment at every stage from one at each glued
    substitution) and GluingS1indExt.v ([genv_stuck_base]), whose
    headers give the sources. C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingNatrecIh GluingNatPred GluingEnvExtend GluingS1indCom
  GluingSemantic GluingComNat GluingBaseRules NbeNeNatrec NbeShiftLaws.
Import ListNotations.

(** A glued substitution at pointwise equal terms. *)
Lemma genv_ext phi Gamma Delta tau tau' rho delta : (forall n, tau n = tau' n) ->
  genv phi Gamma Delta tau rho delta -> genv phi Gamma Delta tau' rho delta.
Proof.
  intros He (Hs & HG & HD & Gr & Hp & H).
  split; [exact Hs | split; [exact HG | split; [exact HD | split; [exact Gr | split; [exact Hp |]]]]].
  intros n A Hn; rewrite <- He, <- (ty_subst_ext _ _ _ He); exact (H n A Hn).
Qed.

Section Rec.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (z s : tm).
Hypotheses (HC : wf_ty phi (TNat :: Gamma) C) (Tz : has_ty phi Gamma z (ty_subst1 tzero C))
  (Ts : has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C))
  (IC : gsem_ty phi (TNat :: Gamma) C) (Iz : gsem_tm phi Gamma z (ty_subst1 tzero C))
  (Is : gsem_tm phi (C :: TNat :: Gamma) s (natrec_step_ty C)).

Local Notation C1 := (ty_ren (up_ren S) C).
Local Notation z1 := (tm_ren S z).
Local Notation s1 := (tm_ren (up_ren (up_ren S)) s).
Local Notation N := (natrec C1 z1 s1 (var 0)).

(** The [natrec] of the variable at the extended context has the motive's type. *)
Lemma natrec_var0_ty : has_ty phi (TNat :: Gamma) N C.
Proof.
  destruct (natrec_ih_parts _ _ _ _ _ HC Tz Ts IC Iz Is) as (HC1 & Tz1 & Ts1 & Tv & _).
  pose proof (T_natrec _ _ _ _ _ _ HC1 Tz1 Ts1 Tv) as T.
  rewrite ty_subst1_var0_shift in T; exact T.
Qed.

Variables (Delta : list ty) (u : tm) (X : comp) (t : tm) (tau : nat -> tm) (rho : cenv) (delta : stage).
Hypotheses (Hg : genv phi (TNat :: Gamma) Delta (scons u tau) (ccons X rho) delta) (Ht : cnf X dvar (tsucc t))
  (IH : forall sigma, natrec_ih phi Gamma C z s (dctx sigma Delta)
     (tm_ren (fun k => k) (tm_dsubst sigma (tpred u))) (cren (fun k => k) (comp_shift sigma (cpred X)))).

Let Hp := genv_pred _ _ _ _ _ _ _ _ _ Hg Ht.
Let Gp : cereg (ccons (cpred X) rho) := proj1 (proj2 (proj2 (proj2 Hp))).

Local Notation rec := (tm_subst (scons (tpred u) tau) (tm_dsubst delta N)).
Local Notation crec := (ceval N (ccons (cpred X) rho) delta).

Theorem gl_natrec_rec : exists l,
  gl l C (ccons (cpred X) rho) delta Delta (ty_subst (scons (tpred u) tau) (ty_dsubst delta C)) rec crec.
Proof.
  destruct IC as (lC & ICl); exists lC; intros sigma.
  destruct (ICl _ _ _ _ Hp sigma) as (P & E & D & _).
  exists P, E; split; [exact D |].
  pose proof (genv_stage sigma _ _ _ _ _ _ Hp) as Hs.
  set (u' := tm_ren (fun k => k) (tm_dsubst sigma (tpred u))).
  set (tau' := fun n => tm_ren (fun k => k) (tm_dsubst sigma (tau n))).
  set (X' := cren (fun k => k) (comp_shift sigma (cpred X))).
  set (rho' := cenv_ren (fun k => k) (cenv_shift sigma rho)).
  pose proof (proj1 (proj2 (proj2 (proj2 Hs)))) as Gs.
  assert (G' : cereg (ccons X' rho')) by (intros [| k]; [exact (Gs 0) | exact (Gs (S k))]).
  assert (Q : ceenv (cenv_ren (fun k => k) (cenv_shift sigma (ccons (cpred X) rho))) (ccons X' rho'))
    by (intros [| k]; apply comp_eq_refl).
  assert (Hs' : genv phi (TNat :: Gamma) (dctx sigma Delta) (scons u' tau') (ccons X' rho') (dcomp sigma delta)).
  { refine (genv_eenv _ _ _ _ _ _ _ _ G' Q (seq_refl _) (genv_ext _ _ _ _ _ _ _ _ Hs)).
    intros [| n]; reflexivity. }
  pose proof (cereg_shift sigma _ Gp) as Gsh.
  assert (Q' : ceenv (cenv_shift sigma (ccons (cpred X) rho)) (ccons X' rho'))
    by (intros k; apply (ceenv_trans _ _ _ (ceenv_sym _ _ (ceenv_ren_id _)) Q)).
  pose proof (glu_ext _ _ _ _ _ _ _ _ Gsh G' Q' (seq_refl _) D) as D'.
  pose proof (IH sigma tau' rho' (dcomp sigma delta) Hs' lC P E D') as H.
  destruct (natrec_ih_inst C z s u' tau' (dcomp sigma delta)) as (E1 & E2 & E3).
  rewrite <- E1, <- E2, <- E3 in H.
  assert (EC : ty_subst (scons u' tau') (ty_dsubst (dcomp sigma delta) C) =
    ty_subst1 u' (ty_subst (up (scons u' tau')) (ty_dsubst (dcomp sigma delta) C1))).
  { transitivity (ty_subst (scons u' tau') (ty_dsubst (dcomp sigma delta) (ty_subst1 (var 0) C1)));
      [rewrite ty_subst1_var0_shift; reflexivity | rewrite ty_inst_subst1; reflexivity]. }
  rewrite <- (ty_ren_id (ty_dsubst sigma _)), <- (tm_ren_id (tm_dsubst sigma _)), ty_later, tm_later.
  assert (Eh : forall n, tm_ren (fun k => k) (tm_dsubst sigma (scons (tpred u) tau n)) = scons u' tau' n)
    by (intros [| n]; reflexivity).
  rewrite (ty_subst_ext _ _ _ Eh), (tm_subst_ext _ _ _ Eh).
  rewrite EC.
  refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D Gsh (creg_shift _ _ (creg_eval _ _ _ Gp)) _ H).
  refine (comp_eq_trans _ _ _ (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ Q') (seq_refl _)) _).
  exact (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ Gp)).
Qed.

(** The glued substitution moved to the predecessor, extended by the recursive call. *)
Theorem genv_natrec_rec : genv phi (C :: TNat :: Gamma) Delta (scons rec (scons (tpred u) tau))
  (ccons crec (ccons (cpred X) rho)) delta.
Proof.
  destruct gl_natrec_rec as (l & Gl).
  exact (genv_cons _ _ _ _ _ _ _ _ _ l Hp HC (genv_tm_cper _ _ _ _ _ _ _ _ natrec_var0_ty Hp)
    (genv_tm_tie _ _ _ _ _ _ _ _ natrec_var0_ty Hp) Gl).
Qed.

End Rec.

(** * Examples *)

(** The [natrec] of the variable at the predecessor's motive and step has
    the motive's type. *)
Example natrec_var0_ty_pred :
  has_ty [] [TNat] (natrec (ty_ren (up_ren S) TNat) (tm_ren S tzero) (tm_ren (up_ren (up_ren S)) (var 1)) (var 0))
    TNat.
Proof.
  pose proof (C_nil []) as Hc.
  assert (HC : wf_ty [] [TNat] TNat) by (apply W_nat; constructor; [exact Hc | apply W_nat, Hc]).
  exact (natrec_var0_ty [] [] TNat tzero (var 1) HC (T_zero _ _ Hc) (tpred_step _ _ Hc) (gsem_W_nat _ _)
    (gsem_T_zero _ _) (gsem_var _ _ _ _ (in_there _ _ TNat _ (in_here [] TNat)))).
Qed.
