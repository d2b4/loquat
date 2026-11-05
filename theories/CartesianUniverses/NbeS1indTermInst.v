(** The instances of C4's [s1ind] of a variable (NbeS1indVar.v's
    [s1var]) inside [s1ind_comt] (S1indReadings.v) against the [s1ind]s
    of terms read past the four entries of [cs1envp], as the rule
    [E_s1ind_com] reads its right side. At the base, by
    NbeS1indVarRule.v's [s1var_rule] at NbeS1indSub.v's substitution at
    the base against NbeSemS1indCong.v's [s1bsub] read past the four
    entries, whose entries are those of [s1v_sub_base] moved along
    cofinal and similar computations to the terms they evaluate, and
    the branch at [loop]'s redex by NbeS1indBeta.v ([s1t_inst_base]).
    Along the tube, where the cofibration holds, at the line's stage,
    the variable by hypothesis ([s1t_inst_tube]); the tube at the
    source against the base at [s1v_sub_src] ([s1t_inst_src]).

    Source: Written here, following C3's NbeS1indTermInst.v (CartesianCircle),
    unchanged but for C4's relations: a term read past the four entries
    moves by [cper_csim], and the substitutions along the tube shift by
    [csem_shift] at the context of [s1var]
    (part (n3d8d4b4e) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemS1indCong,
    CartesianUniverses.NbeS1indSub, CartesianUniverses.NbeKanLineCong,
    CartesianUniverses.NbeKanValidDsubst, CartesianUniverses.NbeSemEquiv,
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeValidSubst,
    CartesianUniverses.NbeSimClo, CartesianUniverses.NbeKanFill,
    CartesianUniverses.ContextLaws, CartesianInterval.Instances,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianUniverses Require Export NbeSemS1indCong NbeS1indSub.
From Loquat.CartesianUniverses Require Import NbeKanLineCong NbeKanValidDsubst NbeSemEquiv NbeSemPath
  NbeValidSubst NbeSimClo NbeKanFill ContextLaws.

(** * The substitution *)

(** [s1var] under [s1bsub] read past the four entries of [cs1envp] at
    the stage [δ] is the [s1ind] of the terms read there, its branch at
    [loop] a redex. *)
Lemma s1t_var_eq d tau b l x C :
  tm_subst (s1line_rest d (s1bsub tau b l x)) (s1var (ty_dsubst d C)) =
  s1ind (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d (ty_subst (up tau) C)))
    (tm_ren (fun k => 4 + k) (tm_dsubst d (tm_subst tau b)))
    (papp (tm_dshift (plam (tm_ren (fun k => 4 + k) (tm_dsubst (dup d) (tm_subst (dlift tau) l))))) (dvar 0))
    (tm_ren (fun k => 4 + k) (tm_dsubst d (tm_subst tau x))).
Proof.
  unfold s1var; cbn [tm_subst]; f_equal.
  rewrite ty_subst_ren, ty_dsubst_subst, ty_ren_subst; apply ty_subst_ext; intros [| k]; cbn; [reflexivity |].
  unfold s1line_rest; rewrite tm_dsubst_ren, !tm_ren_comp; reflexivity.
Qed.

Section Inst.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C C' : ty) (b b' l l' u' : tm).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C') (KC : ckanv phi (TS1 :: Gamma) C C')
  (Hb : csem_tm_eq phi Gamma b b' (s1vbase C))
  (Hp : csem_tm_eq phi Gamma (plam l) (plam l') (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b)).
(** The scrutinee [X], and the other side by its tube [T'], its base
    the term [u'], and its cofibration [a']. *)
Variables (X T' : comp) (r : dim) (a a' : cof).

Local Notation d := (dcomp sigma delta).
Local Notation B' := (comp_shift sigma (ceval (tm_subst tau' u') rho' delta)).
Hypotheses (RX : creg X) (RT' : creg T') (PS : s1parts X r a T' B' a').

(** As in NbeS1indSub.v: the branches, the environments of
    [s1ind_comt], the instances of [s1var] with their types; and a term
    read past the four entries at the scrutinee's stage. *)
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau b) rho delta)).
Local Notation wb' := (comp_shift sigma (ceval (tm_subst tau' b') rho' delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst tau (plam l)) rho delta)).
Local Notation wl' := (comp_shift sigma (ceval (tm_subst tau' (plam l')) rho' delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1envp T' B' wb' wl' (cenv_shift sigma rho')).
Local Notation T x z tau0 C0 :=
  (ty_subst (scons x (s1sub x z tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation V x z tau0 C0 := (tm_subst (s1sub x z tau0) (s1var (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation R4 v := (tm_ren (fun k => 4 + k) (tm_dsubst d v)).

Let HCv : csv phi (TS1 :: Gamma) C C. Proof. exact (csv_wf_l _ _ _ _ HC). Qed.
Let HDz : csem_ctx (map (csubst d) phi) (s1vctx (ty_dsubst d C) (dctx d Gamma)).
Proof.
  pose proof (csv_dsubst d _ _ _ _ HCv) as Hz.
  exact (s1v_ctx _ _ _ _ (csv_id _ _ _ _ Hz) (csv_dshift _ _ _ _ Hz)).
Qed.
Let GR : cereg (cenv_shift sigma rho). Proof. apply cereg_shift, G. Qed.
Let GR' : cereg (cenv_shift sigma rho'). Proof. apply cereg_shift, G'. Qed.
Let RB' : creg B'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let Rb : creg wb. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rb' : creg wb'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let Rl : creg wl. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rl' : creg wl'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let E1 : cereg env. Proof. apply cereg_cs1env; assumption. Qed.
Let E1' : cereg env'. Proof. apply cereg_cs1envp; assumption. Qed.

(** * At the base *)

(** A term read past the four entries is its reading at the scrutinee's
    stage, on the right of a relation. *)
Lemma cper_r_rest4 Y Q0 D0 c v : cereg Q0 ->
  cper Y Q0 D0 c (comp_shift sigma (ceval v rho' delta)) -> cper Y Q0 D0 c (ceval (R4 v) env' dvar).
Proof.
  intros G0 P.
  apply (cper_r_eq _ _ _ _ _ (ceval v (cenv_shift sigma rho') d) G0 (creg_eval _ _ _ GR')
    (comp_eq_shift_eval _ _ _ _ G')) in P.
  destruct (cper_reg _ _ _ _ _ P) as (Rc & _).
  refine (cper_csim _ _ _ _ _ _ _ G0 Rc (creg_eval _ _ _ E1') (csim_refl _) _ P).
  apply csim_eval; intros m; exists (fun j => 4 + j), d.
  split; [reflexivity | split; [intros n; unfold dcomp; apply dsubst_id | intros k; apply vsim_refl]].
Qed.

(** NbeS1indSub.v's [s1v_sub_base] with the other side's entries moved
    to the terms they evaluate. *)
Lemma s1t_sub_base :
  csub_per (s1vctx (ty_dsubst d C) (dctx d Gamma)) dvar (s1sub (var 0) d tau) env
    (s1line_rest d (s1bsub tau' b' l' u')) env'.
Proof.
  destruct (s1v_sub_base phi Gamma delta sigma tau tau' rho rho' Hs G G' E C b b' l l' HCv Hb Hp X T' B' r a a'
    RX RT' RB' PS) as (((Et & Eb) & Ep) & E0).
  split; [split; [split; [exact Et |] |] |].
  - apply cper_r_rest4; [exact E1 |].
    exact (cper_r_ccof _ _ _ _ _ _ E1 Rb' (ccof_var 2 _ _ E1') Eb).
  - apply cper_r_rest4; [exact E1 |].
    exact (cper_r_ccof _ _ _ _ _ _ E1 Rl' (ccof_var 3 _ _ E1') Ep).
  - apply cper_r_rest4; [exact E1 |].
    exact (cper_r_ccof _ _ _ _ _ _ E1 RB' (ccof_var 0 _ _ E1') E0).
Qed.

(** The instance of [s1var] at the base against the [s1ind] of the
    terms. *)
Theorem s1t_inst_base :
  cper (T (var 0) d tau C) env dvar (ceval (V (var 0) d tau C) env dvar)
    (ceval (R4 (tm_subst tau' (s1ind C' b' l' u'))) env' dvar).
Proof.
  pose proof (s1var_rule _ _ _ _ (csv_dsubst d _ _ _ _ HC) (ckanv_dsubst d _ _ _ _ KC) _ _ _ _ _
    (s1var_sat phi delta sigma Hs) E1 E1' s1t_sub_base) as P.
  rewrite s1t_var_eq in P; cbn [tm_subst tm_dsubst tm_ren].
  exact (cper_r_s1ind_beta _ _ _ _ _ _ _ _ _ _ E1 E1' P).
Qed.

(** * Along the tube *)

(** The term side's tube [t'], read past the four entries at the line's
    stage, related to the scrutinee's tube along the tube where the
    cofibration holds, as NbeS1indTermLine.v's [Ht] asks. *)
Variables (t' : tm).

Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation R4t v := (tm_ren (fun k => 4 + k) (tm_dsubst (dup d) v)).
Local Notation xt := (R4t (tm_subst (dlift tau') t')).
Local Notation St := (scons xt (stl (s1line_rest zeta (s1bsub tau' b' l' u')))).

Hypotheses (Ht : forall s y, Semantics.sat (dcomp s dvar) a ->
  cper TS1 (cenv_shift s env) (dscons y (dcomp s dvar)) (ctube tube env dvar s y) (ctube xt env' dvar s y)).

(** [s1var] under the term side's substitution along the tube is an
    [s1ind] whose branch at [loop] is a redex, and with the branch in
    its place it is the [s1ind] of the term's tube. *)
Lemma s1t_tube_eq :
  tm_subst St (s1var (ty_dsubst zeta C')) =
  s1ind (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst zeta (ty_subst (up tau') C')))
    (tm_ren (fun k => 4 + k) (tm_dsubst zeta (tm_subst tau' b')))
    (papp (tm_dshift (plam (tm_ren (fun k => 4 + k) (tm_dsubst (dup zeta) (tm_subst (dlift tau') l'))))) (dvar 0))
    xt.
Proof.
  unfold s1var; cbn [tm_subst]; f_equal.
  rewrite ty_subst_ren, ty_dsubst_subst, ty_ren_subst; apply ty_subst_ext; intros [| k]; cbn; [reflexivity |].
  unfold s1line_rest; rewrite tm_dsubst_ren, !tm_ren_comp; reflexivity.
Qed.

Lemma s1t_tube_term :
  s1ind (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst zeta (ty_subst (up tau') C')))
    (tm_ren (fun k => 4 + k) (tm_dsubst zeta (tm_subst tau' b')))
    (tm_ren (fun k => 4 + k) (tm_dsubst (dup zeta) (tm_subst (dlift tau') l'))) xt =
  R4t (tm_subst (dlift tau') (s1ind (ty_dshift C') (tm_dshift b') (tm_dsubst (dup dshift) l') t')).
Proof.
  cbn [tm_subst tm_dsubst tm_ren]; f_equal.
  - f_equal; unfold ty_dshift; rewrite !ty_dsubst_subst, ty_dsubst_comp.
    rewrite (ty_dsubst_ext C' (fun n => dsubst (dup d) (dshift n)) zeta) by (intros n; reflexivity).
    apply ty_subst_ext; intros [| k]; cbn; [reflexivity |].
    unfold dlift, tm_dshift; rewrite !tm_dsubst_ren, tm_dsubst_comp; reflexivity.
  - rewrite tm_subst_dshift; unfold tm_dshift; rewrite tm_dsubst_comp; reflexivity.
  - f_equal; rewrite !tm_dsubst_subst, tm_dsubst_comp.
    rewrite (tm_dsubst_ext l' (fun n => dsubst (dup (dup d)) (dup dshift n)) (dup zeta)) by (intros [| n]; reflexivity).
    apply tm_subst_ext; intros n; unfold dlift, tm_dshift; rewrite !tm_dsubst_comp; reflexivity.
Qed.

(** The substitutions along the tube: the rest and the branches those
    at the base, shifted and read one dimension later, as in
    NbeS1indSub.v's [s1v_sub_tube], and the variable by [Ht]. *)
Lemma s1t_sub_tube s y : Semantics.sat (dcomp s dvar) a ->
  csub_per (s1vctx (ty_dsubst zeta C) (dctx zeta Gamma)) (dscons y (dcomp s dvar))
    (s1sub tube zeta tau) (cenv_shift s env) St (cenv_shift s env').
Proof.
  intros Ha.
  assert (Es : cereg (cenv_shift s env)) by apply cereg_shift, E1.
  assert (Es' : cereg (cenv_shift s env')) by apply cereg_shift, E1'.
  assert (B : csub_per (TPath (s1vline (ty_dsubst d C)) (var 0) (var 0) :: s1vbase (ty_dsubst d C) :: dctx d Gamma)
    (dcomp s dvar) (stl (s1sub (var 0) d tau)) (cenv_shift s env)
    (stl (s1line_rest d (s1bsub tau' b' l' u'))) (cenv_shift s env'))
    by exact (proj1 (csem_shift _ _ _ _ _ _ _ s HDz (s1var_sat phi delta sigma Hs) E1 E1' s1t_sub_base)).
  split.
  - apply (csub_per_dsubst _ _ (dscons y (dcomp s dvar)) dshift _ _ _ _ Es Es') in B; [| intros n; reflexivity].
    assert (Ectx : dctx dshift (TPath (s1vline (ty_dsubst d C)) (var 0) (var 0) :: s1vbase (ty_dsubst d C) :: dctx d Gamma)
      = TPath (s1vline (ty_dsubst zeta C)) (var 0) (var 0) :: s1vbase (ty_dsubst zeta C) :: dctx zeta Gamma).
    { cbn [dctx map ty_dsubst tm_dsubst]; fold (dctx dshift (dctx d Gamma)).
      rewrite s1vline_dsubst, s1vbase_dsubst, ty_dsubst_comp, dctx_comp; reflexivity. }
    rewrite Ectx in B.
    refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ B); intros [| [| k]]; unfold stl, s1sub, s1line_rest; cbn [scons];
      rewrite ?tm_dsubst_ren, ?tm_dsubst_comp; reflexivity.
  - exact (Ht s y Ha).
Qed.

(** The instance of [s1var] along the tube against the [s1ind] of the
    term's tube, where the cofibration holds. *)
Theorem s1t_inst_tube s y : Semantics.sat (dcomp s dvar) a ->
  cper (T tube zeta tau C) (cenv_shift s env) (dscons y (dcomp s dvar))
    (ceval (V tube zeta tau C) (cenv_shift s env) (dscons y (dcomp s dvar)))
    (ceval (R4t (tm_subst (dlift tau') (s1ind (ty_dshift C') (tm_dshift b') (tm_dsubst (dup dshift) l') t')))
      (cenv_shift s env') (dscons y (dcomp s dvar))).
Proof.
  intros Ha.
  pose proof (s1var_rule _ _ _ _ (csv_dsubst zeta _ _ _ _ HC) (ckanv_dsubst zeta _ _ _ _ KC) _ _ _ _ _
    (NbeS1indLine.s1line_sat phi delta sigma Hs s y) (cereg_shift _ _ E1) (cereg_shift _ _ E1')
    (s1t_sub_tube s y Ha)) as P.
  rewrite s1t_tube_eq in P; rewrite <- s1t_tube_term.
  exact (cper_r_s1ind_beta _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ E1) (cereg_shift _ _ E1') P).
Qed.

(** The tube at the source against the base, where the cofibration
    holds: NbeS1indInst.v's [s1v_inst_src] without its [s1vrel]
    premise, by [s1var_rule] at NbeS1indSub.v's [s1v_sub_src]. *)
Theorem s1t_inst_src s : Semantics.sat (dcomp s dvar) a ->
  cper (T tube zeta tau C) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))
    (ceval (V tube zeta tau C) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)))
    (ceval (V (var 0) zeta tau C) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))).
Proof.
  intros Ha.
  pose proof (csv_dsubst zeta _ _ _ _ HC) as HCz.
  pose proof (csv_wf_l _ _ _ _ HCz) as HCzz.
  assert (KCz : ckanv (map (csubst zeta) phi) (map (ty_dsubst zeta) (TS1 :: Gamma)) (ty_dsubst zeta C) (ty_dsubst zeta C))
    by exact (ckanv_trans _ _ _ _ _ HCz (ckanv_dsubst zeta _ _ _ _ KC)
      (ckanv_sym _ _ _ _ HCz (ckanv_dsubst zeta _ _ _ _ KC))).
  pose proof (NbeS1indLine.s1line_sat phi delta sigma Hs s (dsubst (dcomp s dvar) r)) as Hq.
  exact (s1var_rule _ _ _ _ HCzz KCz _ _ _ _ _ Hq (cereg_shift _ _ E1) (cereg_shift _ _ E1)
    (s1v_sub_src phi Gamma delta sigma tau tau' rho rho' Hs G G' E C b b' l l' HCv Hb Hp X T' B' r a a' RX RT' RB' PS
      s Ha (csem_ctx_csctx _ _ _ (s1v_ctx _ _ _ _ (csv_id _ _ _ _ HCzz) (csv_dshift _ _ _ _ HCzz)) Hq))).
Qed.

End Inst.
