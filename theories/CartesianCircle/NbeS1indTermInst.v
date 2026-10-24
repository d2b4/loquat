(** The instances of C3's [s1ind] of a variable (NbeS1indVar.v's
    [s1var]) inside [s1ind_comt] (S1indReadings.v) against the [s1ind]s
    of terms read past the four entries of [cs1envp], as the rule
    [E_s1ind_com] reads its right side: at the base, by
    NbeS1indVarRule.v's [s1var_rule] at NbeS1indSub.v's substitution at
    the base against NbeSemS1indCong.v's [s1bsub] read past the four
    entries, whose entries are those of [s1v_sub_base] moved along
    cofinal and similar computations to the terms they evaluate, and
    the branch at [loop]'s redex by NbeS1indBeta.v
    ([s1t_inst_base]).

    Source: Written here, for the rule [E_s1ind_com] of C3's Typing.v
    (after Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21),
    after C3's NbeS1indInst.v, whose [s1v_inst_base] it restates with
    the other side's base and branches given by terms.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSemS1indCong, CartesianCircle.NbeS1indSub,
    CartesianCircle.NbeKanLineCong, CartesianCircle.NbeKanValidDsubst,
    CartesianCircle.ContextLaws, CartesianInterval.Instances.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeSemS1indCong NbeS1indSub.
From Loquat.CartesianCircle Require Import NbeKanLineCong NbeKanValidDsubst ContextLaws.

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

Section Base.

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
    (comp_eq_eval_shift _ _ _ _ G')) in P.
  refine (cper_r_sim _ _ _ _ _ _ G0 (creg_eval _ _ _ E1') _ P).
  apply csim_eval; intros m; exists (fun j => 4 + j), d.
  split; [reflexivity | split; [intros n; unfold dcomp; apply dsubst_id | intros k; apply vsim_refl]].
Qed.

(** NbeS1indSub.v's [s1v_sub_base] with the other side's entries moved
    to the terms they evaluate. *)
Lemma s1t_sub_base :
  csub_per (s1vctx (ty_dsubst d C) (dctx d Gamma)) dvar (s1sub (var 0) d tau) env
    (s1line_rest d (s1bsub tau' b' l' u')) env'.
Proof.
  destruct (s1v_sub_base phi Gamma delta sigma tau tau' rho rho' Hs G G' E C b b' l l' Hb Hp X T' B' r a a'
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

End Base.
