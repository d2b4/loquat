(** The instances of C3's [s1ind] of a variable (NbeS1indVar.v's
    [s1var]) inside [s1ind_comt] (S1indReadings.v), at the base, along
    the tube where the cofibration holds, and the tube at the source
    against the base, related as NbeS1indCom.v's [s1v_com] asks, from
    NbeS1indRule.v's [s1vrel] at the bases, at the tubes, and at the
    tube at the source against the base: by NbeS1indRule.v's
    [s1v_rule_of], under the substitutions that NbeS1indSub.v relates,
    the scrutinees at each stage cofinal to those tubes and bases
    through the environment of [s1ind_comt] (NbeFillS1.v's
    [ccof_tube_cs1envp]), and the motive Kan after a substitution of
    dimensions ([ckanv_dsubst]). The case [cs1_hcom] of NbeS1indRule.v's
    induction applies it with the inductive hypotheses.

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), from C3's
    NbeS1indRule.v and NbeS1indSub.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indRule, CartesianCircle.NbeS1indSub,
    CartesianCircle.NbeFillS1, CartesianCircle.NbeKanS1Read,
    CartesianCircle.NbeKanValidDsubst, CartesianCircle.NbeKanLineEq,
    CartesianCircle.NbeSemEquiv, CartesianCircle.SyntaxLaws,
    CartesianCircle.ContextLaws, CartesianInterval.Instances,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianCircle Require Export NbeS1indRule NbeS1indSub.
From Loquat.CartesianCircle Require Import NbeFillS1 NbeKanS1Read NbeKanValidDsubst NbeKanLineEq NbeSemEquiv
  SyntaxLaws ContextLaws.

(** A Kan pair stays Kan after any substitution of dimensions, as
    NbeKanValidDsubst.v's [csv_dsubst] for validity. *)
Lemma ckanv_dsubst zeta phi Gamma A A' : ckanv phi Gamma A A' ->
  ckanv (map (csubst zeta) phi) (map (ty_dsubst zeta) Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A').
Proof.
  intros K z; rewrite dctx_comp, !ty_dsubst_comp, map_map,
    (map_ext _ _ (Syntax.csubst_comp z zeta)); apply K.
Qed.

(** * The scrutinees of the instances *)

(** The base of [s1ind_comt]'s environment, read at a stage, is
    cofinal to the base shifted there. *)
Lemma c1cof_base_cs1envp T B wb wl rho s : cereg (cs1envp T B wb wl rho) ->
  c1cof (comp_shift s B) (comp_shift s (ceval (var 0) (cs1envp T B wb wl rho) dvar)).
Proof. intros E; apply ccof_c1cof, ccof_shift, ccof_sym, (ccof_var 0 _ _ E). Qed.

(** The tube of [s1ind_comt]'s environment, read at the stage [s] and
    the direction [y] and shifted to [t], is cofinal to the tube at
    [t] after [s], extended by [y] read at [t]. *)
Lemma c1cof_tube_cs1envp T B wb wl rho s y t : creg T -> creg B -> creg wb -> creg wl -> cereg rho ->
  c1cof (comp_shift (dscons (dsubst t y) (dcomp t s)) T)
    (comp_shift t (ctube (papp (var 1) (dvar 0)) (cs1envp T B wb wl rho) dvar s y)).
Proof.
  intros Rt Ru Rb Rl G.
  apply (c1cof_trans _ (comp_shift t (comp_shift (dscons y s) T))).
  - apply c1cof_comp_eq; eapply comp_eq_trans; [| apply comp_eq_sym, comp_eq_shift_comp, Rt].
    apply comp_eq_shift_seq; [exact Rt | intros [| n]; reflexivity].
  - apply ccof_c1cof, ccof_shift, ccof_sym, ccof_tube_cs1envp; assumption.
Qed.

(** * The instances related *)

Section Inst.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C C' : ty) (b b' l l' : tm).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C') (KC : ckanv phi (TS1 :: Gamma) C C')
  (Hb : csem_tm_eq phi Gamma b b' (s1vbase C))
  (Hp : csem_tm_eq phi Gamma (plam l) (plam l') (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b)).
(** The scrutinee [X], and the other side by its tube [T'], base [B']
    and cofibration [a'], as in NbeS1indSub.v. *)
Variables (X T' B' : comp) (r : dim) (a a' : cof).
Hypotheses (RX : creg X) (RT' : creg T') (RB' : creg B') (PS : s1parts X r a T' B' a').

(** [s1vrel] at the bases, at the tubes where the cofibration holds,
    and at the tube at the source against the base there. *)
Hypotheses (IB : forall s, s1vrel (comp_shift s (chbase X)) (comp_shift s B'))
  (IT : forall s x, Semantics.sat s a -> s1vrel (comp_shift (dscons x s) (chtube X)) (comp_shift (dscons x s) T'))
  (ITB : forall s, Semantics.sat s a ->
     s1vrel (comp_shift (dscons (dsubst s r) s) (chtube X)) (comp_shift s (chbase X))).

(** As in NbeS1indSub.v and NbeS1indCom.v: the scrutinee's stage, the
    line's dimensions, the branches, the environments of [s1ind_comt],
    and the instances of [s1var] with their types. *)
Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau b) rho delta)).
Local Notation wb' := (comp_shift sigma (ceval (tm_subst tau' b') rho' delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst tau (plam l)) rho delta)).
Local Notation wl' := (comp_shift sigma (ceval (tm_subst tau' (plam l')) rho' delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1envp T' B' wb' wl' (cenv_shift sigma rho')).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation T x z tau0 C0 :=
  (ty_subst (scons x (s1sub x z tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation V x z tau0 C0 := (tm_subst (s1sub x z tau0) (s1var (ty_dsubst z C0)))
  (z in scope function_scope).

Let GR : cereg (cenv_shift sigma rho). Proof. apply cereg_shift, G. Qed.
Let GR' : cereg (cenv_shift sigma rho'). Proof. apply cereg_shift, G'. Qed.
Let Rt : creg (chtube X). Proof. exact (proj1 (creg_tube_base _ RX)). Qed.
Let Ru : creg (chbase X). Proof. exact (proj2 (creg_tube_base _ RX)). Qed.
Let Rb : creg wb. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rb' : creg wb'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let Rl : creg wl. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rl' : creg wl'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let E1 : cereg env. Proof. apply cereg_cs1env; assumption. Qed.
Let E1' : cereg env'. Proof. apply cereg_cs1envp; assumption. Qed.

Let sat_dvar s0 c : Semantics.sat (dcomp s0 dvar) c <-> Semantics.sat s0 c.
Proof. apply Semantics.sat_ext; reflexivity. Qed.

(** At the base. *)
Theorem s1v_inst_base :
  cper (T (var 0) d tau C) env dvar (ceval (V (var 0) d tau C) env dvar) (ceval (V (var 0) d tau' C') env' dvar).
Proof.
  apply (s1v_rule_of _ _ _ _ (csv_dsubst d _ _ _ _ HC) (ckanv_dsubst d _ _ _ _ KC) _ _ _ _ _
    (s1var_sat phi delta sigma Hs) E1 E1'
    (s1v_sub_base phi Gamma delta sigma tau tau' rho rho' Hs G G' E C b b' l l' Hb Hp X T' B' r a a' RX RT' RB' PS)).
  intros s; apply (s1vrel_cof _ _ _ _ (c1cof_base_cs1envp _ _ _ _ _ s E1) (c1cof_base_cs1envp _ _ _ _ _ s E1')), IB.
Qed.

(** Along the tube, where the cofibration holds. *)
Theorem s1v_inst_tube s y : Semantics.sat (dcomp s dvar) a ->
  cper (T tube zeta tau C) (cenv_shift s env) (dscons y (dcomp s dvar))
    (ceval (V tube zeta tau C) (cenv_shift s env) (dscons y (dcomp s dvar)))
    (ceval (V tube zeta tau' C') (cenv_shift s env') (dscons y (dcomp s dvar))).
Proof.
  intros Ha.
  apply (s1v_rule_of _ _ _ _ (csv_dsubst zeta _ _ _ _ HC) (ckanv_dsubst zeta _ _ _ _ KC) _ _ _ _ _
    (NbeS1indLine.s1line_sat phi delta sigma Hs s y) (cereg_shift _ _ E1) (cereg_shift _ _ E1')
    (s1v_sub_tube phi Gamma delta sigma tau tau' rho rho' Hs G G' E C b b' l l' Hb Hp X T' B' r a a' RX RT' RB' PS
      s y Ha)).
  intros t; apply (s1vrel_cof _ _ _ _ (c1cof_tube_cs1envp _ _ _ _ _ s y t Rt Ru Rb Rl GR)
    (c1cof_tube_cs1envp _ _ _ _ _ s y t RT' RB' Rb' Rl' GR')).
  apply IT, (Semantics.sat_mono _ _ _ (proj1 (sat_dvar _ _) Ha)).
Qed.

(** The tube at the source against the base, where the cofibration
    holds. *)
Theorem s1v_inst_src s : Semantics.sat (dcomp s dvar) a ->
  cper (T tube zeta tau C) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))
    (ceval (V tube zeta tau C) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)))
    (ceval (V (var 0) zeta tau C) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))).
Proof.
  intros Ha.
  set (q := dsubst (dcomp s dvar) r).
  pose proof (csv_dsubst zeta _ _ _ _ HC) as HCz.
  pose proof (csv_wf_l _ _ _ _ HCz) as HCzz.
  assert (KCz : ckanv (map (csubst zeta) phi) (map (ty_dsubst zeta) (TS1 :: Gamma))
    (ty_dsubst zeta C) (ty_dsubst zeta C))
    by exact (ckanv_trans _ _ _ _ _ HCz (ckanv_dsubst zeta _ _ _ _ KC)
      (ckanv_sym _ _ _ _ HCz (ckanv_dsubst zeta _ _ _ _ KC))).
  pose proof (NbeS1indLine.s1line_sat phi delta sigma Hs s q) as Hq.
  pose proof (s1v_ctx _ _ _ _ (csv_id _ _ _ _ HCzz) (csv_dshift _ _ _ _ HCzz) _ Hq) as HD.
  apply (s1v_rule_of _ _ _ _ HCzz KCz _ _ _ _ _ Hq (cereg_shift _ _ E1) (cereg_shift _ _ E1)
    (s1v_sub_src phi Gamma delta sigma tau tau' rho rho' Hs G G' E C b b' l l' Hb Hp X T' B' r a a' RX RT' RB' PS
      s Ha HD)).
  intros t.
  assert (Qt : dsubst t q = dsubst (dcomp t s) r).
  { unfold q; rewrite !dsubst_dcomp, dsubst_id; reflexivity. }
  refine (s1vrel_cof _ (comp_shift (dcomp t s) (chbase X)) _ _
    (c1cof_tube_cs1envp _ _ _ _ _ s q t Rt Ru Rb Rl GR) _ _).
  - apply (c1cof_trans _ (comp_shift t (comp_shift s (chbase X)))).
    + apply c1cof_comp_eq, comp_eq_sym, comp_eq_shift_comp, Ru.
    + apply ccof_c1cof, ccof_shift, ccof_sym, (ccof_var 0 _ _ (cereg_shift _ _ E1)).
  - rewrite Qt; apply ITB, (Semantics.sat_mono _ _ _ (proj1 (sat_dvar _ _) Ha)).
Qed.

End Inst.
