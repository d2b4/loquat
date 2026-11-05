(** C4's [s1ind_comt] (S1indReadings.v) at a stage where the scrutinee
    reads a stuck composition in the circle, against the term
    composition of the [s1ind]s of the term side's tube and base read
    past the four entries of [cs1envp], as the rule [E_s1ind_com] reads
    its right side (NbeS1indTermSyntax.v's [s1t_com_term]). At every
    stage, under the environments shifted to it, the two are related at the end of
    NbeS1indTermLine.v's line by its [s1tline_kan_at], whose premises
    are NbeS1indTermInst.v's instances at the base, along the tube and
    at the source, at types matched to the line's by NbeS1indComTy.v;
    and the first is related to the term side's tube at the target
    where the cofibration holds and to its base along a trivial
    direction ([s1t_com_at]), as NbeS1indCom.v's [s1v_com_at] relates
    it to the instances of [s1var].

    Source: Written here, following C3's NbeS1indTermCom.v (CartesianCircle),
    unchanged but for C4's levels and for the relation at the circle,
    which reads its stage, so the bases move there by [cper_s1_iff]
    (part (n3d8d4b4e) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indTermInst,
    CartesianUniverses.NbeS1indTermLine, CartesianUniverses.NbeS1indComTy,
    CartesianUniverses.NbeS1indCom, CartesianUniverses.NbeFillS1,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeSemPath,
    CartesianUniverses.NbeLineInstance, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeSemJudg, CartesianUniverses.NbeHeadAt,
    CartesianUniverses.NbeSbS1, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeCofReadings, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeSemS1, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.KanEquations,
    CartesianUniverses.SubstLaws, CartesianUniverses.SyntaxLaws,
    CartesianInterval.Instances, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianUniverses Require Export NbeS1indTermInst NbeS1indTermLine NbeS1indComTy.
From Loquat.CartesianUniverses Require Import NbeS1indCom NbeFillS1 NbeKanFill NbeSemPath NbeLineInstance NbeSubstWk NbeSemJudg NbeHeadAt NbeSbS1
  NbeRegular NbeCofReadings NbeCtx NbeSemS1 NbeShiftLaws NbeSemDsubst KanEquations SubstLaws SyntaxLaws.

Section TermCom.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (HG : csem_ctx phi Gamma) (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C C' : ty) (b b' l l' u' t' : tm).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C') (KC : ckanv phi (TS1 :: Gamma) C C')
  (Hb : csem_tm_eq phi Gamma b b' (s1vbase C))
  (Hp : csem_tm_eq phi Gamma (plam l) (plam l') (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b)).
Variables (X T' : comp) (r r' : dim) (a a' : cof).

Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation B' := (comp_shift sigma (ceval (tm_subst tau' u') rho' delta)).
Local Notation wb := (comp_shift sigma (ceval (tm_subst tau b) rho delta)).
Local Notation wb' := (comp_shift sigma (ceval (tm_subst tau' b') rho' delta)).
Local Notation wl := (comp_shift sigma (ceval (tm_subst tau (plam l)) rho delta)).
Local Notation wl' := (comp_shift sigma (ceval (tm_subst tau' (plam l')) rho' delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1envp T' B' wb' wl' (cenv_shift sigma rho')).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation F := (fill TS1 r a tube (var 0)).
Local Notation R4 v := (tm_ren (fun k => 4 + k) (tm_dsubst d v)).
Local Notation R4t v := (tm_ren (fun k => 4 + k) (tm_dsubst (dup d) v)).
Local Notation xt := (R4t (tm_subst (dlift tau') t')).
Local Notation ut := (R4 (tm_subst tau' u')).
Local Notation T x z tau0 C0 :=
  (ty_subst (scons x (s1sub x z tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation V x z tau0 C0 := (tm_subst (s1sub x z tau0) (s1var (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation L C0 tau0 F0 := (ty_subst1 F0 (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
  (ty_dsubst (dcomp sigma delta) (ty_subst (up tau0) C0))))).

Hypotheses (RX : creg X) (RT' : creg T') (PS : s1parts X r a T' B' a')
  (Ht : forall s y, Semantics.sat (dcomp s dvar) a ->
     cper TS1 (cenv_shift s env) (dscons y (dcomp s dvar)) (ctube tube env dvar s y) (ctube xt env' dvar s y)).

Let RB' : creg B'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let Rb : creg wb. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rb' : creg wb'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let Rl : creg wl. Proof. apply creg_shift, creg_eval, G. Qed.
Let Rl' : creg wl'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let E1 : cereg env. Proof. apply cereg_cs1env; try assumption; apply cereg_shift, G. Qed.
Let E1' : cereg env'. Proof. apply cereg_cs1envp; try assumption; apply cereg_shift, G'. Qed.

(** As in NbeS1indTermInst.v: the term side's tube and base, as the
    [s1ind]s of the terms read past the four entries. *)
Local Notation Tt := (R4t (tm_subst (dlift tau') (s1ind (ty_dshift C') (tm_dshift b') (tm_dsubst (dup dshift) l') t'))).
Local Notation Ut := (R4 (tm_subst tau' (s1ind C' b' l' u'))).
Local Notation Ft := (fill TS1 r a' xt ut).

(** * The premises *)

(** The instances of [s1var] against the [s1ind]s of the terms
    (NbeS1indTermInst.v), and the types matched to the line's
    (NbeS1indComTy.v). *)
Let HB := s1t_inst_base phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' b b' l l' u' HC KC Hb Hp
  X T' r a a' RX RT' PS.
Let HT := s1t_inst_tube phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' b b' l l' u' HC KC Hb Hp
  X T' r a a' RX RT' PS t' Ht.
Let HTB := s1t_inst_src phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' b b' l l' u' HC KC Hb Hp
  X T' r a a' RX RT' PS.
Let TQt := s1v_com_teq_tube phi Gamma delta sigma tau tau' rho rho' HG Hs G G' E C C' HC X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r a a' PS.
Let TQb := s1v_com_teq_base phi Gamma delta sigma tau tau' rho rho' HG Hs G G' E C C' HC X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r a a' PS.
Let TQv := s1v_com_teq_var phi Gamma delta sigma tau tau' rho rho' HG Hs G G' E C C' HC X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r a a' PS.

(** The term side's line (NbeS1indTermLine.v), its filler's parts
    related to the scrutinee's: the cofibrations by [s1parts], the
    bases at the circle by NbeS1indTermInst.v's [s1t_sub_base], the
    tubes by [Ht], and the scrutinee's tube at the source against its
    base by NbeFillS1.v's [fill_s1_tube_base]. *)
Let Ea s : Semantics.sat (dcomp s dvar) a <-> Semantics.sat (dcomp s dvar) a'. Proof. apply (proj1 PS). Qed.

Let HB0 : cper TS1 env (dscons (dsubst dvar r) dvar) (ceval (var 0) env dvar) (ceval ut env' dvar).
Proof.
  apply (proj2 (cper_s1_iff _ _ _ _ E1)), (proj1 (cper_s1_iff _ dvar _ _ E1)).
  exact (proj2 (s1t_sub_base phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' b b' l l' u' HC Hb Hp
    X T' r a a' RX RT' PS)).
Qed.

Let Htb s : Semantics.sat (dcomp s dvar) a ->
  cper TS1 (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))
    (ctube tube env dvar s (dsubst (dcomp s dvar) r)) (comp_shift s (ceval (var 0) env dvar)).
Proof. exact (fill_s1_tube_base _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) RX Rb Rl PS s). Qed.

Let TL := s1tline_teq phi Gamma delta sigma tau tau' rho rho' Hs G G' E X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r r a a' xt ut HG eq_refl Ea HB0 Ht Htb C C' HC.
Let KL l0 t0 := s1tline_kan_at phi Gamma delta sigma tau tau' rho rho' Hs G G' E X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r r a a' xt ut HG eq_refl Ea HB0 Ht Htb l0 C C' KC t0.

(** The bases at the source, at the line's type, as NbeS1indCom.v's
    [s1v_com_base] relates them, and under the environments shifted to
    the stage [t], as its [s1v_com_base_at]. *)
Lemma s1t_com_base :
  cper (L C tau F) env (dscons (dsubst dvar r) dvar) (ceval (V (var 0) d tau C) env dvar) (ceval Ut env' dvar).
Proof.
  destruct TQb as (l1 & Q1); destruct TQv as (l2 & Q2).
  apply (proj2 (cper_teq l1 _ _ _ _ _ _ _ _ E1 E1' Q1)).
  apply (proj1 (cper_ty_dsubst_seq _ (dscons (dsubst dvar r) dvar) _ dvar _ _ _ E1' (dcomp_id_l _))).
  rewrite s1var_ty_base by (intros n; unfold dcomp; destruct (dsubst sigma (delta n)); reflexivity).
  apply (proj1 (cper_teq l2 _ _ _ _ _ _ _ _ E1 E1' Q2)), HB.
Qed.

Lemma s1t_com_base_at t :
  cper (L C tau F) (cenv_shift t env) (dscons (dsubst (dcomp t dvar) r) (dcomp t dvar))
    (ceval (V (var 0) d tau C) (cenv_shift t env) (dcomp t dvar)) (ceval Ut (cenv_shift t env') (dcomp t dvar)).
Proof.
  assert (Et : cereg (cenv_shift t env)) by apply cereg_shift, E1.
  assert (Et' : cereg (cenv_shift t env')) by apply cereg_shift, E1'.
  pose proof (cper_shift _ _ _ _ _ t E1 s1t_com_base) as B.
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ E1) Et (ceenv_refl _) _
    (comp_eq_shift_eval _ _ _ _ E1) (comp_eq_shift_eval _ _ _ _ E1') (creg_eval _ _ _ Et) (creg_eval _ _ _ Et') B).
  intros [| n]; cbn; [rewrite dsubst_dcomp, !dsubst_id; reflexivity | reflexivity].
Qed.

(** The tubes where the cofibration holds, at the line's type. *)
Lemma s1t_com_tube s x : Semantics.sat (dcomp s dvar) a ->
  cper (L C tau F) (cenv_shift s env) (dscons x (dcomp s dvar))
    (ceval (V tube zeta tau C) (cenv_shift s env) (dscons x (dcomp s dvar)))
    (ceval Tt (cenv_shift s env') (dscons x (dcomp s dvar))).
Proof.
  intros Ha; destruct (TQt s x Ha) as (l1 & Q1).
  apply (proj2 (cper_teq l1 _ _ _ _ _ _ _ _ (cereg_shift _ _ E1) (cereg_shift _ _ E1) Q1)), HT, Ha.
Qed.

(** * At every stage *)

(** At the stage [t], under the environments shifted to it, the
    evaluation of [s1ind_comt] and the term composition are related at
    the end of the line, and the first is related to the term side's
    tube at the target where the cofibration holds and to its base
    along a trivial direction. *)
Theorem s1t_com_at t :
  let e := dscons (dsubst (dcomp t dvar) r') (dcomp t dvar) in
  let D0 := ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) C)) r r' a) (cenv_shift t env) (dcomp t dvar) in
  cper (L C tau F) (cenv_shift t env) e D0 (ceval (com (L C' tau' Ft) r r' a' Tt Ut) (cenv_shift t env') (dcomp t dvar)) /\
  (Semantics.sat (dcomp t dvar) a -> cper (L C tau F) (cenv_shift t env) e D0 (ceval Tt (cenv_shift t env') e)) /\
  (dsubst (dcomp t dvar) r = dsubst (dcomp t dvar) r' ->
     cper (L C tau F) (cenv_shift t env) e D0 (ceval Ut (cenv_shift t env') (dcomp t dvar))).
Proof.
  cbv zeta; unfold s1ind_comt, KanEquations.s1ind_com; rewrite s1var_base, s1var_tube.
  assert (Et : cereg (cenv_shift t env)) by apply cereg_shift, E1.
  assert (Et' : cereg (cenv_shift t env')) by apply cereg_shift, E1'.
  assert (Q : forall s x, seq (dscons x (dcomp (dcomp s t) dvar)) (dscons x (dcomp s (dcomp t dvar))))
    by (intros s x [| n]; reflexivity).
  assert (Qs : forall s, seq (dcomp (dcomp s t) dvar) (dcomp s (dcomp t dvar))) by (intros s n; reflexivity).
  assert (Es : forall s, ceenv (cenv_shift (dcomp s t) env) (cenv_shift s (cenv_shift t env)))
    by (intros s; apply ceenv_sym, ceenv_shift_comp, E1).
  assert (Es' : forall s, ceenv (cenv_shift (dcomp s t) env') (cenv_shift s (cenv_shift t env')))
    by (intros s; apply ceenv_sym, ceenv_shift_comp, E1').
  assert (Rs : forall s, cereg (cenv_shift s (cenv_shift t env))) by (intros s; apply cereg_shift, Et).
  assert (Rs' : forall s, cereg (cenv_shift s (cenv_shift t env'))) by (intros s; apply cereg_shift, Et').
  assert (Rd : forall s, cereg (cenv_shift (dcomp s t) env)) by (intros s; apply cereg_shift, E1).
  assert (Rd' : forall s, cereg (cenv_shift (dcomp s t) env')) by (intros s; apply cereg_shift, E1').
  assert (Ha : forall s, Semantics.sat (dcomp s (dcomp t dvar)) a -> Semantics.sat (dcomp (dcomp s t) dvar) a)
    by (intros s; apply (proj1 (Semantics.sat_ext _ _ _ (fun n => eq_sym (Qs s n))))).
  destruct TL as (l0 & HL).
  refine (KL l0 t r r r' r' a a' _ _ _ _ eq_refl eq_refl _ _ _ _ _).
  - intros s; apply (proj1 PS).
  - intros s x; exact (cteq_eenv l0 _ _ _ _ _ _ _ _ _ _ (Rd s) (Rd' s) (Rs s) (Rs' s)
      (Es s) (Q s x) (Es' s) (Q s x) (HL (dcomp s t) x)).
  - exact (s1t_com_base_at t).
  - intros s x Hx.
    refine (cper_move _ _ _ _ _ _ _ _ _ (Rd s) (Rs s) (Es s) (Q s x)
      (comp_eq_eval _ _ _ _ _ (Es s) (Q s x)) (comp_eq_eval _ _ _ _ _ (Es' s) (Q s x))
      (creg_eval _ _ _ (Rs s)) (creg_eval _ _ _ (Rs' s)) (s1t_com_tube (dcomp s t) x (Ha s Hx))).
  - intros s Hx.
    assert (Qr : dsubst (dcomp (dcomp s t) dvar) r = dsubst (dcomp s (dcomp t dvar)) r)
      by (apply dsubst_seq, Qs).
    pose proof (s1v_com_src phi Gamma delta sigma tau tau' rho rho' HG Hs G G' E C C' HC X T' B' wb wb' wl wl'
      RX RT' RB' Rb Rb' Rl Rl' r a a' PS HTB (dcomp s t) (Ha s Hx)) as P; rewrite Qr in P.
    refine (cper_move _ _ _ _ _ _ _ _ _ (Rd s) (Rs s) (Es s) (Q s _)
      (comp_eq_eval _ _ _ _ _ (Es s) (Q s _)) _ (creg_eval _ _ _ (Rs s)) _ P).
    + eapply comp_eq_trans; [apply comp_eq_sym, comp_eq_shift_comp, creg_eval, E1 |].
      apply comp_eq_shift, comp_eq_shift_eval, E1.
    + apply creg_shift, creg_eval, Et.
Qed.

End TermCom.
