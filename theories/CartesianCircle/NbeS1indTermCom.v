(** C3's [s1ind_comt] (S1indReadings.v) at a stage where the scrutinee
    reads a stuck composition in the circle, against the term
    composition of the [s1ind]s of the term side's tube and base read
    past the four entries of [cs1envp], as the rule [E_s1ind_com] reads
    its right side ([s1t_com_term]). At every stage, under the
    environments shifted to it, the two are related at the end of
    NbeS1indTermLine.v's line by its [s1tline_kan_at], whose premises
    are NbeS1indTermInst.v's instances at the base, along the tube and
    at the source, at types matched to the line's by NbeS1indComTy.v;
    and the first is related to the term side's tube at the target
    where the cofibration holds and to its base along a trivial
    direction ([s1t_com_at]), as NbeS1indCom.v's [s1v_com_at] relates
    it to the instances of [s1var].

    Source: Written here, for the rule [E_s1ind_com] of C3's Typing.v
    (after Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21),
    after C3's NbeS1indCom.v, whose [s1v_com_base], [s1v_com_base_at],
    [s1v_com_tube] and [s1v_com_at] it restates with the other side
    given by terms, and whose [s1v_com_src] it uses.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indTermInst, CartesianCircle.NbeS1indTermLine,
    CartesianCircle.NbeS1indComTy, CartesianCircle.NbeS1indCom,
    CartesianCircle.S1indReadings, CartesianCircle.NbeFillS1,
    CartesianCircle.NbeKanFill, CartesianCircle.NbeSemPath,
    CartesianCircle.SubstLaws, CartesianCircle.SyntaxLaws,
    CartesianInterval.Instances, CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianCircle Require Export NbeS1indTermInst NbeS1indTermLine NbeS1indComTy.
From Loquat.CartesianCircle Require Import NbeS1indCom S1indReadings NbeFillS1 NbeKanFill NbeSemPath
  SubstLaws SyntaxLaws.

(** The filler of a composition in the circle read past the four
    entries of [cs1envp] at the stage [d], as the filler of its parts
    read there. *)
Lemma s1t_fill_eq d tau r0 a0 t u :
  tm_ren (fun k => 4 + k) (tm_dsubst (dup d) (tm_subst (dlift tau) (fill TS1 r0 a0 t u))) =
  fill TS1 (dsubst d r0) (csubst d a0) (tm_ren (fun k => 4 + k) (tm_dsubst (dup d) (tm_subst (dlift tau) t)))
    (tm_ren (fun k => 4 + k) (tm_dsubst d (tm_subst tau u))).
Proof.
  unfold fill; cbn [tm_subst tm_dsubst tm_ren ty_subst ty_dsubst ty_ren]; f_equal.
  - destruct r0; reflexivity.
  - unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros n; reflexivity.
  - rewrite tm_dsubst_ren; f_equal; rewrite !tm_dsubst_subst, !tm_dsubst_comp.
    rewrite (tm_dsubst_ext t (fun n => dsubst (dup (dup d)) (dup dshift n)) (fun n => dsubst (dup dshift) (dup d n)))
      by (intros [| n]; cbn; [reflexivity | destruct (d n); reflexivity]).
    apply tm_subst_ext; intros n; unfold dlift, tm_dshift; rewrite !tm_dsubst_comp.
    apply tm_dsubst_ext; intros m; cbn; destruct (d m); reflexivity.
  - rewrite tm_subst_dshift; unfold tm_dshift; rewrite tm_dsubst_ren; f_equal; rewrite !tm_dsubst_comp.
    apply tm_dsubst_ext; intros n; cbn; destruct (d n); reflexivity.
Qed.

Section TermCom.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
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
Let TQt := s1v_com_teq_tube phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' HC X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r a a' PS.
Let TQb := s1v_com_teq_base phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' HC X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r a a' PS.
Let TQv := s1v_com_teq_var phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' HC X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r a a' PS.

(** The term side's line (NbeS1indTermLine.v), its filler's parts
    related to the scrutinee's: the cofibrations by [s1parts], the
    bases at the circle by NbeS1indTermInst.v's [s1t_sub_base], the
    tubes by [Ht], and the scrutinee's tube at the source against its
    base by NbeFillS1.v's [fill_s1_tube_base]. *)
Let Ea s : Semantics.sat (dcomp s dvar) a <-> Semantics.sat (dcomp s dvar) a'. Proof. apply (proj1 PS). Qed.

Let HB0 : cper TS1 env (dscons (dsubst dvar r) dvar) (ceval (var 0) env dvar) (ceval ut env' dvar).
Proof.
  exact (proj2 (s1t_sub_base phi Gamma delta sigma tau tau' rho rho' Hs G G' E C b b' l l' u' Hb Hp
    X T' r a a' RX RT' PS)).
Qed.

Let Htb s : Semantics.sat (dcomp s dvar) a ->
  cper TS1 (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))
    (ctube tube env dvar s (dsubst (dcomp s dvar) r)) (comp_shift s (ceval (var 0) env dvar)).
Proof. exact (fill_s1_tube_base _ _ _ _ _ _ _ _ _ (cereg_shift sigma _ G) RX Rb Rl PS s). Qed.

Let TL s y := s1tline_teq phi Gamma delta sigma tau tau' rho rho' Hs G G' E X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r r a a' xt ut eq_refl Ea HB0 Ht Htb C C' HC s y.
Let KL t0 := s1tline_kan_at phi Gamma delta sigma tau tau' rho rho' Hs G G' E X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r r a a' xt ut eq_refl Ea HB0 Ht Htb C C' KC t0.

(** The bases at the source, at the line's type, as NbeS1indCom.v's
    [s1v_com_base] relates them, and under the environments shifted to
    the stage [t], as its [s1v_com_base_at]. *)
Lemma s1t_com_base :
  cper (L C tau F) env (dscons (dsubst dvar r) dvar) (ceval (V (var 0) d tau C) env dvar) (ceval Ut env' dvar).
Proof.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ TQb)).
  apply (proj1 (cper_ty_dsubst_seq _ (dscons (dsubst dvar r) dvar) _ dvar _ _ _ E1' (dcomp_id_l _))).
  rewrite s1var_ty_base by (intros n; unfold dcomp; destruct (dsubst sigma (delta n)); reflexivity).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ TQv)), HB.
Qed.

Lemma s1t_com_base_at t :
  cper (L C tau F) (cenv_shift t env) (dscons (dsubst (dcomp t dvar) r) (dcomp t dvar))
    (ceval (V (var 0) d tau C) (cenv_shift t env) (dcomp t dvar)) (ceval Ut (cenv_shift t env') (dcomp t dvar)).
Proof.
  assert (Et : cereg (cenv_shift t env)) by apply cereg_shift, E1.
  assert (Et' : cereg (cenv_shift t env')) by apply cereg_shift, E1'.
  pose proof (cper_shift _ _ _ _ _ t E1 s1t_com_base) as B.
  refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ E1) Et (ceenv_refl _) _
    (comp_eq_eval_shift _ _ _ _ E1) (comp_eq_eval_shift _ _ _ _ E1') (creg_eval _ _ _ Et) (creg_eval _ _ _ Et') B).
  intros [| n]; cbn; [rewrite dsubst_dcomp, !dsubst_id; reflexivity | reflexivity].
Qed.

(** The tubes where the cofibration holds, at the line's type. *)
Lemma s1t_com_tube s x : Semantics.sat (dcomp s dvar) a ->
  cper (L C tau F) (cenv_shift s env) (dscons x (dcomp s dvar))
    (ceval (V tube zeta tau C) (cenv_shift s env) (dscons x (dcomp s dvar)))
    (ceval Tt (cenv_shift s env') (dscons x (dcomp s dvar))).
Proof. intros Ha; apply (proj2 (cper_teq _ _ _ _ _ _ _ _ (TQt s x Ha))), HT, Ha. Qed.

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
  cbv zeta; unfold s1ind_comt, Typing.s1ind_com; rewrite s1var_base, s1var_tube.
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
  refine (KL t r r r' r' a a' _ _ _ _ eq_refl eq_refl _ _ _ _ _).
  - intros s; apply (proj1 PS).
  - intros s x; refine (proj1 (cteq_ext_iff _ _ _ _ _ _ _ _ _ _ (Rd s) (Rs s) (Rd' s) (Rs' s)
      (Es s) (Q s x) (Es' s) (Q s x)) _).
    exact (TL (dcomp s t) x).
  - exact (s1t_com_base_at t).
  - intros s x Hx.
    refine (cper_ext _ _ _ _ _ _ _ _ _ (Rd s) (Rs s) (Es s) (Q s x)
      (comp_eq_eval _ _ _ _ _ (Es s) (Q s x)) (comp_eq_eval _ _ _ _ _ (Es' s) (Q s x))
      (creg_eval _ _ _ (Rs s)) (creg_eval _ _ _ (Rs' s)) (s1t_com_tube (dcomp s t) x (Ha s Hx))).
  - intros s Hx.
    assert (Qr : dsubst (dcomp (dcomp s t) dvar) r = dsubst (dcomp s (dcomp t dvar)) r)
      by (apply dsubst_seq, Qs).
    pose proof (s1v_com_src phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' HC X T' B' wb wb' wl wl'
      RX RT' RB' Rb Rb' Rl Rl' r a a' PS HTB (dcomp s t) (Ha s Hx)) as P; rewrite Qr in P.
    refine (cper_ext _ _ _ _ _ _ _ _ _ (Rd s) (Rs s) (Es s) (Q s _)
      (comp_eq_eval _ _ _ _ _ (Es s) (Q s _)) _ (creg_eval _ _ _ (Rs s)) _ P).
    + eapply comp_eq_trans; [apply comp_eq_sym, comp_eq_shift_comp, creg_eval, E1 |].
      apply comp_eq_shift, comp_eq_eval_shift, E1.
    + apply creg_shift, creg_eval, Et.
Qed.

(** * The rule's right side *)

(** The term [s1ind_com] of the rule [E_s1ind_com], read past the four
    entries, is the composition of [s1t_com_at] at the scrutinee's
    dimensions and cofibration read at the stage. *)
Lemma s1t_com_term r0 r0' a0 :
  R4 (tm_subst tau' (Typing.s1ind_com C' b' l' r0 r0' a0 t' u')) =
  com (L C' tau' (fill TS1 (dsubst d r0) (csubst d a0) xt ut)) (dsubst d r0) (dsubst d r0') (csubst d a0) Tt Ut.
Proof.
  unfold Typing.s1ind_com; cbn [tm_subst tm_dsubst tm_ren]; f_equal.
  rewrite <- s1t_fill_eq, s1line_eq; unfold ty_subst1, ty_dshift.
  rewrite ty_subst_comp, ty_dsubst_subst, ty_ren_subst, ty_dsubst_comp.
  rewrite (ty_dsubst_ext C' (fun n => dsubst (dup d) (dshift n)) zeta) by (intros n; reflexivity).
  apply ty_subst_ext; intros [| k]; cbn; [reflexivity |].
  unfold dlift, tm_dshift, s1line_rest; rewrite tm_dsubst_comp; reflexivity.
Qed.

End TermCom.
