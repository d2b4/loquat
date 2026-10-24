(** C3's composition [s1ind_comt] (S1indReadings.v) at a stage where
    the scrutinee reads a stuck composition in the circle, against
    another side given by its tube, base and cofibration as [s1parts]
    asks (NbeFillS1.v), related at the end of its line: the two evaluations are related at the motive
    along the filler at [r'] by [s1line_kan]'s [ckan_at]
    (NbeS1indLine.v), from the [s1ind]s of the bases, of the tubes, and
    of the tube at the source against the base, related at their
    instances of [s1var] (NbeS1indVar.v), at types matched to the
    line's by NbeS1indComTy.v. At every later stage, under the
    environments shifted to it, the same premises, shifted, give the
    line's [ckan_at] there by [s1line_kan_at] ([s1v_com_at], with the
    bases there as [s1v_com_base_at]): the two
    evaluations related, and the first related to the other's tube at
    the target where the cofibration holds and to the other's base
    along a trivial direction.

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), from C3's
    NbeS1indLine.v, NbeS1indVar.v and NbeS1indComTy.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indComTy, CartesianCircle.S1indReadings,
    CartesianCircle.NbeCofinalGlue, CartesianCircle.NbeKanFill,
    CartesianCircle.NbeLineInstance,
    CartesianCircle.NbeSemPath, CartesianCircle.SubstLaws,
    CartesianCircle.SyntaxLaws, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeS1indComTy.
From Loquat.CartesianCircle Require Import S1indReadings NbeCofinalGlue NbeKanFill NbeLineInstance
  NbeSemPath SubstLaws SyntaxLaws.

Section Com.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C C' : ty).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C') (KC : ckanv phi (TS1 :: Gamma) C C').
(** The scrutinee [X], and the other side by its tube [T'] and base
    [B']. *)
Variables (X T' B' wb wb' wl wl' : comp).
Hypotheses (RX : creg X) (RT' : creg T') (RB' : creg B') (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl)
  (Rl' : creg wl').
Variables (r r' : dim) (a a' : cof).
Hypotheses (PS : s1parts X r a T' B' a').

(** The scrutinee's stage, the line's dimensions, the environments of
    [s1ind_comt], its tube and filler, the instances of [s1var] at [x]
    and [z] with their types, and the line. *)
Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1envp T' B' wb' wl' (cenv_shift sigma rho')).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation F := (fill TS1 r a tube (var 0)).
Local Notation T x z tau0 C0 :=
  (ty_subst (scons x (s1sub x z tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation V x z tau0 C0 := (tm_subst (s1sub x z tau0) (s1var (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation L C0 tau0 F0 := (ty_subst1 F0 (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
  (ty_dsubst (dcomp sigma delta) (ty_subst (up tau0) C0))))).

Let E1 : cereg env. Proof. apply cereg_cs1env; try assumption; apply cereg_shift, G. Qed.
Let E1' : cereg env'. Proof. apply cereg_cs1envp; try assumption; apply cereg_shift, G'. Qed.

(** The types matched to the line's (NbeS1indComTy.v). *)
Let TQt := s1v_com_teq_tube phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' HC X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r a a' PS.
Let TQb := s1v_com_teq_base phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' HC X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r a a' PS.
Let TQv := s1v_com_teq_var phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' HC X T' B' wb wb' wl wl'
  RX RT' RB' Rb Rb' Rl Rl' r a a' PS.
(** * The composition *)

(** The instances of [s1var] related: at the base, along the tube where
    the cofibration holds, and the tube at the source against the
    base. *)
Hypotheses
  (HB : cper (T (var 0) d tau C) env dvar (ceval (V (var 0) d tau C) env dvar)
     (ceval (V (var 0) d tau' C') env' dvar))
  (HT : forall s y, Semantics.sat (dcomp s dvar) a ->
     cper (T tube zeta tau C) (cenv_shift s env) (dscons y (dcomp s dvar))
       (ceval (V tube zeta tau C) (cenv_shift s env) (dscons y (dcomp s dvar)))
       (ceval (V tube zeta tau' C') (cenv_shift s env') (dscons y (dcomp s dvar))))
  (HTB : forall s, Semantics.sat (dcomp s dvar) a ->
     cper (T tube zeta tau C) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))
       (ceval (V tube zeta tau C) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)))
       (ceval (V (var 0) zeta tau C) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)))).

(** The premises of the line's [ckan_at]: the bases at the source,
    the tubes where the cofibration holds, and the tube at the source
    against the base. *)
Lemma s1v_com_base :
  cper (L C tau F) env (dscons (dsubst dvar r) dvar) (ceval (V (var 0) d tau C) env dvar)
    (ceval (V (var 0) d tau' C') env' dvar).
Proof.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ TQb)).
  apply (proj1 (cper_ty_dsubst_seq _ (dscons (dsubst dvar r) dvar) _ dvar _ _ _ E1' (dcomp_id_l _))).
  rewrite s1var_ty_base by (intros n; unfold dcomp; destruct (dsubst sigma (delta n)); reflexivity).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ TQv)), HB.
Qed.

Lemma s1v_com_tube s x : Semantics.sat (dcomp s dvar) a ->
  cper (L C tau F) (cenv_shift s env) (dscons x (dcomp s dvar))
    (ceval (V tube zeta tau C) (cenv_shift s env) (dscons x (dcomp s dvar)))
    (ceval (V tube zeta tau' C') (cenv_shift s env') (dscons x (dcomp s dvar))).
Proof. intros Ha; apply (proj2 (cper_teq _ _ _ _ _ _ _ _ (TQt s x Ha))), HT, Ha. Qed.

Lemma s1v_com_src s : Semantics.sat (dcomp s dvar) a ->
  cper (L C tau F) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar))
    (ceval (V tube zeta tau C) (cenv_shift s env) (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)))
    (comp_shift s (ceval (V (var 0) d tau C) env dvar)).
Proof.
  intros Ha.
  assert (Es : cereg (cenv_shift s env)) by apply cereg_shift, E1.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ (TQt s _ Ha))).
  apply (cper_r_eq _ _ _ _ (ceval (V (var 0) d tau C) (cenv_shift s env) (dcomp s dvar)));
    [exact Es | apply creg_shift, creg_eval, E1 | apply comp_eq_sym, comp_eq_eval_shift, E1 |].
  rewrite <- (cper_r_dsubst _ _ _ _ _ dshift _ (dscons (dsubst (dcomp s dvar) r) (dcomp s dvar)));
    [| exact Es | exact Es | apply creg_eval, Es | intros n; reflexivity].
  rewrite s1var_base_dshift; apply HTB, Ha.
Qed.

(** The two evaluations of [s1ind_comt] related at the end of the
    line. *)
Theorem s1v_com :
  cper (L C tau F) env (dscons (dsubst dvar r') dvar)
    (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) C)) r r' a) env dvar)
    (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau') C')) r r' a') env' dvar).
Proof.
  unfold s1ind_comt, Typing.s1ind_com; rewrite !s1var_base, !s1var_tube.
  refine (proj1 (s1line_kan phi Gamma delta sigma tau tau' rho rho' Hs G G' E X T' B' wb wb' wl wl'
    RX RT' RB' Rb Rb' Rl Rl' r a a' PS C C' KC r r r' r' a a' _ _ _ _ eq_refl eq_refl _ _
    s1v_com_base s1v_com_tube s1v_com_src)).
  - intros s; apply (proj1 PS).
  - exact (s1line_teq _ _ _ _ _ _ _ _ Hs G G' E _ _ _ _ _ _ _ RX RT' RB' Rb Rb' Rl Rl' _ _ _ PS _ _ HC).
Qed.

(** * At every stage *)

(** The bases at the source, under the environments shifted to the
    stage [t]. *)
Lemma s1v_com_base_at t :
  cper (L C tau F) (cenv_shift t env) (dscons (dsubst (dcomp t dvar) r) (dcomp t dvar))
    (ceval (V (var 0) d tau C) (cenv_shift t env) (dcomp t dvar))
    (ceval (V (var 0) d tau' C') (cenv_shift t env') (dcomp t dvar)).
Proof.
  assert (Et : cereg (cenv_shift t env)) by apply cereg_shift, E1.
  assert (Et' : cereg (cenv_shift t env')) by apply cereg_shift, E1'.
  pose proof (cper_shift _ _ _ _ _ t E1 s1v_com_base) as B.
  refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ E1) Et (ceenv_refl _) _
    (comp_eq_eval_shift _ _ _ _ E1) (comp_eq_eval_shift _ _ _ _ E1') (creg_eval _ _ _ Et) (creg_eval _ _ _ Et') B).
  intros [| n]; cbn; [rewrite dsubst_dcomp, !dsubst_id; reflexivity | reflexivity].
Qed.

(** At the stage [t], under the environments shifted to it, the two
    evaluations are related at the end of the line, and the first is
    related to the other's tube at the target where the cofibration
    holds and to the other's base along a trivial direction. *)
Theorem s1v_com_at t :
  let e := dscons (dsubst (dcomp t dvar) r') (dcomp t dvar) in
  let D0 := ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) C)) r r' a) (cenv_shift t env) (dcomp t dvar) in
  cper (L C tau F) (cenv_shift t env) e D0
    (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau') C')) r r' a') (cenv_shift t env') (dcomp t dvar)) /\
  (Semantics.sat (dcomp t dvar) a ->
     cper (L C tau F) (cenv_shift t env) e D0 (ceval (V tube zeta tau' C') (cenv_shift t env') e)) /\
  (dsubst (dcomp t dvar) r = dsubst (dcomp t dvar) r' ->
     cper (L C tau F) (cenv_shift t env) e D0 (ceval (V (var 0) d tau' C') (cenv_shift t env') (dcomp t dvar))).
Proof.
  cbv zeta; unfold s1ind_comt, Typing.s1ind_com; rewrite !s1var_base, !s1var_tube.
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
  refine (s1line_kan_at phi Gamma delta sigma tau tau' rho rho' Hs G G' E X T' B' wb wb' wl wl'
    RX RT' RB' Rb Rb' Rl Rl' r a a' PS C C' KC t r r r' r' a a' _ _ _ _ eq_refl eq_refl _ _ _ _ _).
  - intros s; apply (proj1 PS).
  - intros s x; refine (proj1 (cteq_ext_iff _ _ _ _ _ _ _ _ _ _ (Rd s) (Rs s) (Rd' s) (Rs' s)
      (Es s) (Q s x) (Es' s) (Q s x)) _).
    exact (s1line_teq _ _ _ _ _ _ _ _ Hs G G' E _ _ _ _ _ _ _ RX RT' RB' Rb Rb' Rl Rl' _ _ _ PS _ _ HC (dcomp s t) x).
  - exact (s1v_com_base_at t).
  - intros s x Hx.
    refine (cper_ext _ _ _ _ _ _ _ _ _ (Rd s) (Rs s) (Es s) (Q s x)
      (comp_eq_eval _ _ _ _ _ (Es s) (Q s x)) (comp_eq_eval _ _ _ _ _ (Es' s) (Q s x))
      (creg_eval _ _ _ (Rs s)) (creg_eval _ _ _ (Rs' s)) (s1v_com_tube (dcomp s t) x (Ha s Hx))).
  - intros s Hx.
    assert (Qr : dsubst (dcomp (dcomp s t) dvar) r = dsubst (dcomp s (dcomp t dvar)) r)
      by (apply dsubst_seq, Qs).
    pose proof (s1v_com_src (dcomp s t) (Ha s Hx)) as P; rewrite Qr in P.
    refine (cper_ext _ _ _ _ _ _ _ _ _ (Rd s) (Rs s) (Es s) (Q s _)
      (comp_eq_eval _ _ _ _ _ (Es s) (Q s _)) _ (creg_eval _ _ _ (Rs s)) _ P).
    + eapply comp_eq_trans; [apply comp_eq_sym, comp_eq_shift_comp, creg_eval, E1 |].
      apply comp_eq_shift, comp_eq_eval_shift, E1.
    + apply creg_shift, creg_eval, Et.
Qed.

End Com.
