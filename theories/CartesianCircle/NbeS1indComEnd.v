(** C3's composition [s1ind_comt] (S1indReadings.v) at a stage where
    both scrutinees, read from terms, are stuck compositions in the
    circle, related at the motive at the scrutinee: any two
    computations related at the end of the line, as NbeS1indCom.v's
    [s1v_com] relates the two evaluations, are related there, since
    the line's end is equal to the motive at the scrutinee by the motive's
    [csv], the filler at the target related to the scrutinee by
    NbeFillS1End.v's [fill_s1_end] and the rest of the line's
    substitution read past the four entries of [cs1env] on one side
    only ([s1v_end_rest]). At a later stage along a trivial direction
    or where the cofibration holds, a computation related there to the
    other side's [s1ind] of the base, or of the tube at the target, is
    related to the evaluation shifted there, by NbeS1indCom.v's
    [s1v_com_at] ([s1v_com_on]).

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), from C3's
    NbeS1indCom.v and NbeFillS1End.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indCom, CartesianCircle.S1indReadings,
    CartesianCircle.NbeFillS1End, CartesianCircle.NbeSemMotive,
    CartesianCircle.NbeS1Order, CartesianCircle.NbeS1Laws,
    CartesianCircle.NbeKanFill, CartesianCircle.NbeLineInstance,
    CartesianCircle.NbeSemPath, CartesianCircle.NbeSemEquiv,
    CartesianCircle.NbeValidSubst, CartesianCircle.NbeKanS1Read,
    CartesianCircle.SubstLaws, CartesianCircle.SyntaxLaws,
    CartesianCircle.ContextLaws, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeS1indCom.
From Loquat.CartesianCircle Require Import S1indReadings NbeFillS1End NbeSemMotive NbeS1Order NbeS1Laws
  NbeKanFill NbeLineInstance NbeSemPath NbeSemEquiv NbeValidSubst NbeKanS1Read SubstLaws SyntaxLaws ContextLaws.

Section End.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C C' : ty).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C') (KC : ckanv phi (TS1 :: Gamma) C C').
Variables (u u' : tm) (wb wl : comp).
Hypotheses (Rb : creg wb) (Rl : creg wl).

(** The scrutinee's stage, the line's dimensions, the scrutinees read
    from [u] and [u'] at the stage [σ], and the environment of
    [s1ind_comt]. *)
Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation R := (cenv_shift sigma rho).
Local Notation X := (comp_shift sigma (ceval u rho delta)).
Local Notation X' := (comp_shift sigma (ceval u' rho' delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).

Let GR : cereg R. Proof. apply cereg_shift, G. Qed.
Let RX : creg X. Proof. apply creg_shift, creg_eval, G. Qed.

(** The rest of the line's substitution, past the entries of [cs1env],
    related to the motive's substitution at the line's dimensions
    without them. *)
Lemma s1v_end_rest e :
  csub_per (dctx zeta Gamma) (dscons e dvar) (s1line_rest zeta tau) env (fun k => tm_dsubst zeta (tau k)) R.
Proof.
  assert (Q : csctx Gamma delta) by exact (proj1 (proj1 (csv_id _ _ _ _ HC) delta Hs)).
  pose proof (csub_per_shift _ _ _ _ _ _ sigma G G (csub_per_refl_l _ _ _ _ _ _ Q G G' E)) as B1.
  assert (Qs : seq d (dcomp (dscons e dvar) zeta))
    by (intros n; unfold dcomp; destruct (dsubst sigma (delta n)); reflexivity).
  pose proof (csub_per_dsubst Gamma d (dscons e dvar) zeta _ _ _ _ GR GR Qs B1) as B2.
  pose proof (cereg_ccons _ _ Rl GR) as C1. pose proof (cereg_ccons _ _ Rb C1) as C2.
  pose proof (cereg_ccons _ _ (creg_cs1tube _ RX) C2) as C3.
  pose proof (csub_per_wk_l _ _ _ _ _ _ _ GR GR Rl B2) as B3.
  pose proof (csub_per_wk_l _ _ _ _ _ _ _ C1 GR Rb B3) as B4.
  pose proof (csub_per_wk_l _ _ _ _ _ _ _ C2 GR (creg_cs1tube _ RX) B4) as B5.
  pose proof (csub_per_wk_l _ _ _ _ _ _ _ C3 GR (proj2 (creg_tube_base _ RX)) B5) as B6.
  refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ B6); intros k; unfold s1line_rest; rewrite ?tm_ren_comp; reflexivity.
Qed.

Variables (r r' : dim) (a : cof).
Hypotheses (PX : cper TS1 R d X X') (H : chcom X r r' a).

Let E1 : cereg env. Proof. apply cereg_cs1env; try assumption; apply cereg_shift, G. Qed.

Let SX s : cs1 (comp_shift s X) (comp_shift s X).
Proof. destruct PX as (_ & _ & P); exact (cs1_trans _ _ _ (P s) (cs1_sym _ _ (P s))). Qed.

(** At its end, the line is equal to the motive at the scrutinee. *)
Lemma s1v_end_teq :
  cteq (ty_subst1 (fill TS1 r a (papp (var 1) (dvar 0)) (var 0)) (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
    (ty_dsubst d (ty_subst (up tau) C))))) env (dscons (dsubst dvar r') dvar)
    (ty_subst (scons u tau) C) R d.
Proof.
  assert (Q1 : seq (dcomp (dscons (dsubst dvar r') dvar) dvar) (dscons (dsubst dvar r') dvar))
    by (intros n; reflexivity).
  assert (Q2 : seq (dcomp (dscons (dsubst dvar r') dvar) zeta) d)
    by (intros n; unfold dcomp; destruct (dsubst sigma (delta n)); reflexivity).
  apply (proj1 (cteq_ext_iff _ _ _ _ _ _ _ _ _ _ E1 E1 GR GR (ceenv_refl _) Q1 (ceenv_refl _) Q2)).
  apply (proj1 (cteq_ty_dsubst _ _ dvar zeta _ _ _ _ E1 GR)); rewrite ty_dsubst_id.
  replace (ty_dsubst zeta (ty_subst (scons u tau) C))
    with (ty_subst (scons (tm_dsubst zeta u) (fun k => tm_dsubst zeta (tau k))) (ty_dsubst zeta C))
    by (rewrite ty_dsubst_subst; apply ty_subst_ext; intros [| k]; reflexivity).
  rewrite s1line_eq; apply cteq_line_dvar; [exact E1 | exact GR |].
  assert (Es : cereg (cenv_shift dvar env)) by apply cereg_shift, E1.
  assert (Gs : cereg (cenv_shift dvar R)) by apply cereg_shift, GR.
  pose proof (csv_trans _ _ _ _ _ HC (csv_sym _ _ _ _ HC)) as HCC.
  apply (proj2 (HCC zeta)); [apply s1line_sat, Hs | exact Es | exact Gs |].
  split.
  - pose proof (csub_per_shift _ _ _ _ _ _ dvar E1 GR (s1v_end_rest (dsubst dvar r'))) as B.
    refine (csub_per_ext _ _ _ _ _ _ _ _ _ Es Es Gs Gs (ceenv_refl _) (ceenv_refl _) _ B).
    intros n; unfold dcomp; rewrite dsubst_id; destruct n; reflexivity.
  - pose proof (fill_s1_end X wb wl R r r' a GR RX Rb Rl SX H dvar) as P; cbv zeta in P.
    assert (Q : dsubst (dcomp dvar dvar) r' = dsubst dvar r') by (rewrite dsubst_dcomp, dsubst_id; reflexivity).
    rewrite Q in P.
    assert (Qz : seq (dcomp (dscons (dsubst dvar r') (dcomp dvar dvar)) zeta) (dcomp dvar d))
      by (intros n; unfold dcomp; destruct (dsubst sigma (delta n)); cbn; reflexivity).
    apply (proj2 (cper_r_dsubst _ _ _ _ u zeta _ _ (dcomp dvar d) Es Gs (creg_eval _ _ _ Es) Qz)).
    apply (cper_r_eq _ _ _ _ (comp_shift dvar X)); [exact Es | apply creg_eval, Gs | | exact P].
    eapply comp_eq_trans; [apply comp_eq_shift, comp_eq_eval_shift, G | apply comp_eq_eval_shift, GR].
Qed.

(** * The composition at the motive at the scrutinee *)

(** Two computations related at the end of the line, such as the two
    evaluations of [s1ind_comt] that NbeS1indCom.v's [s1v_com]
    relates, are related at the motive at the scrutinee. *)
Theorem s1v_com_end c c' :
  cper (ty_subst1 (fill TS1 r a (papp (var 1) (dvar 0)) (var 0)) (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
    (ty_dsubst d (ty_subst (up tau) C))))) env (dscons (dsubst dvar r') dvar) c c' ->
  cper (ty_subst (scons u tau) C) R d c c'.
Proof. apply (proj1 (cper_teq _ _ _ _ _ _ _ _ s1v_end_teq)). Qed.

End End.

(** * At the stages along a trivial direction or on the cofibration *)

Section On.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C C' : ty).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C') (KC : ckanv phi (TS1 :: Gamma) C C').
Variables (u u' : tm) (wb wb' wl wl' : comp).
Hypotheses (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl) (Rl' : creg wl').
Variables (r r' : dim) (a a' : cof).

(** As in NbeS1indCom.v, with the scrutinees read from [u] and [u']
    at the stage [σ], and the motive at the scrutinee. *)
Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation R := (cenv_shift sigma rho).
Local Notation X := (comp_shift sigma (ceval u rho delta)).
Local Notation X' := (comp_shift sigma (ceval u' rho' delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1env X' wb' wl' (cenv_shift sigma rho')).
Local Notation A := (ty_subst (scons u tau) C).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation F := (fill TS1 r a tube (var 0)).
Local Notation T x z tau0 C0 :=
  (ty_subst (scons x (s1sub x z tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation V x z tau0 C0 := (tm_subst (s1sub x z tau0) (s1var (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation L C0 tau0 F0 := (ty_subst1 F0 (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
  (ty_dsubst (dcomp sigma delta) (ty_subst (up tau0) C0))))).

Hypotheses (PX : cper TS1 R d X X') (H : chcom X r r' a) (H' : chcom X' r r' a').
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

Let GR : cereg R. Proof. apply cereg_shift, G. Qed.
Let RX : creg X. Proof. apply creg_shift, creg_eval, G. Qed.
Let RX' : creg X'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let E1 : cereg env. Proof. apply cereg_cs1env; try assumption; apply cereg_shift, G. Qed.

(** At the later stage [t], the line's end is equal to the motive at
    the scrutinee, by [s1v_end_teq] shifted to [t]. *)
Lemma s1v_end_teq_at t :
  cteq (L C tau F) (cenv_shift t env) (dscons (dsubst (dcomp t dvar) r') (dcomp t dvar))
    A (cenv_shift t R) (dcomp t d).
Proof.
  pose proof (cteq_shift _ _ _ _ _ _ t E1 GR
    (s1v_end_teq phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' HC u u' wb wl Rb Rl r r' a PX H)) as P.
  refine (proj1 (cteq_ext_iff _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ E1) (cereg_shift _ _ E1)
    (cereg_shift _ _ GR) (cereg_shift _ _ GR) (ceenv_refl _) _ (ceenv_refl _) (fun n => eq_refl)) P).
  intros [| n]; cbn; [rewrite dsubst_dcomp | ]; reflexivity.
Qed.

(** At a later stage [t] along a trivial direction or where the
    cofibration holds, a computation related at the motive at the
    scrutinee to the other side's [s1ind] of the base, or of the tube
    at the target, is related to the evaluation of [s1ind_comt]
    shifted to [t]: the premise of NbeS1indGlue.v's [cper_s1ind_hcom]
    at those stages. *)
Theorem s1v_com_on t c0 :
  (Semantics.sat t a -> cper A (cenv_shift t R) (dcomp t d) c0
     (ceval (V tube zeta tau' C') (cenv_shift t env') (dscons (dsubst (dcomp t dvar) r') (dcomp t dvar)))) ->
  (dsubst t r = dsubst t r' -> cper A (cenv_shift t R) (dcomp t d) c0
     (ceval (V (var 0) d tau' C') (cenv_shift t env') (dcomp t dvar))) ->
  dsubst t r = dsubst t r' \/ Semantics.sat t a ->
  cper A (cenv_shift t R) (dcomp t d) c0
    (comp_shift t (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) C)) r r' a) env dvar)).
Proof.
  intros Hon Hd Ht.
  pose proof (s1v_end_teq_at t) as Te.
  assert (TA : cteq A (cenv_shift t R) (dcomp t d) A (cenv_shift t R) (dcomp t d))
    by exact (cteq_trans _ _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ Te) Te).
  destruct (s1v_com_at phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' HC KC X X' wb wb' wl wl'
    RX RX' Rb Rb' Rl Rl' r r' a a' (cper_s1_cs1 _ _ _ _ PX) H H' HB HT HTB t) as (_ & P1 & P2); cbv zeta in P1, P2.
  apply (cper_r_eq _ _ _ _ (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) C)) r r' a) (cenv_shift t env)
    (dcomp t dvar))); [apply cereg_shift, GR | apply creg_shift, creg_eval, E1 |
    apply comp_eq_sym, comp_eq_eval_shift, E1 |].
  destruct Ht as [Q | Ha].
  - apply (cper_trans _ _ _ _ _ _ _ _ _ TA (Hd Q)); apply (cper_sym _ _ _ _ _ _ _ _ TA).
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ Te)), P2, Q.
  - apply (cper_trans _ _ _ _ _ _ _ _ _ TA (Hon Ha)); apply (cper_sym _ _ _ _ _ _ _ _ TA).
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ Te)), P1, Ha.
Qed.

End On.
