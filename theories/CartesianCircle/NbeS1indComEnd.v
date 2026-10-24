(** C3's composition [s1ind_comt] (S1indReadings.v) at a stage where
    both scrutinees, read from terms, are stuck compositions in the
    circle, related at the motive at the scrutinee: NbeS1indCom.v's
    [s1v_com] relates the two at the end of the line, and the line
    there is equal to the motive at the scrutinee by the motive's
    [csv], the filler at the target related to the scrutinee by
    NbeFillS1End.v's [fill_s1_end] and the rest of the line's
    substitution read past the four entries of [cs1env] on one side
    only ([s1v_end_rest]).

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
    CartesianCircle.NbeValidSubst, CartesianCircle.SubstLaws,
    CartesianCircle.SyntaxLaws, CartesianCircle.ContextLaws,
    CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeS1indCom.
From Loquat.CartesianCircle Require Import S1indReadings NbeFillS1End NbeSemMotive NbeS1Order NbeS1Laws
  NbeKanFill NbeLineInstance NbeSemPath NbeSemEquiv NbeValidSubst SubstLaws SyntaxLaws ContextLaws.

Section End.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C C' : ty).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C') (KC : ckanv phi (TS1 :: Gamma) C C').
Variables (u u' : tm) (wb wb' wl wl' : comp).
Hypotheses (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl) (Rl' : creg wl').

(** The scrutinee's stage, the line's dimensions, the scrutinees read
    from [u] and [u'] at the stage [σ], and the environments of
    [s1ind_comt]. *)
Local Notation d := (dcomp sigma delta).
Local Notation zeta := (dcomp dshift (dcomp sigma delta)).
Local Notation R := (cenv_shift sigma rho).
Local Notation X := (comp_shift sigma (ceval u rho delta)).
Local Notation X' := (comp_shift sigma (ceval u' rho' delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation env' := (cs1env X' wb' wl' (cenv_shift sigma rho')).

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

Variables (r r' : dim) (a a' : cof).
Hypotheses (PX : cper TS1 R d X X') (H : chcom X r r' a) (H' : chcom X' r r' a').

Let RX' : creg X'. Proof. apply creg_shift, creg_eval, G'. Qed.
Let E1 : cereg env. Proof. apply cereg_cs1env; try assumption; apply cereg_shift, G. Qed.

Let SX s : cs1 (comp_shift s X) (comp_shift s X).
Proof. destruct PX as (_ & _ & P); exact (cs1_trans _ _ _ (P s) (cs1_sym _ _ (P s))). Qed.

Let S1 : cs1 X X'.
Proof.
  destruct PX as (_ & _ & P).
  exact (cs1_comp_eq _ _ _ _ (comp_eq_shift_id _ RX) (comp_eq_shift_id _ RX') (P dvar)).
Qed.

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

Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation T x z tau0 C0 :=
  (ty_subst (scons x (s1sub x z tau0)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation V x z tau0 C0 := (tm_subst (s1sub x z tau0) (s1var (ty_dsubst z C0)))
  (z in scope function_scope).

(** The premises of NbeS1indCom.v's [s1v_com]: the instances of
    [s1var] related at the base, along the tube where the cofibration
    holds, and the tube at the source against the base. *)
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

(** The two evaluations of [s1ind_comt] related at the motive at the
    scrutinee. *)
Theorem s1v_com_end :
  cper (ty_subst (scons u tau) C) R d
    (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) C)) r r' a) env dvar)
    (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau') C')) r r' a') env' dvar).
Proof.
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ s1v_end_teq)).
  exact (s1v_com phi Gamma delta sigma tau tau' rho rho' Hs G G' E C C' HC KC X X' wb wb' wl wl'
    RX RX' Rb Rb' Rl Rl' r r' a a' S1 H H' HB HT HTB).
Qed.

End End.
