(** C3's composition [s1ind_comt] (S1indReadings.v) at a later stage
    where a stuck scrutinee, related to itself, reads a stuck
    composition again: the evaluation of [s1ind_comt] under the
    scrutinee read there is related, at the motive at the scrutinee
    shifted there, to the shift of the evaluation at the scrutinee's
    own stage. The two sides are those of NbeS1indCom.v's [s1v_com] at
    the later stage, the other side given by the shifted tube, base and
    cofibration of the scrutinee, which NbeFillS1.v's [s1parts_stuck]
    relates to the composition read there.

    Source: Written here, for the composition that [s1ind] evaluates on
    a stuck composition (Typing.v's [s1ind_com], after Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 11, p. 21), from C3's
    NbeS1indCom.v, NbeS1indComEnd.v, NbeFillS1.v and NbeHcomS1ind.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indComEnd, CartesianCircle.S1indReadings,
    CartesianCircle.NbeFillS1, CartesianCircle.NbeSimS1,
    CartesianCircle.NbePerExt, CartesianCircle.NbeKanFill,
    CartesianCircle.NbePerShift, CartesianCircle.NbePerShiftGlue,
    CartesianCircle.NbeKanValid, CartesianCircle.NbeKanLineEq,
    CartesianCircle.SyntaxLaws, CartesianInterval.Instances,
    CartesianInterval.Semantics.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances Semantics.
From Loquat.CartesianCircle Require Export NbeS1indComEnd.
From Loquat.CartesianCircle Require Import S1indReadings NbeFillS1 NbeSimS1 NbePerExt NbeKanFill NbePerShift
  NbePerShiftGlue NbeKanValid NbeKanLineEq SyntaxLaws.

Section Stuck.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau : nat -> tm) (rho : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (E : csub_per Gamma delta tau rho tau rho).
Variables (C : ty).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C) (KC : ckanv phi (TS1 :: Gamma) C C).
Variables (u : tm) (wb wl : comp).
Hypotheses (Rb : creg wb) (Rl : creg wl).
Variables (r r' : dim) (a : cof).

(** As in NbeS1indComEnd.v, one side only: the scrutinee's stage, the
    scrutinee [X] at the stage [σ], the environment of [s1ind_comt],
    the motive at the scrutinee, and the evaluation [D] of
    [s1ind_comt] there. *)
Local Notation d := (dcomp sigma delta).
Local Notation R := (cenv_shift sigma rho).
Local Notation X := (comp_shift sigma (ceval u rho delta)).
Local Notation env := (cs1env X wb wl (cenv_shift sigma rho)).
Local Notation A := (ty_subst (scons u tau) C).
Local Notation D := (ceval (s1ind_comt (ty_dsubst d (ty_subst (up tau) C)) r r' a) env dvar).

Hypotheses (PX : cper TS1 R d X X) (H : chcom X r r' a).

(** A later stage [s] off a trivial direction and the cofibration,
    the branches [wbs] and [wls] read there, the stage's dimensions,
    the scrutinee [Xs] read there, the environment of [s1ind_comt]
    under it, and that under the shifted tube, base and branches of
    [X], with the instances of [s1var] and their types. *)
Variables (s : stage) (a1 : cof) (wbs wls : comp).
Hypotheses (Rbs : creg wbs) (Rls : creg wls) (Q : dsubst s r <> dsubst s r') (Ha : ~ Semantics.sat s a).

Local Notation ds := (dcomp (dcomp s sigma) delta).
Local Notation zs := (dcomp dshift (dcomp (dcomp s sigma) delta)).
Local Notation Xs := (comp_shift (dcomp s sigma) (ceval u rho delta)).
Local Notation envs := (cs1env Xs wbs wls (cenv_shift (dcomp s sigma) rho)).
Local Notation envs' := (cs1envp (comp_shift (dup s) (chtube X)) (comp_shift s (chbase X)) (comp_shift s wb)
  (comp_shift s wl) (cenv_shift (dcomp s sigma) rho)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation T x z C0 :=
  (ty_subst (scons x (s1sub x z tau)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation V x z C0 := (tm_subst (s1sub x z tau) (s1var (ty_dsubst z C0)))
  (z in scope function_scope).

(** At [s], [Xs] reads a stuck composition with the cofibration [a1],
    as [s1stuck] gives, and the instances of [s1var] under [envs] are
    related to those under [envs'], as NbeS1indCom.v's [s1v_com]
    asks. *)
Hypotheses (H1 : chcom Xs (dsubst s r) (dsubst s r') a1)
  (Ha1 : forall s', Semantics.sat s' a1 <-> Semantics.sat s' (csubst s a)).
Hypotheses
  (HB : cper (T (var 0) ds C) envs dvar (ceval (V (var 0) ds C) envs dvar) (ceval (V (var 0) ds C) envs' dvar))
  (HT : forall t y, Semantics.sat (dcomp t dvar) a1 ->
     cper (T tube zs C) (cenv_shift t envs) (dscons y (dcomp t dvar))
       (ceval (V tube zs C) (cenv_shift t envs) (dscons y (dcomp t dvar)))
       (ceval (V tube zs C) (cenv_shift t envs') (dscons y (dcomp t dvar))))
  (HTB : forall t, Semantics.sat (dcomp t dvar) a1 ->
     cper (T tube zs C) (cenv_shift t envs) (dscons (dsubst (dcomp t dvar) (dsubst s r)) (dcomp t dvar))
       (ceval (V tube zs C) (cenv_shift t envs) (dscons (dsubst (dcomp t dvar) (dsubst s r)) (dcomp t dvar)))
       (ceval (V (var 0) zs C) (cenv_shift t envs) (dscons (dsubst (dcomp t dvar) (dsubst s r)) (dcomp t dvar)))).

Let GR : cereg R. Proof. apply cereg_shift, G. Qed.
Let RX : creg X. Proof. apply creg_shift, creg_eval, G. Qed.
Let RXs : creg Xs. Proof. apply creg_shift, creg_eval, G. Qed.

(** The clauses of [cs1] between [Xs] and the shifted tube and base
    of [X], by NbeFillS1.v's [s1parts_stuck] moved along [csim]. *)
Lemma s1v_parts_stuck :
  s1parts Xs (dsubst s r) a1 (comp_shift (dup s) (chtube X)) (comp_shift s (chbase X)) (csubst s a).
Proof.
  destruct PX as (_ & _ & P).
  assert (Sx : csim (comp_shift s X) Xs) by (apply comp_eq_csim, comp_eq_shift_comp, creg_eval, G).
  assert (S0 : cs1 X X) by exact (cs1_sim_r _ _ (P dvar) _ _ (comp_eq_csim _ _ (comp_eq_shift_id _ RX))
    (comp_eq_csim _ _ (comp_eq_shift_id _ RX))).
  apply (s1parts_sim _ _ _ _ _ _ _ Sx).
  apply (s1parts_stuck _ r r' a s a1 RX S0 (P s) H Q Ha); [| exact Ha1].
  exact (proj2 (chcom_sim _ _ _ _ _ Sx) H1).
Qed.

(** * The stuck stages *)

(** The evaluation of [s1ind_comt] under [Xs] is related at the motive
    at the scrutinee, shifted to [s], to [D] shifted there: by
    [s1v_com] at the stage [s] after [σ] against the shifted parts of
    [X], [D] shifted to [s] being their evaluation
    (NbeHcomS1ind.v's [tm_dsubst_s1ind_comt] and
    [ceenv_shift_cs1envp]), and by NbeS1indComEnd.v's [s1v_com_end]
    there. The premise of NbeS1indGlue.v's [cper_s1ind_hcom] at the
    stuck stages. *)
Theorem s1v_com_stuck :
  cper A (cenv_shift s R) (dcomp s d)
    (ceval (s1ind_comt (ty_dsubst ds (ty_subst (up tau) C)) (dsubst s r) (dsubst s r') a1) envs dvar)
    (comp_shift s D).
Proof.
  pose proof (proj1 (creg_tube_base _ RX)) as Rt. pose proof (proj2 (creg_tube_base _ RX)) as Ru.
  pose proof (s1v_com phi Gamma delta (dcomp s sigma) tau tau rho rho Hs G G E C C HC KC Xs
    (comp_shift (dup s) (chtube X)) (comp_shift s (chbase X)) wbs (comp_shift s wb) wls (comp_shift s wl)
    RXs (creg_shift _ _ Rt) (creg_shift _ _ Ru) Rbs (creg_shift _ _ Rb) Rls (creg_shift _ _ Rl)
    (dsubst s r) (dsubst s r') a1 (csubst s a) s1v_parts_stuck HB HT HTB) as P1.
  assert (Gs : cereg (cenv_shift (dcomp s sigma) rho)) by apply cereg_shift, G.
  assert (Ex : comp_eq (comp_shift s X) Xs) by (apply comp_eq_shift_comp, creg_eval, G).
  assert (PXs : cper TS1 (cenv_shift (dcomp s sigma) rho) ds Xs Xs).
  { refine (cper_ext _ _ _ _ _ _ _ _ _ (cereg_shift _ _ GR) Gs (ceenv_shift_comp _ _ _ G) _ Ex Ex RXs RXs _);
      [intros n; symmetry; apply dcomp_assoc | apply cper_shift; [exact GR | exact PX]]. }
  pose proof (s1v_com_end phi Gamma delta (dcomp s sigma) tau tau rho rho Hs G G E C C HC u u wbs wls Rbs Rls
    (dsubst s r) (dsubst s r') a1 PXs H1 _ _ P1) as P2.
  assert (Eq : tm_dsubst s (s1ind_comt (ty_dsubst d (ty_subst (up tau) C)) r r' a) =
    s1ind_comt (ty_dsubst ds (ty_subst (up tau) C)) (dsubst s r) (dsubst s r') (csubst s a))
    by (rewrite tm_dsubst_s1ind_comt, ty_dsubst_comp; f_equal; apply ty_dsubst_ext; intros n; symmetry;
        apply dcomp_assoc).
  rewrite <- Eq in P2.
  assert (Es : cereg envs) by (apply cereg_cs1env; assumption).
  assert (Es' : cereg envs') by (apply cereg_cs1envp; try apply creg_shift; assumption).
  apply (proj1 (cper_r_dsubst _ _ _ _ _ s _ dvar (dcomp s dvar) Gs Es' (creg_eval _ _ _ Es) (dcomp_id_l _))) in P2.
  assert (E1 : cereg env) by (apply cereg_cs1env; assumption).
  assert (Hen : ceenv (cenv_shift s env) envs').
  { eapply ceenv_trans; [apply ceenv_shift_cs1envp, Rt |].
    unfold cs1envp; repeat apply ceenv_ccons; try apply comp_eq_refl; apply ceenv_shift_comp, G. }
  refine (cper_ext _ _ _ _ _ _ _ _ _ Gs (cereg_shift _ _ GR) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G))
    (dcomp_assoc _ _ _) (comp_eq_refl _) _ (creg_eval _ _ _ Es) (creg_shift _ _ (creg_eval _ _ _ E1)) P2).
  eapply comp_eq_trans; [apply comp_eq_eval; [apply ceenv_sym, Hen | intros n; reflexivity] |].
  apply comp_eq_sym, comp_eq_eval_shift, E1.
Qed.

End Stuck.
