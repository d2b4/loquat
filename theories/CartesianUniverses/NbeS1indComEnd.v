(** C4's composition [s1ind_comt] (NbeHcomS1ind.v) at a stage where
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
    related to any computation related at the line's end there to the
    same instances, as NbeS1indCom.v's [s1v_com_at] relates the
    evaluation shifted there ([s1v_com_on]).

    Source: Written here, following C3's NbeS1indComEnd.v
    (CartesianCircle), unchanged but for C4's levels and its shift of
    related substitutions, which asks the context valid (part
    (n3d8d4b4b) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indCom, CartesianUniverses.NbeFillS1End,
    CartesianUniverses.NbeSemMotive, CartesianUniverses.NbeS1Laws,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeLineInstance,
    CartesianUniverses.NbeSemEquiv, CartesianUniverses.NbeSemJudg,
    CartesianUniverses.NbeHeadAt, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeSubst, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeCsemSubst, CartesianUniverses.NbeSbS1,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeSemS1, CartesianUniverses.NbeKanS1Read,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeNeApp,
    CartesianUniverses.SubstLaws, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.ContextLaws, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeS1indCom.
From Loquat.CartesianUniverses Require Import NbeFillS1End NbeSemMotive NbeS1Laws NbeKanFill NbeLineInstance NbeSemEquiv
  NbeSemJudg NbeHeadAt NbeSemDsubst NbeSubst NbeSubstWk NbeCsemSubst NbeSbS1 NbeRegular NbeCtx NbeSemS1 NbeKanS1Read
  NbeShiftLaws NbeNeApp SubstLaws SyntaxLaws ContextLaws.

Section End.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (HG : csem_ctx phi Gamma) (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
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
  assert (Q : csctx Gamma delta) by exact (csem_ctx_csctx _ _ _ HG Hs).
  pose proof (csem_shift phi _ _ _ _ _ _ sigma HG Hs G G (csub_per_refl_l _ _ _ _ _ _ Q G G' E)) as B1.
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

Let SX s : s1per (comp_shift s X) (comp_shift s X).
Proof.
  destruct (proj1 (cper_s1_iff _ _ _ _ (cereg_shift _ _ G)) PX) as (_ & _ & P).
  exact (s1per_trans _ _ _ (P s) (s1per_sym _ _ (P s))).
Qed.

(** At its end, the line is equal to the motive at the scrutinee. *)
Lemma s1v_end_teq : exists l,
  cteq l (ty_subst1 (fill TS1 r a (papp (var 1) (dvar 0)) (var 0)) (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
    (ty_dsubst d (ty_subst (up tau) C))))) env (dscons (dsubst dvar r') dvar)
    (ty_subst (scons u tau) C) R d.
Proof.
  assert (Q1 : seq (dcomp (dscons (dsubst dvar r') dvar) dvar) (dscons (dsubst dvar r') dvar))
    by (intros n; reflexivity).
  assert (Q2 : seq (dcomp (dscons (dsubst dvar r') dvar) zeta) d)
    by (intros n; unfold dcomp; destruct (dsubst sigma (delta n)); reflexivity).
  pose proof (csv_trans _ _ _ _ _ HC (csv_sym _ _ _ _ HC)) as HCC.
  destruct (HCC zeta) as (_ & l & Kl); exists l.
  apply (cteq_eenv l _ _ _ _ _ _ _ _ _ _ E1 GR E1 GR (ceenv_refl _) Q1 (ceenv_refl _) Q2).
  apply (proj1 (cteq_ty_dsubst l _ _ dvar zeta _ _ _ _ E1 GR)); rewrite ty_dsubst_id.
  replace (ty_dsubst zeta (ty_subst (scons u tau) C))
    with (ty_subst (scons (tm_dsubst zeta u) (fun k => tm_dsubst zeta (tau k))) (ty_dsubst zeta C))
    by (rewrite ty_dsubst_subst; apply ty_subst_ext; intros [| k]; reflexivity).
  rewrite s1line_eq; apply cteq_line_dvar; [exact E1 | exact GR |].
  assert (Es : cereg (cenv_shift dvar env)) by apply cereg_shift, E1.
  assert (Gs : cereg (cenv_shift dvar R)) by apply cereg_shift, GR.
  apply Kl; [apply s1line_sat, Hs | exact Es | exact Gs |].
  split.
  - refine (csub_per_ext _ _ _ _ _ _ _ _ _ E1 Es GR Gs (ceenv_sym _ _ (ceenv_shift_dvar _ E1))
      (ceenv_sym _ _ (ceenv_shift_dvar _ GR)) _ (s1v_end_rest (dsubst dvar r'))).
    intros [| n]; unfold dcomp; cbn; reflexivity.
  - pose proof (fill_s1_end X wb wl R r r' a GR RX Rb Rl SX H dvar) as P; cbv zeta in P.
    assert (Q : dsubst (dcomp dvar dvar) r' = dsubst dvar r') by (rewrite dsubst_dcomp, dsubst_id; reflexivity).
    rewrite Q in P.
    assert (Qz : seq (dcomp (dscons (dsubst dvar r') (dcomp dvar dvar)) zeta) (dcomp dvar d))
      by (intros n; unfold dcomp; destruct (dsubst sigma (delta n)); cbn; reflexivity).
    apply (proj2 (cper_r_dsubst _ _ _ _ u zeta _ _ (dcomp dvar d) Es Gs (creg_eval _ _ _ Es) Qz)).
    apply (cper_r_eq _ _ _ _ (comp_shift dvar X)); [exact Es | apply creg_eval, Gs | | exact P].
    eapply comp_eq_trans; [apply comp_eq_shift, comp_eq_shift_eval, G | apply comp_eq_shift_eval, GR].
Qed.

(** * The composition at the motive at the scrutinee *)

(** Two computations related at the end of the line, such as the two
    evaluations of [s1ind_comt] that NbeS1indCom.v's [s1v_com]
    relates, are related at the motive at the scrutinee. *)
Theorem s1v_com_end c c' :
  cper (ty_subst1 (fill TS1 r a (papp (var 1) (dvar 0)) (var 0)) (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
    (ty_dsubst d (ty_subst (up tau) C))))) env (dscons (dsubst dvar r') dvar) c c' ->
  cper (ty_subst (scons u tau) C) R d c c'.
Proof. destruct s1v_end_teq as (l & Q); apply (proj1 (cper_teq l _ _ _ _ _ _ _ _ E1 GR Q)). Qed.

End End.

(** * At the stages along a trivial direction or on the cofibration *)

Section On.

Variables (phi : list cof) (Gamma : list ty) (delta sigma : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (HG : csem_ctx phi Gamma) (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').
Variables (C C' : ty).
Hypotheses (HC : csv phi (TS1 :: Gamma) C C').
Variables (u u' : tm) (wb wb' wl wl' : comp).
Hypotheses (Rb : creg wb) (Rl : creg wl).
Variables (r r' : dim) (a : cof).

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
Local Notation V x z tau0 C0 := (tm_subst (s1sub x z tau0) (s1var (ty_dsubst z C0)))
  (z in scope function_scope).
Local Notation L C0 tau0 F0 := (ty_subst1 F0 (ty_dshift (ty_ren (up_ren (fun k => 4 + k))
  (ty_dsubst (dcomp sigma delta) (ty_subst (up tau0) C0))))).

Hypotheses (PX : cper TS1 R d X X') (H : chcom X r r' a).

Let GR : cereg R. Proof. apply cereg_shift, G. Qed.
Let RX : creg X. Proof. apply creg_shift, creg_eval, G. Qed.
Let E1 : cereg env. Proof. apply cereg_cs1env; try assumption; apply cereg_shift, G. Qed.

(** At the later stage [t], the line's end is equal to the motive at
    the scrutinee, by [s1v_end_teq] shifted to [t]. *)
Lemma s1v_end_teq_at t : exists l,
  cteq l (L C tau F) (cenv_shift t env) (dscons (dsubst (dcomp t dvar) r') (dcomp t dvar))
    A (cenv_shift t R) (dcomp t d).
Proof.
  destruct (s1v_end_teq phi Gamma delta sigma tau tau' rho rho' HG Hs G G' E C C' HC u u' wb wl Rb Rl r r' a PX H)
    as (l & P0); exists l.
  destruct P0 as (R0 & D0); destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D0 E1 GR t) as (R1 & D1 & _).
  assert (P := ex_intro _ R1 D1 : cteq l _ _ _ _ _ _).
  refine (cteq_eenv l _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ E1) (cereg_shift _ _ GR) (cereg_shift _ _ E1)
    (cereg_shift _ _ GR) (ceenv_refl _) _ (ceenv_refl _) (fun n => eq_refl) P).
  intros [| n]; cbn; [rewrite dsubst_dcomp | ]; reflexivity.
Qed.

(** At a later stage [t] along a trivial direction or where the
    cofibration holds, a computation related at the motive at the
    scrutinee to the other side's [s1ind] of the base, or of the tube
    at the target, is related to any computation [D0] related there at
    the line's end, as NbeS1indCom.v's [s1v_com_at] relates the
    evaluation of [s1ind_comt] under the environment shifted to [t]:
    the premise of NbeS1indGlue.v's [cper_s1ind_hcom] at those
    stages. *)
Theorem s1v_com_on t c0 D0 :
  let e := dscons (dsubst (dcomp t dvar) r') (dcomp t dvar) in
  (Semantics.sat (dcomp t dvar) a ->
     cper (L C tau F) (cenv_shift t env) e D0 (ceval (V tube zeta tau' C') (cenv_shift t env') e)) ->
  (dsubst (dcomp t dvar) r = dsubst (dcomp t dvar) r' ->
     cper (L C tau F) (cenv_shift t env) e D0 (ceval (V (var 0) d tau' C') (cenv_shift t env') (dcomp t dvar))) ->
  (Semantics.sat t a -> cper A (cenv_shift t R) (dcomp t d) c0
     (ceval (V tube zeta tau' C') (cenv_shift t env') (dscons (dsubst (dcomp t dvar) r') (dcomp t dvar)))) ->
  (dsubst t r = dsubst t r' -> cper A (cenv_shift t R) (dcomp t d) c0
     (ceval (V (var 0) d tau' C') (cenv_shift t env') (dcomp t dvar))) ->
  dsubst t r = dsubst t r' \/ Semantics.sat t a ->
  cper A (cenv_shift t R) (dcomp t d) c0 D0.
Proof.
  cbv zeta; intros P1 P2 Hon Hd Ht.
  destruct (s1v_end_teq_at t) as (l & Te).
  assert (Gt : cereg (cenv_shift t R)) by apply cereg_shift, GR.
  assert (Et : cereg (cenv_shift t env)) by apply cereg_shift, E1.
  destruct Ht as [Q | Ha].
  - apply (cper_trans _ _ _ _ _ _ Gt (Hd Q)); apply (cper_sym _ _ _ _ _ Gt).
    apply (proj1 (cper_teq l _ _ _ _ _ _ _ _ Et Gt Te)), P2, Q.
  - apply (cper_trans _ _ _ _ _ _ Gt (Hon Ha)); apply (cper_sym _ _ _ _ _ Gt).
    apply (proj1 (cper_teq l _ _ _ _ _ _ _ _ Et Gt Te)), P1, Ha.
Qed.

End On.
