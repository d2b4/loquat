(** The context of C3's [s1ind] of a variable (NbeS1indVar.v's
    [s1var]) and its premises there, at one level of dimensions: the
    circle, the branch at [loop] as a path from the branch at [base] to
    itself over the motive at [loop] at the bound dimension, and the
    branch at [base] at the motive's instance at [base] ([s1vctx]).
    From a semantic motive, at its level and one dimension later, the
    context is semantic, the motive weakened past its three entries is
    a semantic motive there, and the scrutinee and the branch at
    [base] are semantic. From a motive valid at every substitution of
    dimensions, the branch at [loop], read one dimension later, is
    semantic by these lemmas at the shifted level, its endpoints are
    the branch at [base], and the weakened motive is valid at every
    substitution of dimensions too. Substitutions related in the
    context at one motive are related in that at an equal motive
    ([csub_per_s1vctx]).

    Source: Written here, for the premises of C3's NbeSemS1indStage.v,
    NbeSemS1indLoop.v and NbeSemS1indNe.v at the instances of
    NbeS1indVar.v, with the rules [T_s1ind] and [E_loop] of C3's
    Typing.v, after Sterling and Angiuli, arXiv 2101.11479v2, Fig. 2
    (p. 4).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeS1indVar, CartesianCircle.NbeSemMotive,
    CartesianCircle.NbeSemS1, CartesianCircle.NbeSemPath,
    CartesianCircle.NbeSemVar, CartesianCircle.NbeValidSubst,
    CartesianCircle.NbeKanValidDsubst, CartesianCircle.NbeSemEquiv,
    CartesianCircle.SubstLaws, CartesianCircle.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export NbeS1indVar.
From Loquat.CartesianCircle Require Import NbeSemMotive NbeSemS1 NbeSemPath NbeSemVar NbeValidSubst
  NbeKanValidDsubst NbeSemEquiv SubstLaws ContextLaws.

(** * The context *)

(** The motive at [base]; the motive at [loop] at the bound dimension,
    past the branch at [base]; and the context of [s1var]. *)
Definition s1vbase (C : ty) : ty := ty_subst1 tbase C.
Definition s1vline (C : ty) : ty := ty_subst1 (tloop (dvar 0)) (ty_dshift (ty_ren (up_ren S) C)).
Definition s1vctx (C : ty) (Gamma : list ty) : list ty :=
  TS1 :: TPath (s1vline C) (var 0) (var 0) :: s1vbase C :: Gamma.

(** The line is the motive under the substitution of [loop] at the
    bound dimension, past the branch at [base]. *)
Lemma s1vline_subst C :
  s1vline C = ty_subst (scons (tloop (dvar 0)) (fun k => var (S k))) (ty_dshift C).
Proof.
  unfold s1vline, ty_subst1, ty_dshift; rewrite ty_dsubst_ren, ty_subst_ren.
  apply ty_subst_ext; intros [| k]; reflexivity.
Qed.

(** The line at an endpoint. *)
Lemma s1vline_end e C : ty_dsubst1 e (s1vline C) = ty_subst1 (tloop e) (ty_ren (up_ren S) C).
Proof.
  unfold s1vline, ty_dsubst1; rewrite ty_dsubst_subst1; unfold ty_dshift; rewrite ty_dsubst_comp.
  cbn [tm_dsubst dsubst]; f_equal.
  rewrite <- (ty_dsubst_id (ty_ren (up_ren S) C)) at 2; apply ty_dsubst_ext; intros n; reflexivity.
Qed.

Lemma s1vbase_dsubst zeta C : ty_dsubst zeta (s1vbase C) = s1vbase (ty_dsubst zeta C).
Proof. unfold s1vbase; rewrite ty_dsubst_subst1; reflexivity. Qed.

Lemma s1vline_dsubst zeta C : ty_dsubst (dup zeta) (s1vline C) = s1vline (ty_dsubst zeta C).
Proof.
  unfold s1vline, ty_dshift; rewrite ty_dsubst_subst1, !ty_dsubst_comp, ty_dsubst_ren.
  cbn [tm_dsubst dsubst]; do 2 f_equal; rewrite ty_dsubst_ren, ty_dsubst_comp; reflexivity.
Qed.

(** The context under a substitution of dimensions. *)
Lemma s1vctx_dsubst zeta C Gamma :
  dctx zeta (s1vctx C Gamma) = s1vctx (ty_dsubst zeta C) (dctx zeta Gamma).
Proof.
  unfold s1vctx; cbn [dctx map ty_dsubst tm_dsubst]; fold (dctx zeta Gamma).
  rewrite s1vline_dsubst, s1vbase_dsubst; reflexivity.
Qed.

(** * Its premises *)

Lemma s1v_base_eq phi Gamma C C' : csem_ty_eq phi (TS1 :: Gamma) C C' ->
  csem_ty_eq phi Gamma (s1vbase C) (s1vbase C').
Proof.
  intros HC; apply (csem_ty_subst1_eq _ _ _ _ _ _ _ HC), csem_base.
  destruct HC as (H & _); intros delta Hs; exact (proj1 (H delta Hs)).
Qed.

Section Ctx.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty).
Hypotheses (HC : csem_ty_eq phi (TS1 :: Gamma) C C').

Hypotheses (HCd : csem_ty_eq (cshift_ctx phi) (TS1 :: dshift_ctx Gamma) (ty_dshift C) (ty_dshift C')).

Lemma s1v_line_eq : csem_ty_eq (cshift_ctx phi) (dshift_ctx (s1vbase C :: Gamma)) (s1vline C) (s1vline C').
Proof.
  rewrite !s1vline_subst; pose proof (s1v_base_eq _ _ _ _ HCd) as HB.
  cbn [dshift_ctx map]; fold (dshift_ctx Gamma); unfold ty_dshift at 1 2; rewrite s1vbase_dsubst.
  fold (ty_dshift C); apply (csem_ty_subst _ _ _ (TS1 :: dshift_ctx Gamma)); [| exact HCd].
  apply csem_subst_cons; [apply csem_subst_wk, (csem_ty_wf_l _ _ _ _ HB) |].
  cbn [ty_subst]; apply csem_loop_r.
  apply csem_ctx_cons; [exact (proj1 HB) | exact (csem_ty_wf_l _ _ _ _ HB)].
Qed.

Let HB0 : csem_wf_ty phi Gamma (s1vbase C).
Proof. exact (csem_ty_wf_l _ _ _ _ (s1v_base_eq _ _ _ _ HC)). Qed.

Let HG1 : csem_ctx phi (s1vbase C :: Gamma).
Proof. apply csem_ctx_cons; [exact (proj1 HB0) | exact HB0]. Qed.

(** The branch at [base] at each endpoint of the line, by [E_loop]. *)
Lemma s1v_end e : e = d0 \/ e = d1 ->
  csem_tm_eq phi (s1vbase C :: Gamma) (var 0) (var 0) (ty_dsubst1 e (s1vline C)).
Proof.
  intros He; apply (csem_tm_conv _ _ _ _ (ty_ren S (s1vbase C))); [apply csem_var; [exact HG1 | constructor] |].
  rewrite s1vline_end; unfold s1vbase; rewrite ty_ren_subst1; cbn [tm_ren].
  assert (HCw : csem_wf_ty phi (TS1 :: s1vbase C :: Gamma) (ty_ren (up_ren S) C)).
  { rewrite <- ty_subst_var_ren, <- (ty_subst_ext C (up (fun k => var (S k)))) by (intros [| k]; reflexivity).
    apply (csem_ty_subst _ _ _ (TS1 :: Gamma)); [| exact (csem_ty_wf_l _ _ _ _ HC)].
    apply (csem_subst_up _ _ _ _ TS1); [apply csem_subst_wk, HB0 | apply csem_s1, HG1]. }
  apply (csem_ty_subst1_eq _ _ _ _ _ _ _ HCw), csem_tm_sym, csem_loop_end; [exact HG1 |].
  destruct He as [-> | ->]; [apply Entailment.E_or_l, Entailment.E_refl | apply Entailment.E_or_r, Entailment.E_refl].
Qed.

Lemma s1v_ctx : csem_ctx phi (s1vctx C Gamma).
Proof.
  pose proof (csem_ty_wf_l _ _ _ _ s1v_line_eq) as HL.
  assert (HP : csem_wf_ty phi (s1vbase C :: Gamma) (TPath (s1vline C) (var 0) (var 0)))
    by (apply csem_ty_path; [exact HL | apply s1v_end; left | apply s1v_end; right]; reflexivity).
  apply csem_ctx_cons; [apply csem_ctx_cons; [exact HG1 | exact HP] |].
  apply csem_s1, csem_ctx_cons; [exact HG1 | exact HP].
Qed.

(** The weakening past the three entries. *)
Lemma csem_subst_wk3 : csem_subst phi (s1vctx C Gamma) (fun k => var (3 + k)) Gamma.
Proof.
  split; [exact s1v_ctx |]; intros delta tau rho tau' rho' _ _ _ (((E & _) & _) & _); exact E.
Qed.

(** The premises of the rule of [s1ind] for [s1var]: the motive, the
    scrutinee and the branch at [base]. *)
Lemma s1v_motive : csem_ty_eq phi (TS1 :: s1vctx C Gamma)
  (ty_ren (up_ren (fun k => 3 + k)) C) (ty_ren (up_ren (fun k => 3 + k)) C').
Proof.
  assert (Ew : forall X, ty_ren (up_ren (fun k => 3 + k)) X = ty_subst (up (fun k => var (3 + k))) X)
    by (intros X; rewrite <- ty_subst_var_ren; apply ty_subst_ext; intros [| k]; reflexivity).
  rewrite !Ew; apply (csem_ty_subst _ _ _ (TS1 :: Gamma)); [| exact HC].
  apply (csem_subst_up _ _ _ _ TS1); [exact csem_subst_wk3 | apply csem_s1, s1v_ctx].
Qed.

Lemma s1v_scrut : csem_tm_eq phi (s1vctx C Gamma) (var 0) (var 0) TS1.
Proof. exact (csem_var _ _ _ _ s1v_ctx (in_here _ _)). Qed.

Lemma s1v_branch_base :
  csem_tm_eq phi (s1vctx C Gamma) (var 2) (var 2) (ty_subst1 tbase (ty_ren (up_ren (fun k => 3 + k)) C)).
Proof.
  replace (ty_subst1 tbase (ty_ren (up_ren (fun k => 3 + k)) C))
    with (ty_ren S (ty_ren S (ty_ren S (s1vbase C)))).
  - apply (csem_var _ _ _ _ s1v_ctx); repeat constructor.
  - unfold s1vbase; rewrite !ty_ren_comp, ty_ren_subst1; reflexivity.
Qed.

End Ctx.

(** * The branch at [loop] *)

Section Loop.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty).
Hypotheses (HK : csv phi (TS1 :: Gamma) C C').

Let HC : csem_ty_eq phi (TS1 :: Gamma) C C'.
Proof. exact (csv_id _ _ _ _ HK). Qed.

Let HCd : csem_ty_eq (cshift_ctx phi) (TS1 :: dshift_ctx Gamma) (ty_dshift C) (ty_dshift C').
Proof. exact (csv_dshift _ _ _ _ HK). Qed.

Let HCd2 : csem_ty_eq (cshift_ctx (cshift_ctx phi)) (TS1 :: dshift_ctx (dshift_ctx Gamma))
  (ty_dshift (ty_dshift C)) (ty_dshift (ty_dshift C')).
Proof. exact (csv_dshift _ _ _ _ (csv_dsubst dshift _ _ _ _ HK)). Qed.

(** The branch at [loop], the path read at the bound dimension, in the
    context shifted past it. *)
Lemma s1v_loop :
  csem_tm_eq (cshift_ctx phi) (dshift_ctx (s1vctx C Gamma)) (papp (var 1) (dvar 0)) (papp (var 1) (dvar 0))
    (ty_subst1 (tloop (dvar 0)) (ty_dshift (ty_ren (up_ren (fun k => 3 + k)) C))).
Proof.
  pose proof (s1v_ctx _ _ _ _ HCd HCd2) as G.
  rewrite <- dctx_dshift, s1vctx_dsubst in *.
  pose proof (csem_var _ _ 1 _ G (in_there _ _ _ _ (in_here _ _))) as V; cbn [ty_ren tm_ren] in V.
  apply (csem_papp _ _ _ _ _ _ _ (dvar 0) (dvar 0)) in V; [| apply Entailment.E_refl].
  replace (ty_subst1 (tloop (dvar 0)) (ty_dshift (ty_ren (up_ren (fun k => 3 + k)) C)))
    with (ty_dsubst1 (dvar 0) (ty_ren S (ty_ren S (s1vline (ty_dshift C))))); [exact V |].
  rewrite <- !ty_ren_dsubst1, s1vline_end, !ty_ren_subst1, !ty_ren_comp.
  unfold ty_dshift; rewrite ty_dsubst_ren; cbn [tm_ren].
  f_equal; apply ty_ren_ext; intros [| n]; reflexivity.
Qed.

(** Its endpoints are the branch at [base], by [E_loop]. *)
Lemma s1v_loop_end b :
  csem_tm_eq phi (s1vctx C Gamma) (tm_dsubst1 (dend b) (papp (var 1) (dvar 0))) (var 2)
    (ty_subst1 tbase (ty_ren (up_ren (fun k => 3 + k)) C)).
Proof.
  pose proof (s1v_ctx _ _ _ _ HC HCd) as G.
  pose proof (csem_var _ _ 1 _ G (in_there _ _ _ _ (in_here _ _))) as V; cbn [ty_ren tm_ren] in V.
  apply (csem_papp_end b) in V; cbn [tm_dsubst1 tm_dsubst dsubst].
  replace (tend b (var 2) (var 2)) with (var 2) in V by (destruct b; reflexivity).
  refine (csem_tm_conv _ _ _ _ _ _ V _).
  rewrite <- !ty_ren_dsubst1, s1vline_end, !ty_ren_subst1, !ty_ren_comp; cbn [tm_ren].
  rewrite (ty_ren_ext _ (fun n => up_ren S (up_ren S (up_ren S n))) (up_ren (fun k => 3 + k)))
    by (intros [| n]; reflexivity).
  apply (csem_ty_subst1_eq _ _ TS1); [exact (csem_ty_wf_l _ _ _ _ (s1v_motive _ _ _ _ HC HCd)) |].
  apply csem_loop_end; [exact G |].
  destruct b; [apply Entailment.E_or_r, Entailment.E_refl | apply Entailment.E_or_l, Entailment.E_refl].
Qed.

(** The weakened motive, valid at every substitution of dimensions. *)
Lemma s1v_csv :
  csv phi (TS1 :: s1vctx C Gamma) (ty_ren (up_ren (fun k => 3 + k)) C) (ty_ren (up_ren (fun k => 3 + k)) C').
Proof.
  intros zeta; change (dctx zeta (TS1 :: s1vctx C Gamma)) with (TS1 :: dctx zeta (s1vctx C Gamma)).
  rewrite s1vctx_dsubst, !ty_dsubst_ren.
  exact (s1v_motive _ _ _ _ (HK zeta) (csv_dshift _ _ _ _ (csv_dsubst zeta _ _ _ _ HK))).
Qed.

End Loop.

(** The substitutions related in the context of [s1var] at one motive
    are related in that at an equal motive. *)
Lemma csub_per_s1vctx phi Gamma C C' delta tau rho tau' rho' : csv phi (TS1 :: Gamma) C C' ->
  Instances.sat delta phi -> cereg rho -> cereg rho' ->
  csub_per (s1vctx C Gamma) delta tau rho tau' rho' -> csub_per (s1vctx C' Gamma) delta tau rho tau' rho'.
Proof.
  intros HK Hs G G' (((Eg & Eb) & Ep) & E0).
  pose proof (csv_id _ _ _ _ HK) as HC. pose proof (csv_dshift _ _ _ _ HK) as HCd.
  pose proof (s1v_base_eq _ _ _ _ HC) as HB.
  pose proof (s1v_line_eq _ _ _ _ HCd) as HL.
  pose proof (csem_ty_path _ _ _ _ _ _ _ _ HL (s1v_end _ _ _ _ HC d0 (or_introl eq_refl))
    (s1v_end _ _ _ _ HC d1 (or_intror eq_refl))) as HP.
  pose proof (csub_per_refl_l _ _ _ _ _ _ (proj1 HB delta Hs) G G' Eg) as Egl.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ (proj2 HB delta _ rho _ rho Hs G G Egl)) Eb) as Eb'.
  pose proof (csub_per_refl_l (s1vbase C :: Gamma) _ _ _ _ _ (proj1 HP delta Hs) G G' (conj Eg Eb)) as Epl.
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ (proj2 HP delta _ rho _ rho Hs G G Epl)) Ep) as Ep'.
  exact (conj (conj (conj Eg Eb') Ep') E0).
Qed.
