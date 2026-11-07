(** The motive of the induction on [gs1] that glues C4's [s1ind] (GluingS1.v's [gs1],
    GluingSemantic.v's judgments), and its case at a normal form. The scrutinee is a term of
    [Δ] glued to a computation, not a term of [Γ], so the rule is read at the context extended
    by the scrutinee: its motive weakened under its binder ([gsem_ty_up_wk], by a glued
    substitution dropping its second entry, [genv_drop1]), its branches weakened, and the
    scrutinee the variable [0]. [s1ind_ih Δ u X] says that, under every glued substitution whose
    head is [u] glued to [X], the [s1ind] of [u] is glued to the evaluation of that [s1ind] of
    the variable; at a scrutinee reading a normal form that a clause of the circle holds it is
    GluingS1indNf.v's [gs1ind_nf] at that context ([s1ind_ih_nf]). Part (n4d7b3d1) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, after C3's GluingS1indHcomCase.v ([s1ind_ih], CartesianCircle), whose
    motive takes the branches as glued values; here they are the rule's, read through the
    extended substitution.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses Require Export GluingS1indNf.
From Loquat.CartesianUniverses Require Import GluingWeaken Presupposition.
Import ListNotations.

(** * The rule at the context extended by the scrutinee *)

(** A glued substitution at two circles drops its second entry. *)
Lemma genv_drop1 phi Gamma Delta tau rho delta : genv phi (TS1 :: TS1 :: Gamma) Delta tau rho delta ->
  genv phi (TS1 :: Gamma) Delta (scons (tau 0) (fun k => tau (S (S k)))) (ccons (rho 0) (fun k => rho (S (S k)))) delta.
Proof.
  intros Hg; pose proof Hg as (_ & HG & _ & Gr & _ & H).
  pose proof (genv_tail _ _ _ _ _ _ _ (genv_tail _ _ _ _ _ _ _ Hg)) as Ht; pose proof Ht as (_ & _ & _ & Gt & _).
  inversion HG as [| ? ? ? HG1 _]; subst; inversion HG1 as [| ? ? ? HG2 _]; subst.
  destruct (H 0 TS1 (in_here _ _)) as (Y & k & Gk); cbn in Y, Gk.
  assert (Q : cteq 0 TS1 rho delta TS1 (fun k => rho (S (S k))) delta)
    by (exists s1_rel; apply teq_s1; intros c c'; reflexivity).
  pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gt Q) (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg)) as P.
  exact (genv_cons _ _ _ _ _ _ _ _ _ _ Ht (W_s1 _ _ HG2) P Y (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gt Q P Gk)).
Qed.

(** The motive weakened under its binder. *)
Theorem gsem_ty_up_wk phi Gamma C : wf_ty phi (TS1 :: Gamma) C -> gsem_ty phi (TS1 :: Gamma) C ->
  gsem_ty phi (TS1 :: TS1 :: Gamma) (ty_ren (up_ren S) C).
Proof.
  intros WC (la & IC).
  destruct (genv_cteq_lvl _ _ _ _ (TE_refl _ _ _ WC)) as (k & Hk).
  exists (max la k); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  pose proof (genv_drop1 _ _ _ _ _ _ Hg) as Ht; pose proof Ht as (_ & _ & _ & Gt & _).
  assert (Gu : cereg (fun k => rho (up_ren S k))) by (intros n; apply Gr).
  assert (Eu : ceenv (ccons (rho 0) (fun k => rho (S (S k)))) (fun k => rho (up_ren S k)))
    by (intros [| n]; apply comp_eq_refl).
  rewrite ty_dsubst_ren, ty_subst_ren.
  rewrite (ty_subst_ext _ _ (scons (tau 0) (fun k => tau (S (S k))))) by (intros [| n]; reflexivity).
  refine (gty_model _ _ _ _ _ _ _ _ _ _ Gt Gr (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gt Gr) _) (IC _ _ _ _ Ht)).
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gt Gt Gt Gu (ceenv_refl _) (seq_refl _) Eu (seq_refl _) (Hk _ _ _ _ Ht)).
Qed.

(** The motive weakened under its binder, at a weakened term. *)
Lemma ty_subst1_up_wk u C : ty_subst1 (tm_ren S u) (ty_ren (up_ren S) C) = ty_ren S (ty_subst1 u C).
Proof.
  unfold ty_subst1; rewrite ty_subst_ren, ty_ren_subst; apply ty_subst_ext; intros [| n]; reflexivity.
Qed.

Section Ih.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (b l : tm).
Hypotheses (HC : wf_ty phi (TS1 :: Gamma) C) (Tb : has_ty phi Gamma b (ty_subst1 tbase C))
  (Tl : has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
  (Tl0 : tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C))
  (Tl1 : tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C))
  (IC : gsem_ty phi (TS1 :: Gamma) C) (Ib : gsem_tm phi Gamma b (ty_subst1 tbase C))
  (Il : gsem_tm (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C))).

Local Notation C1 := (ty_ren (up_ren S) C).
Local Notation b1 := (tm_ren S b).
Local Notation l1 := (tm_ren S l).

(** * The motive *)

(** Under every glued substitution whose head is [u] glued to [X], the [s1ind] of [u] is
    glued, at every closure of the motive at [X], to the evaluation of the [s1ind] of the
    variable at the extended context. *)
Definition s1ind_ih (Delta : list ty) (u : tm) (X : comp) : Prop :=
  forall tau rho delta, genv phi (TS1 :: Gamma) Delta (scons u tau) (ccons X rho) delta ->
  forall L P E, glu L C (ccons X rho) delta P E ->
  E Delta (ty_subst1 u (ty_subst (up tau) (ty_dsubst delta C)))
    (s1ind (ty_subst (up tau) (ty_dsubst delta C)) (tm_subst tau (tm_dsubst delta b))
      (tm_subst (dlift tau) (tm_dsubst (dup delta) l)) u)
    (ceval (s1ind C1 b1 l1 (var 0)) (ccons X rho) delta).

(** * Its case at a normal form *)

Theorem s1ind_ih_nf Delta u X t : crnf X t -> gs1_head t -> nf_of Delta TS1 u t -> s1ind_ih Delta u X.
Proof.
  intros Ht Hh Nu tau rho delta Hg L P E D.
  pose proof (has_ty_wf_ctx _ _ _ _ Tb) as HG.
  pose proof (has_ty_wf_ctx _ _ _ _ Tl) as HG'.
  pose proof (wf_ctx_cons_s1 _ _ HG) as HG1.
  pose proof (wf_ctx_cons_s1 _ _ HG') as HG1'.
  assert (HC1 : wf_ty phi (TS1 :: TS1 :: Gamma) C1)
    by exact (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ TS1 (ren_ok_shift _ TS1)) (wf_ctx_cons_s1 _ _ HG1) HC).
  pose proof (has_ty_ren _ _ _ _ _ _ (ren_ok_shift _ TS1) HG1 Tb) as Tb1.
  pose proof (has_ty_ren _ _ _ _ _ _ (ren_ok_shift _ TS1) HG1' Tl) as Tl'.
  pose proof (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_shift _ TS1) HG1 Tl0) as Tl0'.
  pose proof (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_shift _ TS1) HG1 Tl1) as Tl1'.
  pose proof (gsem_tm_wk _ _ TS1 _ _ Tb Ib) as Ib1.
  pose proof (gsem_tm_wk _ _ TS1 _ _ Tl Il) as Il1.
  pose proof (gsem_ty_up_wk _ _ _ HC IC) as IC1.
  pose proof (gs1ind_nf phi (TS1 :: Gamma) C1 b1 l1 (var 0) HC1) as H.
  rewrite (ty_subst1_up_wk tbase C : ty_subst1 tbase C1 = _) in H.
  assert (E2 : ty_subst1 (tloop (dvar 0)) (ty_dshift C1) = ty_ren S (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
    by (unfold ty_dshift; rewrite ty_dsubst_ren; exact (ty_subst1_up_wk (tloop (dvar 0)) _)).
  assert (E3 : forall r, tm_dsubst1 r l1 = tm_ren S (tm_dsubst1 r l)) by (intros r; unfold tm_dsubst1; apply tm_dsubst_ren).
  rewrite E2, !E3 in H.
  (* The scrutinee, the variable [0], reads what [X] reads. *)
  assert (Hx : crnf (ceval (var 0) (ccons X rho) delta) t)
    by (destruct Ht as (m0 & Hm); exists (S m0); intros [| m] Hm'; [inversion Hm' | apply Hm; lia]).
  assert (D1 : glu L (ty_subst1 (var 0) C1) (ccons X rho) delta P E).
  { unfold ty_subst1; rewrite ty_subst_ren, (ty_subst_ext _ _ var), ty_subst_id by (intros [| n]; reflexivity).
    exact D. }
  pose proof (H Tb1 Tl' Tl0' Tl1' (T_var _ _ _ _ HG1 (in_here _ _)) IC1 Ib1 Il1 (gsem_var _ _ _ _ (in_here _ _))
    _ _ _ _ Hg t L P E Hx Hh Nu D1) as R.
  assert (EC : ty_subst (up (scons u tau)) (ty_dsubst delta C1) = ty_subst (up tau) (ty_dsubst delta C))
    by (rewrite ty_dsubst_ren, ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity).
  rewrite EC, !tm_dsubst_ren, !tm_subst_ren in R.
  exact R.
Qed.

End Ih.

(** * Examples *)

(** The motive holds at [base], with the circle as motive and [base] as both branches. *)
Example s1ind_ih_base : s1ind_ih [] [] TS1 tbase tbase [] tbase (fun _ _ => RNf tbase).
Proof.
  pose proof (C_nil []) as Hc.
  assert (HC : wf_ty [] [TS1] TS1) by (apply W_s1; constructor; [exact Hc | apply W_s1, Hc]).
  assert (Tb : has_ty [] [] tbase TS1) by (apply T_base, Hc).
  assert (El : tm_eq [] [] tbase tbase TS1) by exact (Typing.E_refl _ _ _ _ Tb).
  exact (s1ind_ih_nf [] [] TS1 tbase tbase HC Tb Tb El El (gsem_W_s1 _ _) (gsem_T_base _ _) (gsem_T_base _ _)
    [] tbase _ tbase (ex_intro _ 0 (fun _ _ => eq_refl)) I (nf_base _ _ El)).
Qed.
