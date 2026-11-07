(** The type judgment of C4's contractible types, homotopy fibers and types of
    equivalences (Equivalences.v), by the formation rules of Π, Σ and paths and
    the weakenings of GluingWeaken.v. A Glue type's clause holds its equivalence
    at [equiv T B], and a term's judgment names no instance type, so Glue's rules
    ask this judgment ([gsem_tm_inst]). Part (n4d6b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following the order of NbeSemEquiv.v, which states the
    same for the completeness model. Departure: a dimension's weakening needs no
    judgment at every substitution of dimensions, as a glued substitution reads
    its line at any stage.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingWeaken.
From Loquat.CartesianUniverses Require Import GluingPathRules GluingPiRules GluingPiSigma ContextLaws EquivTyping Equivalences IdentityEquivTyping
  Inversion Renaming SubstLaws SyntaxLaws.
Import ListNotations.

(** * Contractible types *)

(** The family of [contractible]. *)
Lemma gsem_contr_fam phi Gamma X : wf_ty phi Gamma X -> gsem_ty phi Gamma X ->
  gsem_ty phi (X :: Gamma) (TPi (ty_ren S X) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0))).
Proof.
  intros WX IX.
  pose proof (contractible_wf _ _ _ WX) as HC; unfold contractible in HC.
  destruct (wf_sigma_inv _ _ _ _ HC) as (_ & WF).
  destruct (wf_pi_inv _ _ _ _ WF) as (WX1 & WP).
  pose proof (wf_ty_weaken _ _ _ _ WX1 (wf_ty_wf_ctx _ _ _ WP)) as WX2.
  pose proof (gsem_ty_wk _ _ X _ WX IX) as IX1.
  pose proof (gsem_ty_wk _ _ (ty_ren S X) _ WX1 IX1) as IX2.
  refine (gsem_W_pi _ _ _ _ WF IX1 (gsem_W_path _ _ _ _ _ WP (gsem_ty_dshift _ _ _ WX2 IX2) _ _));
    rewrite ty_dsubst1_shift; apply gsem_var; [apply in_there, in_here | apply in_here].
Qed.

Theorem gsem_W_contractible phi Gamma X : wf_ty phi Gamma X -> gsem_ty phi Gamma X ->
  gsem_ty phi Gamma (contractible X).
Proof.
  intros WX IX.
  pose proof (contractible_wf _ _ _ WX) as HC; unfold contractible in HC |- *.
  exact (gsem_W_sigma _ _ _ _ HC IX (gsem_contr_fam _ _ _ WX IX)).
Qed.

(** * Homotopy fibers *)

(** The family of a fiber. *)
Lemma gsem_hfiber_fam phi Gamma T B f b : wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  gsem_ty phi Gamma B -> gsem_tm phi Gamma f (TPi T (ty_ren S B)) -> gsem_tm phi Gamma b B ->
  gsem_ty phi (T :: Gamma) (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S b)).
Proof.
  intros WT WB Tf Tb IB If Ib.
  pose proof (hfiber_wf _ _ _ _ _ _ WT WB Tf Tb) as HF; unfold hfiber in HF.
  destruct (wf_sigma_inv _ _ _ _ HF) as (_ & WP).
  pose proof (wf_ty_wf_ctx _ _ _ WP) as HG1.
  pose proof (wf_ty_weaken _ _ _ _ WB HG1) as WB1.
  pose proof (has_ty_weaken _ _ _ _ _ Tf HG1) as Tf'; cbn [ty_ren] in Tf'; rewrite ty_ren_up_shift in Tf'.
  pose proof (gsem_tm_wk _ _ T _ _ Tf If) as If'; cbn [ty_ren] in If'; rewrite ty_ren_up_shift in If'.
  assert (Tv : has_ty phi (T :: Gamma) (var 0) (ty_ren S T)) by exact (T_var _ _ _ _ HG1 (in_here _ _)).
  refine (gsem_W_path _ _ _ _ _ WP (gsem_ty_dshift _ _ _ WB1 (gsem_ty_wk _ _ T _ WB IB)) _ _);
    rewrite ty_dsubst1_shift.
  - rewrite <- (ty_subst1_var0_shift (ty_ren S B)), ty_ren_up_shift.
    exact (gsem_T_app _ _ _ _ _ _ Tf' Tv If' (gsem_var _ _ _ _ (in_here _ _))).
  - exact (gsem_tm_wk _ _ T _ _ Tb Ib).
Qed.

Theorem gsem_W_hfiber phi Gamma T B f b : wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  has_ty phi Gamma f (TPi T (ty_ren S B)) -> has_ty phi Gamma b B ->
  gsem_ty phi Gamma T -> gsem_ty phi Gamma B -> gsem_tm phi Gamma f (TPi T (ty_ren S B)) -> gsem_tm phi Gamma b B ->
  gsem_ty phi Gamma (hfiber T B f b).
Proof.
  intros WT WB Tf Tb IT IB If Ib.
  pose proof (hfiber_wf _ _ _ _ _ _ WT WB Tf Tb) as HF; unfold hfiber in HF |- *.
  exact (gsem_W_sigma _ _ _ _ HF IT (gsem_hfiber_fam _ _ _ _ _ _ WT WB Tf Tb IB If Ib)).
Qed.

(** * Equivalences *)

(** The family of [equiv]. *)
Lemma gsem_equiv_fam phi Gamma T B : wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  gsem_ty phi Gamma T -> gsem_ty phi Gamma B ->
  gsem_ty phi (TPi T (ty_ren S B) :: Gamma) (is_equiv (ty_ren S T) (ty_ren S B) (var 0)).
Proof.
  intros WT WB IT IB.
  pose proof (equiv_wf _ _ _ _ WT WB) as WE; unfold equiv in WE.
  destruct (wf_sigma_inv _ _ _ _ WE) as (WP & WF).
  destruct (wf_pi_inv _ _ _ _ WF) as (WB1 & WC).
  destruct (wf_sigma_inv _ _ _ _ WC) as (WH & _).
  pose proof (gsem_ty_wk _ _ (TPi T (ty_ren S B)) _ WB IB) as IB1.
  pose proof (gsem_ty_wk _ _ (ty_ren S B) _ WB1 IB1) as IB2.
  pose proof (wf_ty_weaken _ _ _ _ WT (wf_ty_wf_ctx _ _ _ WB1)) as WT1.
  pose proof (gsem_ty_wk _ _ (TPi T (ty_ren S B)) _ WT IT) as IT1.
  pose proof (gsem_ty_wk _ _ (ty_ren S B) _ WT1 IT1) as IT2.
  pose proof (wf_ty_wf_ctx _ _ _ WH) as HG2.
  assert (Hn1 : in_ctx (ty_ren S B :: TPi T (ty_ren S B) :: Gamma) 1
    (TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))))).
  { replace (TPi (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S (ty_ren S B))))
      with (ty_ren S (ty_ren S (TPi T (ty_ren S B)))); [repeat constructor |].
    cbn; f_equal; rewrite !ty_ren_comp; now apply ty_ren_ext. }
  assert (Hn0 : in_ctx (ty_ren S B :: TPi T (ty_ren S B) :: Gamma) 0 (ty_ren S (ty_ren S B))) by apply in_here.
  refine (gsem_W_pi _ _ _ _ WF IB1 (gsem_W_contractible _ _ _ WH _)).
  exact (gsem_W_hfiber _ _ _ _ _ _ (wf_ty_weaken _ _ _ _ WT1 HG2) (wf_ty_weaken _ _ _ _ WB1 HG2)
    (T_var _ _ _ _ HG2 Hn1) (T_var _ _ _ _ HG2 Hn0) IT2 IB2 (gsem_var _ _ _ _ Hn1) (gsem_var _ _ _ _ Hn0)).
Qed.

Theorem gsem_W_equiv phi Gamma T B : wf_ty phi Gamma T -> wf_ty phi Gamma B ->
  gsem_ty phi Gamma T -> gsem_ty phi Gamma B -> gsem_ty phi Gamma (equiv T B).
Proof.
  intros WT WB IT IB.
  pose proof (equiv_wf _ _ _ _ WT WB) as WE; unfold equiv in WE |- *.
  destruct (wf_sigma_inv _ _ _ _ WE) as (WP & _).
  destruct (wf_pi_inv _ _ _ _ WP) as (_ & WB0).
  pose proof (gsem_ty_wk _ _ T _ WB IB) as IB0.
  exact (gsem_W_sigma _ _ _ _ WE (gsem_W_pi _ _ _ _ WP IT IB0) (gsem_equiv_fam _ _ _ _ WT WB IT IB)).
Qed.


(** * Examples *)

(** The type of equivalences of [bool] with itself is judged. *)
Example gsem_equiv_bool : gsem_ty [] [] (equiv TBool TBool).
Proof.
  pose proof (W_bool [] [] (C_nil [])) as HB.
  exact (gsem_W_equiv _ _ _ _ HB HB (gsem_W_bool _ _) (gsem_W_bool _ _)).
Qed.
