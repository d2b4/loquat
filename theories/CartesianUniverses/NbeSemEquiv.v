(** The semantic equality of the types of equivalences in C4's
    completeness model: [equiv T B] and [equiv T' B'] are equal where
    [T], [T'] and [B], [B'] are equal at every substitution of
    dimensions ([csv], NbeHeadAt.v), and so at every substitution of
    dimensions. The proof follows EquivTyping.v's [equiv_eq] through
    the semantic rules of formation, of variables and of application,
    and weakening as a semantic substitution (NbeValidSubst.v). A
    contractible type and a homotopy fiber carry a path type, whose
    line asks the equality of its type weakened by a dimension, so the
    parts are taken at every substitution of dimensions. The equality
    names no level: [csem_ty_eq] relates the two types at a level it
    chooses, as C4's rules of formation do. [ckv]'s clause at two Glue
    types (NbeKanValid.v) relates their equivalences at the left side's
    type of equivalences; its symmetry and transitivity move them to
    the right side's with this.

    Source: Written here, following C3's NbeSemEquiv.v (CartesianCircle),
    unchanged but for C4's names and the path type of [csem_contr_fam]'s
    family, a lemma of its own ([csem_contr_path]); C3's file follows C2's, written here
    after EquivTyping.v's [equiv_eq], for the definitions of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.7 ([Contractible],
    p. 442; [HFiber] and equivalences, p. 443), read in the completeness
    model of NbeSemJudg.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanValidDsubst,
    CartesianUniverses.NbeValidSubst, CartesianUniverses.NbeSemForm,
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeSemPi,
    CartesianUniverses.NbeSubst, CartesianUniverses.ComGlueLaws,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.SubstLaws,
    CartesianUniverses.ContextLaws, CartesianUniverses.Equivalences,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianUniverses Require Export NbeKanValidDsubst.
From Loquat.CartesianUniverses Require Import NbeValidSubst NbeSemForm NbeSemPath NbeSemPi
  NbeSubst ComGlueLaws SyntaxLaws SubstLaws ContextLaws Equivalences.
Import ListNotations.

(** * Instances and weakening *)

(** A pair equal at every substitution of dimensions is equal, and
    equal weakened by a dimension. *)
Lemma csv_id phi Gamma A A' : csv phi Gamma A A' -> csem_ty_eq phi Gamma A A'.
Proof.
  intros H; pose proof (H dvar) as H0; rewrite dctx_id, !ty_dsubst_id, map_csubst_id in H0; exact H0.
Qed.

Lemma csv_dshift phi Gamma A A' : csv phi Gamma A A' ->
  csem_ty_eq (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) (ty_dshift A').
Proof. intros H; pose proof (H dshift) as H1; rewrite dctx_dshift in H1; exact H1. Qed.

Lemma tm_subst_var_ren xi t : tm_subst (fun k => var (xi k)) t = tm_ren xi t.
Proof. rewrite <- (tm_subst_id t) at 2; rewrite tm_ren_subst; reflexivity. Qed.

Lemma csem_ty_wk phi Gamma A B B' : csem_wf_ty phi Gamma A -> csem_ty_eq phi Gamma B B' ->
  csem_ty_eq phi (A :: Gamma) (ty_ren S B) (ty_ren S B').
Proof.
  intros HA H; rewrite <- !ty_subst_var_ren.
  exact (csem_ty_subst _ _ _ _ _ _ (csem_subst_wk _ _ _ HA) H).
Qed.

Lemma csem_tm_wk phi Gamma A t u B : csem_wf_ty phi Gamma A -> csem_tm_eq phi Gamma t u B ->
  csem_tm_eq phi (A :: Gamma) (tm_ren S t) (tm_ren S u) (ty_ren S B).
Proof.
  intros HA H; rewrite <- !ty_subst_var_ren, <- !tm_subst_var_ren.
  exact (csem_tm_subst _ _ _ _ _ _ _ (csem_subst_wk _ _ _ HA) H).
Qed.

Lemma csv_wk phi Gamma A B B' : csv phi Gamma A A -> csv phi Gamma B B' ->
  csv phi (A :: Gamma) (ty_ren S B) (ty_ren S B').
Proof.
  intros HA H zeta; cbn [map]; rewrite !ty_dsubst_ren.
  exact (csem_ty_wk _ _ _ _ _ (HA zeta) (H zeta)).
Qed.

Lemma csv_pi phi Gamma A A' B B' : csv phi Gamma A A' -> csv phi (A :: Gamma) B B' ->
  csv phi Gamma (TPi A B) (TPi A' B').
Proof. intros HA HB zeta; exact (csem_ty_pi _ _ _ _ _ _ (HA zeta) (HB zeta)). Qed.

(** * Contractible types and fibers *)

(** The families of a contractible type, of a homotopy fiber and of the
    type of equivalences, which the rules of their elements take. *)
Lemma csem_contr_path phi Gamma X X' : csv phi Gamma X X' ->
  csem_ty_eq phi (ty_ren S X :: X :: Gamma) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0))
    (TPath (ty_dshift (ty_ren S (ty_ren S X'))) (var 1) (var 0)).
Proof.
  intros H; pose proof (csv_id _ _ _ _ H) as H0; pose proof (csem_ty_wf_l _ _ _ _ H0) as W0.
  pose proof (csv_dshift _ _ _ _ H) as H1; pose proof (csem_ty_wf_l _ _ _ _ H1) as W1.
  pose proof (csem_ty_wk _ _ _ _ _ W0 W0) as W2.
  apply csem_ty_path.
  - cbn [dshift_ctx map]; fold (dshift_ctx Gamma); unfold ty_dshift; rewrite !ty_dsubst_ren.
    exact (csem_ty_wk _ _ _ _ _ (csem_ty_wk _ _ _ _ _ W1 W1) (csem_ty_wk _ _ _ _ _ W1 H1)).
  - rewrite ty_dsubst1_shift; apply csem_var; [exact (proj1 (csem_ty_wk _ _ _ _ _ W2 W2)) |].
    apply in_there, in_here.
  - rewrite ty_dsubst1_shift; apply csem_var; [exact (proj1 (csem_ty_wk _ _ _ _ _ W2 W2)) |].
    apply in_here.
Qed.

Lemma csem_contr_fam phi Gamma X X' : csv phi Gamma X X' ->
  csem_ty_eq phi (X :: Gamma) (TPi (ty_ren S X) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0)))
    (TPi (ty_ren S X') (TPath (ty_dshift (ty_ren S (ty_ren S X'))) (var 1) (var 0))).
Proof.
  intros H; pose proof (csv_id _ _ _ _ H) as H0; pose proof (csem_ty_wf_l _ _ _ _ H0) as W0.
  apply csem_ty_pi; [exact (csem_ty_wk _ _ _ _ _ W0 H0) | exact (csem_contr_path _ _ _ _ H)].
Qed.

Lemma csem_contractible phi Gamma X X' : csv phi Gamma X X' ->
  csem_ty_eq phi Gamma (contractible X) (contractible X').
Proof.
  intros H; unfold contractible; apply csem_ty_sigma; [exact (csv_id _ _ _ _ H) | exact (csem_contr_fam _ _ _ _ H)].
Qed.

Lemma csem_hfiber_fam phi Gamma T T' B B' f b : csv phi Gamma T T' -> csv phi Gamma B B' ->
  csem_has_ty phi Gamma f (TPi T (ty_ren S B)) -> csem_has_ty phi Gamma b B ->
  csem_ty_eq phi (T :: Gamma) (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S b))
    (TPath (ty_dshift (ty_ren S B')) (app (tm_ren S f) (var 0)) (tm_ren S b)).
Proof.
  intros HT HB Hf Hb; pose proof (csv_id _ _ _ _ HT) as T0; pose proof (csem_ty_wf_l _ _ _ _ T0) as WT.
  pose proof (csem_ty_wf_l _ _ _ _ (csv_id _ _ _ _ HB)) as WB.
  pose proof (csv_dshift _ _ _ _ HT) as T1; pose proof (csv_dshift _ _ _ _ HB) as B1.
  pose proof (csem_ty_wk _ _ _ _ _ WT WT) as WT1.
  apply csem_ty_path.
  - cbn [dshift_ctx map]; fold (dshift_ctx Gamma); unfold ty_dshift; rewrite !ty_dsubst_ren.
    exact (csem_ty_wk _ _ _ _ _ (csem_ty_wf_l _ _ _ _ T1) B1).
  - rewrite ty_dsubst1_shift, <- (ty_subst1_var0_shift (ty_ren S B)).
    apply (csem_app _ _ (ty_ren S T)).
    + rewrite ty_ren_up_shift; exact (csem_ty_wk _ _ _ _ _ WT1 (csem_ty_wk _ _ _ _ _ WT WB)).
    + exact (csem_tm_wk _ _ _ _ _ _ WT Hf).
    + apply csem_var; [exact (proj1 WT1) | apply in_here].
  - rewrite ty_dsubst1_shift; exact (csem_tm_wk _ _ _ _ _ _ WT Hb).
Qed.

Lemma csem_hfiber phi Gamma T T' B B' f b : csv phi Gamma T T' -> csv phi Gamma B B' ->
  csem_has_ty phi Gamma f (TPi T (ty_ren S B)) -> csem_has_ty phi Gamma b B ->
  csem_ty_eq phi Gamma (hfiber T B f b) (hfiber T' B' f b).
Proof.
  intros HT HB Hf Hb; unfold hfiber; apply csem_ty_sigma;
    [exact (csv_id _ _ _ _ HT) | exact (csem_hfiber_fam _ _ _ _ _ _ _ _ HT HB Hf Hb)].
Qed.

(** * Equivalences *)

Lemma csem_equiv_fam phi Gamma T T' B B' : csv phi Gamma T T' -> csv phi Gamma B B' ->
  csem_ty_eq phi (TPi T (ty_ren S B) :: Gamma)
    (TPi (ty_ren S B) (contractible (hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0))))
    (TPi (ty_ren S B') (contractible (hfiber (ty_ren S (ty_ren S T')) (ty_ren S (ty_ren S B')) (var 1) (var 0)))).
Proof.
  intros HT HB; pose proof (csv_wf_l _ _ _ _ HT) as WT; pose proof (csv_wf_l _ _ _ _ HB) as WB.
  pose proof (csv_pi _ _ _ _ _ _ WT (csv_wk _ _ _ _ _ WT WB)) as WP.
  pose proof (csv_wk _ _ _ _ _ WP WB) as WB1.
  apply csem_ty_pi; [exact (csv_id _ _ _ _ (csv_wk _ _ _ _ _ WP HB)) |].
  apply csem_contractible; intros zeta; rewrite !ty_dsubst_hfiber.
  pose proof (WB1 zeta) as W; cbn [map ty_dsubst] in W; rewrite !ty_dsubst_ren in W.
  apply csem_hfiber.
  - exact (csv_dsubst _ _ _ _ _ (csv_wk _ _ _ _ _ WB1 (csv_wk _ _ _ _ _ WP HT))).
  - exact (csv_dsubst _ _ _ _ _ (csv_wk _ _ _ _ _ WB1 (csv_wk _ _ _ _ _ WP HB))).
  - cbn [map ty_dsubst tm_dsubst]; rewrite !ty_dsubst_ren.
    replace (TPi (ty_ren S (ty_ren S (ty_dsubst zeta T))) (ty_ren S (ty_ren S (ty_ren S (ty_dsubst zeta B)))))
      with (ty_ren S (ty_ren S (TPi (ty_dsubst zeta T) (ty_ren S (ty_dsubst zeta B))))).
    2: { cbn [ty_ren]; f_equal; rewrite !ty_ren_comp; apply ty_ren_ext; intros [| n]; reflexivity. }
    apply csem_var; [exact (csem_ctx_cons _ _ _ (proj1 W) W) | apply in_there, in_here].
  - cbn [map ty_dsubst tm_dsubst]; rewrite !ty_dsubst_ren.
    apply csem_var; [exact (csem_ctx_cons _ _ _ (proj1 W) W) | apply in_here].
Qed.

Theorem csem_ty_equiv phi Gamma T T' B B' : csv phi Gamma T T' -> csv phi Gamma B B' ->
  csem_ty_eq phi Gamma (equiv T B) (equiv T' B').
Proof.
  intros HT HB; pose proof (csv_wf_l _ _ _ _ HT) as WT; pose proof (csv_wf_l _ _ _ _ HB) as WB.
  unfold equiv; apply csem_ty_sigma; [| exact (csem_equiv_fam _ _ _ _ _ _ HT HB)].
  exact (csv_id _ _ _ _ (csv_pi _ _ _ _ _ _ HT (csv_wk _ _ _ _ _ WT HB))).
Qed.

Corollary csv_equiv phi Gamma T T' B B' : csv phi Gamma T T' -> csv phi Gamma B B' ->
  csv phi Gamma (equiv T B) (equiv T' B').
Proof.
  intros HT HB zeta; rewrite !ty_dsubst_equiv.
  exact (csem_ty_equiv _ _ _ _ _ _ (csv_dsubst _ _ _ _ _ HT) (csv_dsubst _ _ _ _ _ HB)).
Qed.

(** Equivalences equal at the left side's type are equal at the
    right side's, at every substitution of dimensions. *)
Corollary csem_equiv_conv phi Gamma T T' B B' f f' : csv phi Gamma T T' -> csv phi Gamma B B' ->
  (forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta f)
     (tm_dsubst zeta f') (ty_dsubst zeta (equiv T B))) ->
  forall zeta, csem_tm_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta f)
     (tm_dsubst zeta f') (ty_dsubst zeta (equiv T' B')).
Proof.
  intros HT HB Hf zeta; exact (csem_tm_conv _ _ _ _ _ _ (Hf zeta) (csv_equiv _ _ _ _ _ _ HT HB zeta)).
Qed.

(** * Examples *)

(** The type of equivalences from [bool] to itself is a closed type. *)
Example csem_wf_equiv_bool : csem_wf_ty [] [] (equiv TBool TBool).
Proof. apply csem_ty_equiv; intros zeta; exact (csem_bool _ _ (csem_ctx_nil _)). Qed.
