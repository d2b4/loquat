(** Stability of the feature pilot's judgments at stage 1 under the
    renaming of term variables: the cases of the booleans, Π, the
    universes and the codes of the booleans and of Π, one functor per
    former. With [RenamingBase.v] and [RenamingKan.v], which this file
    exports, every former's cases, which a product's induction over
    its judgments assembles.

    Source: Written here, following C5's [Renaming.v] (CartesianTarget),
    its [judg_ren] at these formers; Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.6 (the admissible weakening and exchange
    of term variables, p. 441).
    Part (p4) of the reuse plan, version (ii): one module type per
    former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export RenamingKan.

(** * The booleans *)

Module BoolRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import Bo : BoolSyntax I B) (Import BJ : BoolTyping I D B BD J Bo).
  Module Import H := RenHints I D B BD Pr L SL J RB.
  Local Hint Rewrite ty_ren_TBool tm_ren_ttrue tm_ren_tfalse tm_ren_tif : ren_eqs.
  Local Hint Resolve W_bool : ren_hints.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Lemma ren_W_bool phi Gamma : ren_wf_ty phi Gamma TBool.
  Proof. rcase W_bool. Qed.
  Lemma ren_T_true phi Gamma : ren_has_ty phi Gamma ttrue TBool.
  Proof. rcase T_true. Qed.
  Lemma ren_T_false phi Gamma : ren_has_ty phi Gamma tfalse TBool.
  Proof. rcase T_false. Qed.
  Lemma ren_T_if phi Gamma C u v1 v2 :
    ren_wf_ty phi (TBool :: Gamma) C -> ren_has_ty phi Gamma u TBool ->
    ren_has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
    ren_has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
    ren_has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C).
  Proof. rcase T_if. Qed.
  Lemma ren_E_if phi Gamma C C' u u' v1 v1' v2 v2' :
    ren_ty_eq phi (TBool :: Gamma) C C' -> ren_tm_eq phi Gamma u u' TBool ->
    ren_tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C) ->
    ren_tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C) ->
    ren_tm_eq phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C).
  Proof. rcase E_if. Qed.
  Lemma ren_E_if_true phi Gamma C v1 v2 :
    ren_has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    ren_tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C).
  Proof. rcase E_if_true. Qed.
  Lemma ren_E_if_false phi Gamma C v1 v2 :
    ren_has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    ren_tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C).
  Proof. rcase E_if_false. Qed.

  Global Hint Resolve ren_W_bool ren_T_true ren_T_false ren_T_if ren_E_if ren_E_if_true
    ren_E_if_false : ren_cases.
End BoolRen.

(** * Π *)

Module PiRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import P : PiSyntax I B) (Import PJ : PiTyping I D B BD J P).
  Module Import H := RenHints I D B BD Pr L SL J RB.
  Local Hint Rewrite ty_ren_TPi tm_ren_lam tm_ren_app : ren_eqs.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Lemma ren_W_pi phi Gamma A B0 :
    ren_wf_ty phi Gamma A -> ren_wf_ty phi (A :: Gamma) B0 ->
    ren_wf_ty phi Gamma (TPi A B0).
  Proof. rcase W_pi. Qed.
  Lemma ren_T_lam phi Gamma A B0 t :
    ren_wf_ty phi Gamma A -> ren_wf_ty phi (A :: Gamma) B0 ->
    ren_has_ty phi (A :: Gamma) t B0 ->
    ren_has_ty phi Gamma (lam t) (TPi A B0).
  Proof. rcase T_lam. Qed.
  Lemma ren_T_app phi Gamma A B0 t u :
    ren_has_ty phi Gamma t (TPi A B0) -> ren_has_ty phi Gamma u A ->
    ren_has_ty phi Gamma (app t u) (ty_subst1 u B0).
  Proof. rcase T_app. Qed.
  Lemma ren_TE_pi phi Gamma A A' B0 B0' :
    ren_wf_ty phi Gamma A -> ren_ty_eq phi Gamma A A' ->
    ren_ty_eq phi (A :: Gamma) B0 B0' ->
    ren_ty_eq phi Gamma (TPi A B0) (TPi A' B0').
  Proof. rcase TE_pi. Qed.
  Lemma ren_E_lam phi Gamma A B0 t t' :
    ren_wf_ty phi Gamma A -> ren_tm_eq phi (A :: Gamma) t t' B0 ->
    ren_tm_eq phi Gamma (lam t) (lam t') (TPi A B0).
  Proof. rcase E_lam. Qed.
  Lemma ren_E_app phi Gamma A B0 t t' u u' :
    ren_tm_eq phi Gamma t t' (TPi A B0) -> ren_tm_eq phi Gamma u u' A ->
    ren_tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B0).
  Proof. rcase E_app. Qed.
  Lemma ren_E_app_beta phi Gamma A B0 t u :
    ren_wf_ty phi Gamma A -> ren_has_ty phi (A :: Gamma) t B0 ->
    ren_has_ty phi Gamma u A ->
    ren_tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B0).
  Proof. rcase E_app_beta. Qed.
  Lemma ren_E_lam_eta phi Gamma A B0 t :
    ren_has_ty phi Gamma t (TPi A B0) ->
    ren_tm_eq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B0).
  Proof. rcase E_lam_eta. Qed.

  Global Hint Resolve ren_W_pi ren_T_lam ren_T_app ren_TE_pi ren_E_lam ren_E_app
    ren_E_app_beta ren_E_lam_eta : ren_cases.
End PiRen.

(** * The universes, their codes and lifts *)

Module UnivRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import U : UnivSyntax I B) (Import UJ : UnivTyping I D B BD J U).
  Module Import H := RenHints I D B BD Pr L SL J RB.
  Local Hint Rewrite ty_ren_TU ty_ren_TEl tm_ren_cU tm_ren_clift : ren_eqs.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Lemma ren_W_U phi Gamma l : ren_wf_ty phi Gamma (TU l).
  Proof. rcase W_U. Qed.
  Lemma ren_W_El phi Gamma l a : ren_has_ty phi Gamma a (TU l) -> ren_wf_ty phi Gamma (TEl a).
  Proof. rcase W_El. Qed.
  Lemma ren_T_cU phi Gamma l j : j < l -> ren_has_ty phi Gamma (cU l j) (TU l).
  Proof. rcase T_cU. Qed.
  Lemma ren_T_clift phi Gamma l a :
    ren_has_ty phi Gamma a (TU l) -> ren_has_ty phi Gamma (clift a) (TU (S l)).
  Proof. rcase T_clift. Qed.
  Lemma ren_TE_El phi Gamma l a a' :
    ren_tm_eq phi Gamma a a' (TU l) -> ren_ty_eq phi Gamma (TEl a) (TEl a').
  Proof. rcase TE_El. Qed.
  Lemma ren_TE_El_U phi Gamma l j : j < l -> ren_ty_eq phi Gamma (TEl (cU l j)) (TU j).
  Proof. rcase TE_El_U. Qed.
  Lemma ren_TE_El_lift phi Gamma l a :
    ren_has_ty phi Gamma a (TU l) -> ren_ty_eq phi Gamma (TEl (clift a)) (TEl a).
  Proof. rcase TE_El_lift. Qed.
  Lemma ren_E_clift phi Gamma l a a' :
    ren_tm_eq phi Gamma a a' (TU l) -> ren_tm_eq phi Gamma (clift a) (clift a') (TU (S l)).
  Proof. rcase E_clift. Qed.
  Lemma ren_E_lift_U phi Gamma l j :
    j < l -> ren_tm_eq phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l)).
  Proof. rcase E_lift_U. Qed.

  Global Hint Resolve ren_W_U ren_W_El ren_T_cU ren_T_clift ren_TE_El ren_TE_El_U
    ren_TE_El_lift ren_E_clift ren_E_lift_U : ren_cases.
End UnivRen.

(** * The booleans' code *)

Module BoolCodeRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import Bo : BoolSyntax I B) (Import U : UnivSyntax I B)
    (Import C : BoolCodeSyntax I B) (Import CJ : BoolCodeTyping I D B BD J Bo U C).
  Module Import H := RenHints I D B BD Pr L SL J RB.
  Local Hint Rewrite ty_ren_TBool ty_ren_TU ty_ren_TEl tm_ren_clift tm_ren_cbool : ren_eqs.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Lemma ren_T_cbool phi Gamma l : ren_has_ty phi Gamma (cbool l) (TU l).
  Proof. rcase T_cbool. Qed.
  Lemma ren_TE_El_bool phi Gamma l : ren_ty_eq phi Gamma (TEl (cbool l)) TBool.
  Proof. rcase TE_El_bool. Qed.
  Lemma ren_E_lift_bool phi Gamma l :
    ren_tm_eq phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l)).
  Proof. rcase E_lift_bool. Qed.

  Global Hint Resolve ren_T_cbool ren_TE_El_bool ren_E_lift_bool : ren_cases.
End BoolCodeRen.

(** * Π's code *)

Module PiCodeRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import P : PiSyntax I B) (Import U : UnivSyntax I B)
    (Import UJ : UnivTyping I D B BD J U)
    (Import C : PiCodeSyntax I B) (Import CJ : PiCodeTyping I D B BD J P U C).
  Module Import H := RenHints I D B BD Pr L SL J RB.
  Local Hint Rewrite ty_ren_TPi ty_ren_TU ty_ren_TEl tm_ren_clift tm_ren_cpi : ren_eqs.
  Local Hint Resolve W_El : ren_hints.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Lemma ren_T_cpi phi Gamma l a b :
    ren_has_ty phi Gamma a (TU l) -> ren_has_ty phi (TEl a :: Gamma) b (TU l) ->
    ren_has_ty phi Gamma (cpi a b) (TU l).
  Proof. rcase T_cpi. Qed.
  Lemma ren_TE_El_pi phi Gamma l a b :
    ren_has_ty phi Gamma (cpi a b) (TU l) ->
    ren_ty_eq phi Gamma (TEl (cpi a b)) (TPi (TEl a) (TEl b)).
  Proof. rcase TE_El_pi. Qed.
  Lemma ren_E_cpi phi Gamma l a a' b b' :
    ren_has_ty phi Gamma a (TU l) -> ren_tm_eq phi Gamma a a' (TU l) ->
    ren_tm_eq phi (TEl a :: Gamma) b b' (TU l) ->
    ren_tm_eq phi Gamma (cpi a b) (cpi a' b') (TU l).
  Proof. rcase E_cpi. Qed.
  Lemma ren_E_lift_pi phi Gamma l a b :
    ren_has_ty phi Gamma a (TU l) -> ren_has_ty phi (TEl a :: Gamma) b (TU l) ->
    ren_tm_eq phi Gamma (clift (cpi a b)) (cpi (clift a) (clift b)) (TU (S l)).
  Proof. rcase E_lift_pi. Qed.

  Global Hint Resolve ren_T_cpi ren_TE_El_pi ren_E_cpi ren_E_lift_pi : ren_cases.
End PiCodeRen.
