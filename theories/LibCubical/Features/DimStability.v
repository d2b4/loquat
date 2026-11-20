(** Stability of the feature pilot's judgments at stage 1 under the
    substitution of dimension terms: the cases of the booleans, Π, the
    universes and the codes of the booleans and of Π, one functor per
    former. With [DimStabilityBase.v] and [DimStabilityKan.v], which
    this file exports, every former's cases, which a product's
    induction over its judgments assembles.

    Source: Written here, following C5's [DimStability.v]
    (CartesianTarget), its [judg_dsubst] at these formers; Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.3 (the admissible
    weakening, exchange and substitution for the dimension context,
    p. 436). Part (p4) of the reuse plan, version (ii): one module type
    per former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export DimStabilityKan.

(** * The booleans *)

Module BoolDim (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import Bo : BoolSyntax I B) (Import BJ : BoolTyping I D B BD J Bo).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.
  Local Hint Rewrite ty_dsubst_TBool tm_dsubst_ttrue tm_dsubst_tfalse tm_dsubst_tif : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_W_bool phi Gamma : ds_wf_ctx phi Gamma -> ds_wf_ty phi Gamma TBool.
  Proof. dcase W_bool. Qed.
  Lemma ds_T_true phi Gamma : ds_wf_ctx phi Gamma -> ds_has_ty phi Gamma ttrue TBool.
  Proof. dcase T_true. Qed.
  Lemma ds_T_false phi Gamma : ds_wf_ctx phi Gamma -> ds_has_ty phi Gamma tfalse TBool.
  Proof. dcase T_false. Qed.
  Lemma ds_T_if phi Gamma C u v1 v2 :
    ds_wf_ty phi (TBool :: Gamma) C -> ds_has_ty phi Gamma u TBool ->
    ds_has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
    ds_has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
    ds_has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C).
  Proof. dcase T_if. Qed.
  Lemma ds_E_if phi Gamma C C' u u' v1 v1' v2 v2' :
    ds_ty_eq phi (TBool :: Gamma) C C' -> ds_tm_eq phi Gamma u u' TBool ->
    ds_tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C) ->
    ds_tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C) ->
    ds_tm_eq phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C).
  Proof. dcase E_if. Qed.
  Lemma ds_E_if_true phi Gamma C v1 v2 :
    ds_has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    ds_tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C).
  Proof. dcase E_if_true. Qed.
  Lemma ds_E_if_false phi Gamma C v1 v2 :
    ds_has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    ds_tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C).
  Proof. dcase E_if_false. Qed.

  Global Hint Resolve ds_W_bool ds_T_true ds_T_false ds_T_if ds_E_if ds_E_if_true
    ds_E_if_false : ds_cases.
End BoolDim.

(** * Π *)

Module PiDim (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import P : PiSyntax I B) (Import PJ : PiTyping I D B BD J P).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.
  Local Hint Rewrite ty_dsubst_TPi tm_dsubst_lam tm_dsubst_app : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_W_pi phi Gamma A B0 :
    ds_wf_ty phi Gamma A -> ds_wf_ty phi (A :: Gamma) B0 ->
    ds_wf_ty phi Gamma (TPi A B0).
  Proof. dcase W_pi. Qed.
  Lemma ds_T_lam phi Gamma A B0 t :
    ds_wf_ty phi Gamma A -> ds_wf_ty phi (A :: Gamma) B0 ->
    ds_has_ty phi (A :: Gamma) t B0 ->
    ds_has_ty phi Gamma (lam t) (TPi A B0).
  Proof. dcase T_lam. Qed.
  Lemma ds_T_app phi Gamma A B0 t u :
    ds_has_ty phi Gamma t (TPi A B0) -> ds_has_ty phi Gamma u A ->
    ds_has_ty phi Gamma (app t u) (ty_subst1 u B0).
  Proof. dcase T_app. Qed.
  Lemma ds_TE_pi phi Gamma A A' B0 B0' :
    ds_wf_ty phi Gamma A -> ds_ty_eq phi Gamma A A' ->
    ds_ty_eq phi (A :: Gamma) B0 B0' ->
    ds_ty_eq phi Gamma (TPi A B0) (TPi A' B0').
  Proof. dcase TE_pi. Qed.
  Lemma ds_E_lam phi Gamma A B0 t t' :
    ds_wf_ty phi Gamma A -> ds_tm_eq phi (A :: Gamma) t t' B0 ->
    ds_tm_eq phi Gamma (lam t) (lam t') (TPi A B0).
  Proof. dcase E_lam. Qed.
  Lemma ds_E_app phi Gamma A B0 t t' u u' :
    ds_tm_eq phi Gamma t t' (TPi A B0) -> ds_tm_eq phi Gamma u u' A ->
    ds_tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B0).
  Proof. dcase E_app. Qed.
  Lemma ds_E_app_beta phi Gamma A B0 t u :
    ds_wf_ty phi Gamma A -> ds_has_ty phi (A :: Gamma) t B0 ->
    ds_has_ty phi Gamma u A ->
    ds_tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B0).
  Proof. dcase E_app_beta. Qed.
  Lemma ds_E_lam_eta phi Gamma A B0 t :
    ds_has_ty phi Gamma t (TPi A B0) ->
    ds_tm_eq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B0).
  Proof. dcase E_lam_eta. Qed.

  Global Hint Resolve ds_W_pi ds_T_lam ds_T_app ds_TE_pi ds_E_lam ds_E_app
    ds_E_app_beta ds_E_lam_eta : ds_cases.
End PiDim.

(** * The universes, their codes and lifts *)

Module UnivDim (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import U : UnivSyntax I B) (Import UJ : UnivTyping I D B BD J U).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.
  Local Hint Rewrite ty_dsubst_TU ty_dsubst_TEl tm_dsubst_cU tm_dsubst_clift : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_W_U phi Gamma l : ds_wf_ctx phi Gamma -> ds_wf_ty phi Gamma (TU l).
  Proof. dcase W_U. Qed.
  Lemma ds_W_El phi Gamma l a : ds_has_ty phi Gamma a (TU l) -> ds_wf_ty phi Gamma (TEl a).
  Proof. dcase W_El. Qed.
  Lemma ds_T_cU phi Gamma l j :
    ds_wf_ctx phi Gamma -> j < l -> ds_has_ty phi Gamma (cU l j) (TU l).
  Proof. dcase T_cU. Qed.
  Lemma ds_T_clift phi Gamma l a :
    ds_has_ty phi Gamma a (TU l) -> ds_has_ty phi Gamma (clift a) (TU (S l)).
  Proof. dcase T_clift. Qed.
  Lemma ds_TE_El phi Gamma l a a' :
    ds_tm_eq phi Gamma a a' (TU l) -> ds_ty_eq phi Gamma (TEl a) (TEl a').
  Proof. dcase TE_El. Qed.
  Lemma ds_TE_El_U phi Gamma l j :
    ds_wf_ctx phi Gamma -> j < l -> ds_ty_eq phi Gamma (TEl (cU l j)) (TU j).
  Proof. dcase TE_El_U. Qed.
  Lemma ds_TE_El_lift phi Gamma l a :
    ds_has_ty phi Gamma a (TU l) -> ds_ty_eq phi Gamma (TEl (clift a)) (TEl a).
  Proof. dcase TE_El_lift. Qed.
  Lemma ds_E_clift phi Gamma l a a' :
    ds_tm_eq phi Gamma a a' (TU l) -> ds_tm_eq phi Gamma (clift a) (clift a') (TU (S l)).
  Proof. dcase E_clift. Qed.
  Lemma ds_E_lift_U phi Gamma l j :
    ds_wf_ctx phi Gamma -> j < l ->
    ds_tm_eq phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l)).
  Proof. dcase E_lift_U. Qed.

  Global Hint Resolve ds_W_U ds_W_El ds_T_cU ds_T_clift ds_TE_El ds_TE_El_U
    ds_TE_El_lift ds_E_clift ds_E_lift_U : ds_cases.
End UnivDim.

(** * The booleans' code *)

Module BoolCodeDim (Import I : Interval) (Import D : IntervalDefsT I)
    (Import IL : IntervalLaws I) (Import B : Base I) (Import BD : BaseDefsT I D B)
    (Import Pr : BasePredsT I B) (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import Bo : BoolSyntax I B) (Import U : UnivSyntax I B)
    (Import C : BoolCodeSyntax I B) (Import CJ : BoolCodeTyping I D B BD J Bo U C).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.
  Local Hint Rewrite ty_dsubst_TBool ty_dsubst_TU ty_dsubst_TEl tm_dsubst_clift tm_dsubst_cbool
    : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_T_cbool phi Gamma l : ds_wf_ctx phi Gamma -> ds_has_ty phi Gamma (cbool l) (TU l).
  Proof. dcase T_cbool. Qed.
  Lemma ds_TE_El_bool phi Gamma l :
    ds_wf_ctx phi Gamma -> ds_ty_eq phi Gamma (TEl (cbool l)) TBool.
  Proof. dcase TE_El_bool. Qed.
  Lemma ds_E_lift_bool phi Gamma l :
    ds_wf_ctx phi Gamma -> ds_tm_eq phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l)).
  Proof. dcase E_lift_bool. Qed.

  Global Hint Resolve ds_T_cbool ds_TE_El_bool ds_E_lift_bool : ds_cases.
End BoolCodeDim.

(** * Π's code *)

Module PiCodeDim (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import P : PiSyntax I B) (Import U : UnivSyntax I B)
    (Import C : PiCodeSyntax I B) (Import CJ : PiCodeTyping I D B BD J P U C).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.
  Local Hint Rewrite ty_dsubst_TPi ty_dsubst_TU ty_dsubst_TEl tm_dsubst_clift tm_dsubst_cpi
    : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_T_cpi phi Gamma l a b :
    ds_has_ty phi Gamma a (TU l) -> ds_has_ty phi (TEl a :: Gamma) b (TU l) ->
    ds_has_ty phi Gamma (cpi a b) (TU l).
  Proof. dcase T_cpi. Qed.
  Lemma ds_TE_El_pi phi Gamma l a b :
    ds_has_ty phi Gamma (cpi a b) (TU l) ->
    ds_ty_eq phi Gamma (TEl (cpi a b)) (TPi (TEl a) (TEl b)).
  Proof. dcase TE_El_pi. Qed.
  Lemma ds_E_cpi phi Gamma l a a' b b' :
    ds_has_ty phi Gamma a (TU l) -> ds_tm_eq phi Gamma a a' (TU l) ->
    ds_tm_eq phi (TEl a :: Gamma) b b' (TU l) ->
    ds_tm_eq phi Gamma (cpi a b) (cpi a' b') (TU l).
  Proof. dcase E_cpi. Qed.
  Lemma ds_E_lift_pi phi Gamma l a b :
    ds_has_ty phi Gamma a (TU l) -> ds_has_ty phi (TEl a :: Gamma) b (TU l) ->
    ds_tm_eq phi Gamma (clift (cpi a b)) (cpi (clift a) (clift b)) (TU (S l)).
  Proof. dcase E_lift_pi. Qed.

  Global Hint Resolve ds_T_cpi ds_TE_El_pi ds_E_cpi ds_E_lift_pi : ds_cases.
End PiCodeDim.
