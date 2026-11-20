(** Stability of the feature pilot's judgments at stage 1 under a
    change of the context of cofibrations: the cases of the booleans,
    Π, the universes and the codes of the booleans and of Π, one functor
    per former. With [CofStabilityBase.v] and [CofStabilityKan.v],
    which this file exports, every former's cases, which a product's
    induction over its judgments assembles.

    Source: Written here, following C5's [CofStability.v]
    (CartesianTarget), its [judg_cof_le] at these formers; Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.4 (the admissible
    weakening, exchange and substitution for cofibrations, p. 439).
    Part (p4) of the reuse plan, version (ii): one module type per
    former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export CofStabilityKan.

(** * The booleans *)

Module BoolCof (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD)
    (Import CB : CofBaseT I D IL B BD J)
    (Import Bo : BoolSyntax I B) (Import BJ : BoolTyping I D B BD J Bo).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_W_bool phi Gamma : cle_wf_ctx phi Gamma -> cle_wf_ty phi Gamma TBool.
  Proof. ccase W_bool. Qed.
  Lemma cle_T_true phi Gamma : cle_wf_ctx phi Gamma -> cle_has_ty phi Gamma ttrue TBool.
  Proof. ccase T_true. Qed.
  Lemma cle_T_false phi Gamma : cle_wf_ctx phi Gamma -> cle_has_ty phi Gamma tfalse TBool.
  Proof. ccase T_false. Qed.
  Lemma cle_T_if phi Gamma C u v1 v2 :
    cle_wf_ty phi (TBool :: Gamma) C -> cle_has_ty phi Gamma u TBool ->
    cle_has_ty phi Gamma v1 (ty_subst1 ttrue C) ->
    cle_has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
    cle_has_ty phi Gamma (tif C u v1 v2) (ty_subst1 u C).
  Proof. ccase T_if. Qed.
  Lemma cle_E_if phi Gamma C C' u u' v1 v1' v2 v2' :
    cle_ty_eq phi (TBool :: Gamma) C C' -> cle_tm_eq phi Gamma u u' TBool ->
    cle_tm_eq phi Gamma v1 v1' (ty_subst1 ttrue C) ->
    cle_tm_eq phi Gamma v2 v2' (ty_subst1 tfalse C) ->
    cle_tm_eq phi Gamma (tif C u v1 v2) (tif C' u' v1' v2') (ty_subst1 u C).
  Proof. ccase E_if. Qed.
  Lemma cle_E_if_true phi Gamma C v1 v2 :
    cle_has_ty phi Gamma (tif C ttrue v1 v2) (ty_subst1 ttrue C) ->
    cle_tm_eq phi Gamma (tif C ttrue v1 v2) v1 (ty_subst1 ttrue C).
  Proof. ccase E_if_true. Qed.
  Lemma cle_E_if_false phi Gamma C v1 v2 :
    cle_has_ty phi Gamma (tif C tfalse v1 v2) (ty_subst1 tfalse C) ->
    cle_tm_eq phi Gamma (tif C tfalse v1 v2) v2 (ty_subst1 tfalse C).
  Proof. ccase E_if_false. Qed.

  Global Hint Resolve cle_W_bool cle_T_true cle_T_false cle_T_if cle_E_if cle_E_if_true
    cle_E_if_false : cle_cases.
End BoolCof.

(** * Π *)

Module PiCof (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD)
    (Import CB : CofBaseT I D IL B BD J)
    (Import P : PiSyntax I B) (Import PJ : PiTyping I D B BD J P).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_W_pi phi Gamma A B0 :
    cle_wf_ty phi Gamma A -> cle_wf_ty phi (A :: Gamma) B0 ->
    cle_wf_ty phi Gamma (TPi A B0).
  Proof. ccase W_pi. Qed.
  Lemma cle_T_lam phi Gamma A B0 t :
    cle_wf_ty phi Gamma A -> cle_wf_ty phi (A :: Gamma) B0 ->
    cle_has_ty phi (A :: Gamma) t B0 ->
    cle_has_ty phi Gamma (lam t) (TPi A B0).
  Proof. ccase T_lam. Qed.
  Lemma cle_T_app phi Gamma A B0 t u :
    cle_has_ty phi Gamma t (TPi A B0) -> cle_has_ty phi Gamma u A ->
    cle_has_ty phi Gamma (app t u) (ty_subst1 u B0).
  Proof. ccase T_app. Qed.
  Lemma cle_TE_pi phi Gamma A A' B0 B0' :
    cle_wf_ty phi Gamma A -> cle_ty_eq phi Gamma A A' ->
    cle_ty_eq phi (A :: Gamma) B0 B0' ->
    cle_ty_eq phi Gamma (TPi A B0) (TPi A' B0').
  Proof. ccase TE_pi. Qed.
  Lemma cle_E_lam phi Gamma A B0 t t' :
    cle_wf_ty phi Gamma A -> cle_tm_eq phi (A :: Gamma) t t' B0 ->
    cle_tm_eq phi Gamma (lam t) (lam t') (TPi A B0).
  Proof. ccase E_lam. Qed.
  Lemma cle_E_app phi Gamma A B0 t t' u u' :
    cle_tm_eq phi Gamma t t' (TPi A B0) -> cle_tm_eq phi Gamma u u' A ->
    cle_tm_eq phi Gamma (app t u) (app t' u') (ty_subst1 u B0).
  Proof. ccase E_app. Qed.
  Lemma cle_E_app_beta phi Gamma A B0 t u :
    cle_wf_ty phi Gamma A -> cle_has_ty phi (A :: Gamma) t B0 ->
    cle_has_ty phi Gamma u A ->
    cle_tm_eq phi Gamma (app (lam t) u) (tm_subst1 u t) (ty_subst1 u B0).
  Proof. ccase E_app_beta. Qed.
  Lemma cle_E_lam_eta phi Gamma A B0 t :
    cle_has_ty phi Gamma t (TPi A B0) ->
    cle_tm_eq phi Gamma t (lam (app (tm_ren S t) (var 0))) (TPi A B0).
  Proof. ccase E_lam_eta. Qed.

  Global Hint Resolve cle_W_pi cle_T_lam cle_T_app cle_TE_pi cle_E_lam cle_E_app
    cle_E_app_beta cle_E_lam_eta : cle_cases.
End PiCof.

(** * The universes, their codes and lifts *)

Module UnivCof (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD)
    (Import CB : CofBaseT I D IL B BD J)
    (Import U : UnivSyntax I B) (Import UJ : UnivTyping I D B BD J U).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_W_U phi Gamma l : cle_wf_ctx phi Gamma -> cle_wf_ty phi Gamma (TU l).
  Proof. ccase W_U. Qed.
  Lemma cle_W_El phi Gamma l a : cle_has_ty phi Gamma a (TU l) -> cle_wf_ty phi Gamma (TEl a).
  Proof. ccase W_El. Qed.
  Lemma cle_T_cU phi Gamma l j :
    cle_wf_ctx phi Gamma -> j < l -> cle_has_ty phi Gamma (cU l j) (TU l).
  Proof. ccase T_cU. Qed.
  Lemma cle_T_clift phi Gamma l a :
    cle_has_ty phi Gamma a (TU l) -> cle_has_ty phi Gamma (clift a) (TU (S l)).
  Proof. ccase T_clift. Qed.
  Lemma cle_TE_El phi Gamma l a a' :
    cle_tm_eq phi Gamma a a' (TU l) -> cle_ty_eq phi Gamma (TEl a) (TEl a').
  Proof. ccase TE_El. Qed.
  Lemma cle_TE_El_U phi Gamma l j :
    cle_wf_ctx phi Gamma -> j < l -> cle_ty_eq phi Gamma (TEl (cU l j)) (TU j).
  Proof. ccase TE_El_U. Qed.
  Lemma cle_TE_El_lift phi Gamma l a :
    cle_has_ty phi Gamma a (TU l) -> cle_ty_eq phi Gamma (TEl (clift a)) (TEl a).
  Proof. ccase TE_El_lift. Qed.
  Lemma cle_E_clift phi Gamma l a a' :
    cle_tm_eq phi Gamma a a' (TU l) -> cle_tm_eq phi Gamma (clift a) (clift a') (TU (S l)).
  Proof. ccase E_clift. Qed.
  Lemma cle_E_lift_U phi Gamma l j :
    cle_wf_ctx phi Gamma -> j < l ->
    cle_tm_eq phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l)).
  Proof. ccase E_lift_U. Qed.

  Global Hint Resolve cle_W_U cle_W_El cle_T_cU cle_T_clift cle_TE_El cle_TE_El_U
    cle_TE_El_lift cle_E_clift cle_E_lift_U : cle_cases.
End UnivCof.

(** * The booleans' code *)

Module BoolCodeCof (Import I : Interval) (Import D : IntervalDefsT I)
    (Import IL : IntervalLaws I) (Import B : Base I) (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import CB : CofBaseT I D IL B BD J)
    (Import Bo : BoolSyntax I B) (Import U : UnivSyntax I B)
    (Import C : BoolCodeSyntax I B) (Import CJ : BoolCodeTyping I D B BD J Bo U C).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_T_cbool phi Gamma l : cle_wf_ctx phi Gamma -> cle_has_ty phi Gamma (cbool l) (TU l).
  Proof. ccase T_cbool. Qed.
  Lemma cle_TE_El_bool phi Gamma l :
    cle_wf_ctx phi Gamma -> cle_ty_eq phi Gamma (TEl (cbool l)) TBool.
  Proof. ccase TE_El_bool. Qed.
  Lemma cle_E_lift_bool phi Gamma l :
    cle_wf_ctx phi Gamma -> cle_tm_eq phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l)).
  Proof. ccase E_lift_bool. Qed.

  Global Hint Resolve cle_T_cbool cle_TE_El_bool cle_E_lift_bool : cle_cases.
End BoolCodeCof.

(** * Π's code *)

Module PiCodeCof (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD)
    (Import CB : CofBaseT I D IL B BD J)
    (Import P : PiSyntax I B) (Import U : UnivSyntax I B)
    (Import C : PiCodeSyntax I B) (Import CJ : PiCodeTyping I D B BD J P U C).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_T_cpi phi Gamma l a b :
    cle_has_ty phi Gamma a (TU l) -> cle_has_ty phi (TEl a :: Gamma) b (TU l) ->
    cle_has_ty phi Gamma (cpi a b) (TU l).
  Proof. ccase T_cpi. Qed.
  Lemma cle_TE_El_pi phi Gamma l a b :
    cle_has_ty phi Gamma (cpi a b) (TU l) ->
    cle_ty_eq phi Gamma (TEl (cpi a b)) (TPi (TEl a) (TEl b)).
  Proof. ccase TE_El_pi. Qed.
  Lemma cle_E_cpi phi Gamma l a a' b b' :
    cle_has_ty phi Gamma a (TU l) -> cle_tm_eq phi Gamma a a' (TU l) ->
    cle_tm_eq phi (TEl a :: Gamma) b b' (TU l) ->
    cle_tm_eq phi Gamma (cpi a b) (cpi a' b') (TU l).
  Proof. ccase E_cpi. Qed.
  Lemma cle_E_lift_pi phi Gamma l a b :
    cle_has_ty phi Gamma a (TU l) -> cle_has_ty phi (TEl a :: Gamma) b (TU l) ->
    cle_tm_eq phi Gamma (clift (cpi a b)) (cpi (clift a) (clift b)) (TU (S l)).
  Proof. ccase E_lift_pi. Qed.

  Global Hint Resolve cle_T_cpi cle_TE_El_pi cle_E_cpi cle_E_lift_pi : cle_cases.
End PiCodeCof.
