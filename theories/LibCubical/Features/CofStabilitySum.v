(** Stability of the feature pilot's judgments under a change of the
    context of cofibrations: the cases of binary sums, of their code and
    of composition at a sum, one functor per former.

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

From Loquat.LibCubical.Features Require Export CofStabilityBase SumTyping.

(** * Binary sums *)

Module SumCof (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD)
    (Import CB : CofBaseT I D IL B BD J)
    (Import Su : SumSyntax I B) (Import SD : SumDefsT I D B BD Su)
    (Import SJ : SumTyping I D B BD J Su SD).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_W_sum phi Gamma A B0 :
    cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma B0 -> cle_wf_ty phi Gamma (TSum A B0).
  Proof. ccase W_sum. Qed.
  Lemma cle_T_inl phi Gamma A B0 t :
    cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma B0 -> cle_has_ty phi Gamma t A ->
    cle_has_ty phi Gamma (tinl t) (TSum A B0).
  Proof. ccase T_inl. Qed.
  Lemma cle_T_inr phi Gamma A B0 t :
    cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma B0 -> cle_has_ty phi Gamma t B0 ->
    cle_has_ty phi Gamma (tinr t) (TSum A B0).
  Proof. ccase T_inr. Qed.
  Lemma cle_T_sumrec phi Gamma A B0 C l r s :
    cle_wf_ty phi (TSum A B0 :: Gamma) C ->
    cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma B0 ->
    cle_has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    cle_has_ty phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    cle_has_ty phi Gamma s (TSum A B0) ->
    cle_has_ty phi Gamma (sumrec C l r s) (ty_subst1 s C).
  Proof. ccase T_sumrec. Qed.
  Lemma cle_TE_sum phi Gamma A A' B0 B0' :
    cle_ty_eq phi Gamma A A' -> cle_ty_eq phi Gamma B0 B0' ->
    cle_ty_eq phi Gamma (TSum A B0) (TSum A' B0').
  Proof. ccase TE_sum. Qed.
  Lemma cle_E_inl phi Gamma A B0 t t' :
    cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma B0 -> cle_tm_eq phi Gamma t t' A ->
    cle_tm_eq phi Gamma (tinl t) (tinl t') (TSum A B0).
  Proof. ccase E_inl. Qed.
  Lemma cle_E_inr phi Gamma A B0 t t' :
    cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma B0 -> cle_tm_eq phi Gamma t t' B0 ->
    cle_tm_eq phi Gamma (tinr t) (tinr t') (TSum A B0).
  Proof. ccase E_inr. Qed.
  Lemma cle_E_sumrec phi Gamma A B0 C C' l l' r r' s s' :
    cle_ty_eq phi (TSum A B0 :: Gamma) C C' ->
    cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma B0 ->
    cle_tm_eq phi (A :: Gamma) l l' (sumrec_inl_ty C) ->
    cle_tm_eq phi (B0 :: Gamma) r r' (sumrec_inr_ty C) ->
    cle_tm_eq phi Gamma s s' (TSum A B0) ->
    cle_tm_eq phi Gamma (sumrec C l r s) (sumrec C' l' r' s') (ty_subst1 s C).
  Proof. ccase E_sumrec. Qed.
  Lemma cle_E_sumrec_inl phi Gamma A B0 C l r t :
    cle_wf_ty phi (TSum A B0 :: Gamma) C ->
    cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma B0 ->
    cle_has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    cle_has_ty phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    cle_has_ty phi Gamma t A ->
    cle_tm_eq phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C).
  Proof. ccase E_sumrec_inl. Qed.
  Lemma cle_E_sumrec_inr phi Gamma A B0 C l r t :
    cle_wf_ty phi (TSum A B0 :: Gamma) C ->
    cle_wf_ty phi Gamma A -> cle_wf_ty phi Gamma B0 ->
    cle_has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    cle_has_ty phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    cle_has_ty phi Gamma t B0 ->
    cle_tm_eq phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C).
  Proof. ccase E_sumrec_inr. Qed.

  Global Hint Resolve cle_W_sum cle_T_inl cle_T_inr cle_T_sumrec cle_TE_sum cle_E_inl
    cle_E_inr cle_E_sumrec cle_E_sumrec_inl cle_E_sumrec_inr : cle_cases.
End SumCof.

(** * Sums' code *)

Module SumCodeCof (Import I : Interval) (Import D : IntervalDefsT I)
    (Import IL : IntervalLaws I) (Import B : Base I) (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import CB : CofBaseT I D IL B BD J)
    (Import Su : SumSyntax I B) (Import U : UnivSyntax I B)
    (Import C : SumCodeSyntax I B) (Import CJ : SumCodeTyping I D B BD J Su U C).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_T_csum phi Gamma l a b :
    cle_has_ty phi Gamma a (TU l) -> cle_has_ty phi Gamma b (TU l) ->
    cle_has_ty phi Gamma (csum a b) (TU l).
  Proof. ccase T_csum. Qed.
  Lemma cle_TE_El_sum phi Gamma l a b :
    cle_has_ty phi Gamma (csum a b) (TU l) ->
    cle_ty_eq phi Gamma (TEl (csum a b)) (TSum (TEl a) (TEl b)).
  Proof. ccase TE_El_sum. Qed.
  Lemma cle_E_csum phi Gamma l a a' b b' :
    cle_tm_eq phi Gamma a a' (TU l) -> cle_tm_eq phi Gamma b b' (TU l) ->
    cle_tm_eq phi Gamma (csum a b) (csum a' b') (TU l).
  Proof. ccase E_csum. Qed.
  Lemma cle_E_lift_sum phi Gamma l a b :
    cle_has_ty phi Gamma a (TU l) -> cle_has_ty phi Gamma b (TU l) ->
    cle_tm_eq phi Gamma (clift (csum a b)) (csum (clift a) (clift b)) (TU (S l)).
  Proof. ccase E_lift_sum. Qed.

  Global Hint Resolve cle_T_csum cle_TE_El_sum cle_E_csum cle_E_lift_sum : cle_cases.
End SumCodeCof.

(** * Composition at a sum *)

Module KanSumCof (Import I : Interval) (Import D : IntervalDefsT I)
    (Import IL : IntervalLaws I) (Import B : Base I) (Import BD : BaseDefsT I D B)
    (Import J : BaseTyping I D B BD) (Import CB : CofBaseT I D IL B BD J)
    (Import K : KanSyntax I B) (Import Su : SumSyntax I B)
    (Import KSJ : KanSumTyping I D B BD J K Su).
  Module Import H := CofHints I D IL B BD J CB.

  Lemma cle_E_com_inl phi Gamma A B0 r r' a t b t' b' :
    cle_has_ty phi Gamma (com (TSum A B0) r r' a t b) (ty_dsubst1 r' (TSum A B0)) ->
    cle_has_ty phi Gamma (com A r r' a t' b') (ty_dsubst1 r' A) ->
    cle_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinl t') (TSum A B0) ->
    cle_tm_eq phi Gamma b (tinl b') (ty_dsubst1 r (TSum A B0)) ->
    cle_tm_eq phi Gamma (com (TSum A B0) r r' a t b) (tinl (com A r r' a t' b'))
      (ty_dsubst1 r' (TSum A B0)).
  Proof. ccase E_com_inl. Qed.
  Lemma cle_E_com_inr phi Gamma A B0 r r' a t b t' b' :
    cle_has_ty phi Gamma (com (TSum A B0) r r' a t b) (ty_dsubst1 r' (TSum A B0)) ->
    cle_has_ty phi Gamma (com B0 r r' a t' b') (ty_dsubst1 r' B0) ->
    cle_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinr t') (TSum A B0) ->
    cle_tm_eq phi Gamma b (tinr b') (ty_dsubst1 r (TSum A B0)) ->
    cle_tm_eq phi Gamma (com (TSum A B0) r r' a t b) (tinr (com B0 r r' a t' b'))
      (ty_dsubst1 r' (TSum A B0)).
  Proof. ccase E_com_inr. Qed.

  Global Hint Resolve cle_E_com_inl cle_E_com_inr : cle_cases.
End KanSumCof.
