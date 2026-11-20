(** Stability of the feature pilot's judgments under the substitution
    of dimension terms: the cases of binary sums, of their code and of
    composition at a sum, one functor per former, with the
    substitution's commuting with the types of [sumrec]'s branches.

    Source: Written here, following C5's [DimStability.v]
    (CartesianTarget), its [judg_dsubst] at these formers, and its
    [TypingLaws.v], whose [ty_dsubst_sumrec_inl] and
    [ty_dsubst_sumrec_inr] these are; Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.3 (the admissible weakening, exchange
    and substitution for the dimension context, p. 436). Part (p4) of
    the reuse plan, version (ii): one module type per former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export DimStabilityBase SumTyping.

(** * Binary sums *)

Module SumDim (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import Su : SumSyntax I B) (Import SD : SumDefsT I D B BD Su)
    (Import SJ : SumTyping I D B BD J Su SD).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.

  (** Under [sumrec]'s binder, the types of its branches. *)
  Lemma ty_dsubst_sumrec_inl sigma C :
    ty_dsubst sigma (sumrec_inl_ty C) = sumrec_inl_ty (ty_dsubst sigma C).
  Proof.
    unfold sumrec_inl_ty; rewrite (ty_dsubst_subst C).
    apply ty_subst_ext; intros [|n]; cbn [scons];
      [now rewrite tm_dsubst_tinl, tm_dsubst_var | apply tm_dsubst_var].
  Qed.
  Lemma ty_dsubst_sumrec_inr sigma C :
    ty_dsubst sigma (sumrec_inr_ty C) = sumrec_inr_ty (ty_dsubst sigma C).
  Proof.
    unfold sumrec_inr_ty; rewrite (ty_dsubst_subst C).
    apply ty_subst_ext; intros [|n]; cbn [scons];
      [now rewrite tm_dsubst_tinr, tm_dsubst_var | apply tm_dsubst_var].
  Qed.

  Local Hint Rewrite ty_dsubst_TSum tm_dsubst_tinl tm_dsubst_tinr tm_dsubst_sumrec
    ty_dsubst_sumrec_inl ty_dsubst_sumrec_inr : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_W_sum phi Gamma A B0 :
    ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma B0 -> ds_wf_ty phi Gamma (TSum A B0).
  Proof. dcase W_sum. Qed.
  Lemma ds_T_inl phi Gamma A B0 t :
    ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma B0 -> ds_has_ty phi Gamma t A ->
    ds_has_ty phi Gamma (tinl t) (TSum A B0).
  Proof. dcase T_inl. Qed.
  Lemma ds_T_inr phi Gamma A B0 t :
    ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma B0 -> ds_has_ty phi Gamma t B0 ->
    ds_has_ty phi Gamma (tinr t) (TSum A B0).
  Proof. dcase T_inr. Qed.
  Lemma ds_T_sumrec phi Gamma A B0 C l r s :
    ds_wf_ty phi (TSum A B0 :: Gamma) C ->
    ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma B0 ->
    ds_has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    ds_has_ty phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    ds_has_ty phi Gamma s (TSum A B0) ->
    ds_has_ty phi Gamma (sumrec C l r s) (ty_subst1 s C).
  Proof. dcase T_sumrec. Qed.
  Lemma ds_TE_sum phi Gamma A A' B0 B0' :
    ds_ty_eq phi Gamma A A' -> ds_ty_eq phi Gamma B0 B0' ->
    ds_ty_eq phi Gamma (TSum A B0) (TSum A' B0').
  Proof. dcase TE_sum. Qed.
  Lemma ds_E_inl phi Gamma A B0 t t' :
    ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma B0 -> ds_tm_eq phi Gamma t t' A ->
    ds_tm_eq phi Gamma (tinl t) (tinl t') (TSum A B0).
  Proof. dcase E_inl. Qed.
  Lemma ds_E_inr phi Gamma A B0 t t' :
    ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma B0 -> ds_tm_eq phi Gamma t t' B0 ->
    ds_tm_eq phi Gamma (tinr t) (tinr t') (TSum A B0).
  Proof. dcase E_inr. Qed.
  Lemma ds_E_sumrec phi Gamma A B0 C C' l l' r r' s s' :
    ds_ty_eq phi (TSum A B0 :: Gamma) C C' ->
    ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma B0 ->
    ds_tm_eq phi (A :: Gamma) l l' (sumrec_inl_ty C) ->
    ds_tm_eq phi (B0 :: Gamma) r r' (sumrec_inr_ty C) ->
    ds_tm_eq phi Gamma s s' (TSum A B0) ->
    ds_tm_eq phi Gamma (sumrec C l r s) (sumrec C' l' r' s') (ty_subst1 s C).
  Proof. dcase E_sumrec. Qed.
  Lemma ds_E_sumrec_inl phi Gamma A B0 C l r t :
    ds_wf_ty phi (TSum A B0 :: Gamma) C ->
    ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma B0 ->
    ds_has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    ds_has_ty phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    ds_has_ty phi Gamma t A ->
    ds_tm_eq phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C).
  Proof. dcase E_sumrec_inl. Qed.
  Lemma ds_E_sumrec_inr phi Gamma A B0 C l r t :
    ds_wf_ty phi (TSum A B0 :: Gamma) C ->
    ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma B0 ->
    ds_has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    ds_has_ty phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    ds_has_ty phi Gamma t B0 ->
    ds_tm_eq phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C).
  Proof. dcase E_sumrec_inr. Qed.

  Global Hint Resolve ds_W_sum ds_T_inl ds_T_inr ds_T_sumrec ds_TE_sum ds_E_inl
    ds_E_inr ds_E_sumrec ds_E_sumrec_inl ds_E_sumrec_inr : ds_cases.
End SumDim.

(** * Sums' code *)

Module SumCodeDim (Import I : Interval) (Import D : IntervalDefsT I)
    (Import IL : IntervalLaws I) (Import B : Base I) (Import BD : BaseDefsT I D B)
    (Import Pr : BasePredsT I B) (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import Su : SumSyntax I B) (Import U : UnivSyntax I B)
    (Import C : SumCodeSyntax I B) (Import CJ : SumCodeTyping I D B BD J Su U C).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.
  Local Hint Rewrite ty_dsubst_TSum ty_dsubst_TU ty_dsubst_TEl tm_dsubst_clift tm_dsubst_csum
    : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_T_csum phi Gamma l a b :
    ds_has_ty phi Gamma a (TU l) -> ds_has_ty phi Gamma b (TU l) ->
    ds_has_ty phi Gamma (csum a b) (TU l).
  Proof. dcase T_csum. Qed.
  Lemma ds_TE_El_sum phi Gamma l a b :
    ds_has_ty phi Gamma (csum a b) (TU l) ->
    ds_ty_eq phi Gamma (TEl (csum a b)) (TSum (TEl a) (TEl b)).
  Proof. dcase TE_El_sum. Qed.
  Lemma ds_E_csum phi Gamma l a a' b b' :
    ds_tm_eq phi Gamma a a' (TU l) -> ds_tm_eq phi Gamma b b' (TU l) ->
    ds_tm_eq phi Gamma (csum a b) (csum a' b') (TU l).
  Proof. dcase E_csum. Qed.
  Lemma ds_E_lift_sum phi Gamma l a b :
    ds_has_ty phi Gamma a (TU l) -> ds_has_ty phi Gamma b (TU l) ->
    ds_tm_eq phi Gamma (clift (csum a b)) (csum (clift a) (clift b)) (TU (S l)).
  Proof. dcase E_lift_sum. Qed.

  Global Hint Resolve ds_T_csum ds_TE_El_sum ds_E_csum ds_E_lift_sum : ds_cases.
End SumCodeDim.

(** * Composition at a sum *)

Module KanSumDim (Import I : Interval) (Import D : IntervalDefsT I)
    (Import IL : IntervalLaws I) (Import B : Base I) (Import BD : BaseDefsT I D B)
    (Import Pr : BasePredsT I B) (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import K : KanSyntax I B) (Import Su : SumSyntax I B)
    (Import KSJ : KanSumTyping I D B BD J K Su).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.
  Local Hint Rewrite tm_dsubst_com ty_dsubst_TSum tm_dsubst_tinl tm_dsubst_tinr : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_E_com_inl phi Gamma A B0 r r' a t b t' b' :
    ds_has_ty phi Gamma (com (TSum A B0) r r' a t b) (ty_dsubst1 r' (TSum A B0)) ->
    ds_has_ty phi Gamma (com A r r' a t' b') (ty_dsubst1 r' A) ->
    ds_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinl t') (TSum A B0) ->
    ds_tm_eq phi Gamma b (tinl b') (ty_dsubst1 r (TSum A B0)) ->
    ds_tm_eq phi Gamma (com (TSum A B0) r r' a t b) (tinl (com A r r' a t' b'))
      (ty_dsubst1 r' (TSum A B0)).
  Proof. dcase E_com_inl. Qed.
  Lemma ds_E_com_inr phi Gamma A B0 r r' a t b t' b' :
    ds_has_ty phi Gamma (com (TSum A B0) r r' a t b) (ty_dsubst1 r' (TSum A B0)) ->
    ds_has_ty phi Gamma (com B0 r r' a t' b') (ty_dsubst1 r' B0) ->
    ds_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinr t') (TSum A B0) ->
    ds_tm_eq phi Gamma b (tinr b') (ty_dsubst1 r (TSum A B0)) ->
    ds_tm_eq phi Gamma (com (TSum A B0) r r' a t b) (tinr (com B0 r r' a t' b'))
      (ty_dsubst1 r' (TSum A B0)).
  Proof. dcase E_com_inr. Qed.

  Global Hint Resolve ds_E_com_inl ds_E_com_inr : ds_cases.
End KanSumDim.
