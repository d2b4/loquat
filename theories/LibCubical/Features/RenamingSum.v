(** Stability of the feature pilot's judgments under the renaming of
    term variables: the cases of binary sums, of their code and of
    composition at a sum, one functor per former, with renaming's
    commuting with the types of [sumrec]'s branches. Composition's
    cases take the two facts of well-formed contexts of
    [RenamingBase.v] as hypotheses.

    Source: Written here, following C5's [Renaming.v] (CartesianTarget),
    its [judg_ren] at these formers, and its [TypingLaws.v], whose
    [ty_ren_sumrec_inl] and [ty_ren_sumrec_inr] these are. Part (p4) of
    the reuse plan, version (ii): one module type per former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export RenamingBase SumTyping.

(** * Binary sums *)

Module SumRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import Su : SumSyntax I B) (Import SD : SumDefsT I D B BD Su)
    (Import SJ : SumTyping I D B BD J Su SD).
  Module Import H := RenHints I D B BD Pr L SL J RB.

  (** Under [sumrec]'s binder, the types of its branches. *)
  Lemma ty_ren_sumrec_inl xi C :
    ty_ren (up_ren xi) (sumrec_inl_ty C) = sumrec_inl_ty (ty_ren (up_ren xi) C).
  Proof.
    unfold sumrec_inl_ty; rewrite (ty_ren_subst C), (ty_subst_ren C).
    apply ty_subst_ext; intros [|n]; cbn;
      [now rewrite tm_ren_tinl, tm_ren_var | now rewrite tm_ren_var].
  Qed.
  Lemma ty_ren_sumrec_inr xi C :
    ty_ren (up_ren xi) (sumrec_inr_ty C) = sumrec_inr_ty (ty_ren (up_ren xi) C).
  Proof.
    unfold sumrec_inr_ty; rewrite (ty_ren_subst C), (ty_subst_ren C).
    apply ty_subst_ext; intros [|n]; cbn;
      [now rewrite tm_ren_tinr, tm_ren_var | now rewrite tm_ren_var].
  Qed.

  Local Hint Rewrite ty_ren_TSum tm_ren_tinl tm_ren_tinr tm_ren_sumrec ty_ren_sumrec_inl
    ty_ren_sumrec_inr : ren_eqs.
  Local Hint Resolve W_sum : ren_hints.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Lemma ren_W_sum phi Gamma A B0 :
    ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma B0 -> ren_wf_ty phi Gamma (TSum A B0).
  Proof. rcase W_sum. Qed.
  Lemma ren_T_inl phi Gamma A B0 t :
    ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma B0 -> ren_has_ty phi Gamma t A ->
    ren_has_ty phi Gamma (tinl t) (TSum A B0).
  Proof. rcase T_inl. Qed.
  Lemma ren_T_inr phi Gamma A B0 t :
    ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma B0 -> ren_has_ty phi Gamma t B0 ->
    ren_has_ty phi Gamma (tinr t) (TSum A B0).
  Proof. rcase T_inr. Qed.
  Lemma ren_T_sumrec phi Gamma A B0 C l r s :
    ren_wf_ty phi (TSum A B0 :: Gamma) C ->
    ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma B0 ->
    ren_has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    ren_has_ty phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    ren_has_ty phi Gamma s (TSum A B0) ->
    ren_has_ty phi Gamma (sumrec C l r s) (ty_subst1 s C).
  Proof. rcase T_sumrec. Qed.
  Lemma ren_TE_sum phi Gamma A A' B0 B0' :
    ren_ty_eq phi Gamma A A' -> ren_ty_eq phi Gamma B0 B0' ->
    ren_ty_eq phi Gamma (TSum A B0) (TSum A' B0').
  Proof. rcase TE_sum. Qed.
  Lemma ren_E_inl phi Gamma A B0 t t' :
    ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma B0 -> ren_tm_eq phi Gamma t t' A ->
    ren_tm_eq phi Gamma (tinl t) (tinl t') (TSum A B0).
  Proof. rcase E_inl. Qed.
  Lemma ren_E_inr phi Gamma A B0 t t' :
    ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma B0 -> ren_tm_eq phi Gamma t t' B0 ->
    ren_tm_eq phi Gamma (tinr t) (tinr t') (TSum A B0).
  Proof. rcase E_inr. Qed.
  Lemma ren_E_sumrec phi Gamma A B0 C C' l l' r r' s s' :
    ren_ty_eq phi (TSum A B0 :: Gamma) C C' ->
    ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma B0 ->
    ren_tm_eq phi (A :: Gamma) l l' (sumrec_inl_ty C) ->
    ren_tm_eq phi (B0 :: Gamma) r r' (sumrec_inr_ty C) ->
    ren_tm_eq phi Gamma s s' (TSum A B0) ->
    ren_tm_eq phi Gamma (sumrec C l r s) (sumrec C' l' r' s') (ty_subst1 s C).
  Proof. rcase E_sumrec. Qed.
  Lemma ren_E_sumrec_inl phi Gamma A B0 C l r t :
    ren_wf_ty phi (TSum A B0 :: Gamma) C ->
    ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma B0 ->
    ren_has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    ren_has_ty phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    ren_has_ty phi Gamma t A ->
    ren_tm_eq phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C).
  Proof. rcase E_sumrec_inl. Qed.
  Lemma ren_E_sumrec_inr phi Gamma A B0 C l r t :
    ren_wf_ty phi (TSum A B0 :: Gamma) C ->
    ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma B0 ->
    ren_has_ty phi (A :: Gamma) l (sumrec_inl_ty C) ->
    ren_has_ty phi (B0 :: Gamma) r (sumrec_inr_ty C) ->
    ren_has_ty phi Gamma t B0 ->
    ren_tm_eq phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C).
  Proof. rcase E_sumrec_inr. Qed.

  Global Hint Resolve ren_W_sum ren_T_inl ren_T_inr ren_T_sumrec ren_TE_sum ren_E_inl
    ren_E_inr ren_E_sumrec ren_E_sumrec_inl ren_E_sumrec_inr : ren_cases.
End SumRen.

(** * Sums' code *)

Module SumCodeRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import Su : SumSyntax I B) (Import U : UnivSyntax I B)
    (Import C : SumCodeSyntax I B) (Import CJ : SumCodeTyping I D B BD J Su U C).
  Module Import H := RenHints I D B BD Pr L SL J RB.
  Local Hint Rewrite ty_ren_TSum ty_ren_TU ty_ren_TEl tm_ren_clift tm_ren_csum : ren_eqs.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Lemma ren_T_csum phi Gamma l a b :
    ren_has_ty phi Gamma a (TU l) -> ren_has_ty phi Gamma b (TU l) ->
    ren_has_ty phi Gamma (csum a b) (TU l).
  Proof. rcase T_csum. Qed.
  Lemma ren_TE_El_sum phi Gamma l a b :
    ren_has_ty phi Gamma (csum a b) (TU l) ->
    ren_ty_eq phi Gamma (TEl (csum a b)) (TSum (TEl a) (TEl b)).
  Proof. rcase TE_El_sum. Qed.
  Lemma ren_E_csum phi Gamma l a a' b b' :
    ren_tm_eq phi Gamma a a' (TU l) -> ren_tm_eq phi Gamma b b' (TU l) ->
    ren_tm_eq phi Gamma (csum a b) (csum a' b') (TU l).
  Proof. rcase E_csum. Qed.
  Lemma ren_E_lift_sum phi Gamma l a b :
    ren_has_ty phi Gamma a (TU l) -> ren_has_ty phi Gamma b (TU l) ->
    ren_tm_eq phi Gamma (clift (csum a b)) (csum (clift a) (clift b)) (TU (S l)).
  Proof. rcase E_lift_sum. Qed.

  Global Hint Resolve ren_T_csum ren_TE_El_sum ren_E_csum ren_E_lift_sum : ren_cases.
End SumCodeRen.

(** * Composition at a sum *)

Module KanSumRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import K : KanSyntax I B) (Import Su : SumSyntax I B)
    (Import KSJ : KanSumTyping I D B BD J K Su).
  Module Import H := RenHints I D B BD Pr L SL J RB.
  Local Hint Rewrite tm_ren_com ty_ren_TSum tm_ren_tinl tm_ren_tinr : ren_eqs.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Section Cases.
  Hypotheses (Hcof : cof_stable) (Hdsh : dshift_stable).

  Lemma ren_E_com_inl phi Gamma A B0 r r' a t b t' b' :
    ren_has_ty phi Gamma (com (TSum A B0) r r' a t b) (ty_dsubst1 r' (TSum A B0)) ->
    ren_has_ty phi Gamma (com A r r' a t' b') (ty_dsubst1 r' A) ->
    ren_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinl t') (TSum A B0) ->
    ren_tm_eq phi Gamma b (tinl b') (ty_dsubst1 r (TSum A B0)) ->
    ren_tm_eq phi Gamma (com (TSum A B0) r r' a t b) (tinl (com A r r' a t' b'))
      (ty_dsubst1 r' (TSum A B0)).
  Proof. rcase E_com_inl. Qed.
  Lemma ren_E_com_inr phi Gamma A B0 r r' a t b t' b' :
    ren_has_ty phi Gamma (com (TSum A B0) r r' a t b) (ty_dsubst1 r' (TSum A B0)) ->
    ren_has_ty phi Gamma (com B0 r r' a t' b') (ty_dsubst1 r' B0) ->
    ren_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinr t') (TSum A B0) ->
    ren_tm_eq phi Gamma b (tinr b') (ty_dsubst1 r (TSum A B0)) ->
    ren_tm_eq phi Gamma (com (TSum A B0) r r' a t b) (tinr (com B0 r r' a t' b'))
      (ty_dsubst1 r' (TSum A B0)).
  Proof. rcase E_com_inr. Qed.
  End Cases.

  Global Hint Resolve ren_E_com_inl ren_E_com_inr : ren_cases.
End KanSumRen.
