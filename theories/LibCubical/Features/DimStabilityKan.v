(** Stability of the feature pilot's judgments at stage 1 under the
    substitution of dimension terms: the cases of Kan composition with
    the empty and split systems, of composition at the booleans and of
    composition at Π, one functor per former, with the substitution's
    commuting with filling and with Π's composition.

    Source: Written here, following C5's [DimStability.v]
    (CartesianTarget), its [judg_dsubst] at these formers, and its
    [ComLaws.v], whose [tm_dsubst_fill] and [tm_dsubst_com_pi] these
    are; Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.3
    (the admissible weakening, exchange and substitution for the
    dimension context, p. 436). Part (p4) of the reuse plan, version
    (ii): one module type per former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export DimStabilityBase.

(** * Kan composition, the empty system and the split *)

Module KanDim (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import K : KanSyntax I B) (Import KJ : KanTyping I D B BD J K).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.
  Local Hint Rewrite tm_dsubst_com tm_dsubst_abort tm_dsubst_tsplit : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_T_com phi Gamma A r r' a t b :
    ds_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    ds_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    ds_has_ty phi Gamma b (ty_dsubst1 r A) ->
    ds_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    ds_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Proof. dcase T_com. Qed.
  Lemma ds_T_abort phi Gamma A :
    entails phi cbot -> ds_wf_ty phi Gamma A -> ds_has_ty phi Gamma abort A.
  Proof. dcase T_abort. Qed.
  Lemma ds_T_split phi Gamma A a t b u :
    entails phi (cor a b) -> ds_wf_ty phi Gamma A ->
    ds_has_ty (a :: phi) Gamma t A -> ds_has_ty (b :: phi) Gamma u A ->
    ds_tm_eq (b :: a :: phi) Gamma t u A ->
    ds_has_ty phi Gamma (tsplit a t b u) A.
  Proof. dcase T_split. Qed.
  Lemma ds_TE_absurd phi Gamma A A' :
    entails phi cbot -> ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma A' ->
    ds_ty_eq phi Gamma A A'.
  Proof. dcase TE_absurd. Qed.
  Lemma ds_TE_split phi Gamma A A' a b :
    entails phi (cor a b) -> ds_wf_ty phi Gamma A -> ds_wf_ty phi Gamma A' ->
    ds_ty_eq (a :: phi) Gamma A A' -> ds_ty_eq (b :: phi) Gamma A A' ->
    ds_ty_eq phi Gamma A A'.
  Proof. dcase TE_split. Qed.
  Lemma ds_E_com phi Gamma A A' r r1 r' r1' a a' t t' b b' :
    ds_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    ds_ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    ds_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
    ds_tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
    ds_tm_eq phi Gamma (com A r r' a t b) (com A' r1 r1' a' t' b') (ty_dsubst1 r' A).
  Proof. dcase E_com. Qed.
  Lemma ds_E_split phi Gamma A a a' t t' b b' u u' :
    ds_has_ty phi Gamma (tsplit a t b u) A ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    entails (b :: phi) b' -> entails (b' :: phi) b ->
    ds_tm_eq (a :: phi) Gamma t t' A -> ds_tm_eq (b :: phi) Gamma u u' A ->
    ds_tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A.
  Proof. dcase E_split. Qed.
  Lemma ds_E_com_refl phi Gamma A r r' a t b :
    ds_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi (ceq r r') ->
    ds_tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
  Proof. dcase E_com_refl. Qed.
  Lemma ds_E_com_tube phi Gamma A r r' a t b :
    ds_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi a ->
    ds_tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
  Proof. dcase E_com_tube. Qed.
  Lemma ds_E_absurd phi Gamma t A :
    entails phi cbot -> ds_has_ty phi Gamma t A -> ds_tm_eq phi Gamma t abort A.
  Proof. dcase E_absurd. Qed.
  Lemma ds_E_split_l phi Gamma A a t b u :
    ds_has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    ds_tm_eq phi Gamma (tsplit a t b u) t A.
  Proof. dcase E_split_l. Qed.
  Lemma ds_E_split_r phi Gamma A a t b u :
    ds_has_ty phi Gamma (tsplit a t b u) A -> entails phi b ->
    ds_tm_eq phi Gamma (tsplit a t b u) u A.
  Proof. dcase E_split_r. Qed.
  Lemma ds_E_split_eta phi Gamma A a t b :
    ds_has_ty phi Gamma t A -> entails phi (cor a b) ->
    ds_tm_eq phi Gamma t (tsplit a t b t) A.
  Proof. dcase E_split_eta. Qed.

  Global Hint Resolve ds_T_com ds_T_abort ds_T_split ds_TE_absurd ds_TE_split ds_E_com
    ds_E_split ds_E_com_refl ds_E_com_tube ds_E_absurd ds_E_split_l ds_E_split_r
    ds_E_split_eta : ds_cases.
End KanDim.

(** * Composition at the booleans *)

Module KanBoolDim (Import I : Interval) (Import D : IntervalDefsT I)
    (Import IL : IntervalLaws I) (Import B : Base I) (Import BD : BaseDefsT I D B)
    (Import Pr : BasePredsT I B) (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import K : KanSyntax I B) (Import Bo : BoolSyntax I B)
    (Import KBJ : KanBoolTyping I D B BD J K Bo).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.
  Local Hint Rewrite tm_dsubst_com ty_dsubst_TBool tm_dsubst_ttrue tm_dsubst_tfalse : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_E_com_true phi Gamma r r' a t b :
    ds_has_ty phi Gamma (com TBool r r' a t b) TBool ->
    ds_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t ttrue TBool ->
    ds_tm_eq phi Gamma b ttrue TBool ->
    ds_tm_eq phi Gamma (com TBool r r' a t b) ttrue TBool.
  Proof. dcase E_com_true. Qed.
  Lemma ds_E_com_false phi Gamma r r' a t b :
    ds_has_ty phi Gamma (com TBool r r' a t b) TBool ->
    ds_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tfalse TBool ->
    ds_tm_eq phi Gamma b tfalse TBool ->
    ds_tm_eq phi Gamma (com TBool r r' a t b) tfalse TBool.
  Proof. dcase E_com_false. Qed.

  Global Hint Resolve ds_E_com_true ds_E_com_false : ds_cases.
End KanBoolDim.

(** * Composition at Π: the substitution commutes with Π's composition *)

Module KanPiDim (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J)
    (Import K : KanSyntax I B) (Import KD : KanDefsT I D B K) (Import P : PiSyntax I B)
    (Import KPD : KanPiDefsT I D B BD K KD P) (Import KPJ : KanPiTyping I D B BD J K KD P KPD).
  Module Import H := DimHints I D IL B BD Pr L SL J DB.

  (** Past two dimension binders, the substitution lifted twice, then
      the shift under one, is the shift under one, then the substitution
      lifted once. *)
  Lemma dup_dup_shift sigma n :
    dsubst (dup (dup sigma)) (dup dshift n) = dsubst (dup dshift) (dup sigma n).
  Proof. rewrite !dup_comp; apply dup_ext; intros m; apply dup_shift. Qed.

  Lemma tm_dsubst_fill sigma A r a t b :
    tm_dsubst (dup sigma) (fill A r a t b)
    = fill (ty_dsubst (dup sigma) A) (dsubst sigma r) (csubst sigma a)
        (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
  Proof.
    unfold fill, dshift_dim; rewrite tm_dsubst_com, csubst_up_shift, dsubst_dvar, dup_0.
    rewrite (ty_dsubst_comp A), (ty_dsubst_comp A), (tm_dsubst_comp t), (tm_dsubst_comp t),
      (tm_dsubst_comp b), (tm_dsubst_comp b), !dsubst_comp.
    rewrite (ty_dsubst_ext A _ _ (dup_dup_shift sigma)),
      (tm_dsubst_ext t _ _ (dup_dup_shift sigma)),
      (tm_dsubst_ext b _ _ (dup_shift sigma)),
      (dsubst_ext _ _ r (dup_shift sigma)).
    reflexivity.
  Qed.

  Lemma tm_dsubst_com_pi sigma A B0 r r' a t b :
    tm_dsubst sigma (com_pi A B0 r r' a t b)
    = com_pi (ty_dsubst (dup sigma) A) (ty_dsubst (dup sigma) B0) (dsubst sigma r)
        (dsubst sigma r') (csubst sigma a) (tm_dsubst (dup sigma) t) (tm_dsubst sigma b).
  Proof.
    unfold com_pi, coe; cbv zeta.
    rewrite tm_dsubst_lam, tm_dsubst_com, (ty_dsubst_subst B0), !tm_dsubst_app, tm_dsubst_com,
      tm_dsubst_fill, !tm_dsubst_ren_comm, !ty_dsubst_ren_comm, tm_dsubst_abort, tm_dsubst_var,
      csubst_cbot.
    do 2 f_equal.
    apply ty_subst_ext; intros [|n]; cbn [scons]; [| apply tm_dsubst_var].
    now rewrite tm_dsubst_fill, ty_dsubst_ren_comm, csubst_cbot, tm_dsubst_abort,
      tm_dsubst_var.
  Qed.

  Local Hint Rewrite tm_dsubst_com ty_dsubst_TPi tm_dsubst_com_pi : ds_eqs.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_E_com_pi phi Gamma A B0 r r' a t b :
    ds_has_ty phi Gamma (com (TPi A B0) r r' a t b) (ty_dsubst1 r' (TPi A B0)) ->
    ds_tm_eq phi Gamma (com (TPi A B0) r r' a t b) (com_pi A B0 r r' a t b)
      (ty_dsubst1 r' (TPi A B0)).
  Proof. dcase E_com_pi. Qed.

  Global Hint Resolve ds_E_com_pi : ds_cases.
End KanPiDim.
