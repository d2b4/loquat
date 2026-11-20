(** Stability of the feature pilot's judgments at stage 1 under the
    renaming of term variables: the cases of Kan composition with the
    empty and split systems, of composition at the booleans and of
    composition at Π, with renaming's commuting with Π's composition.
    The cases whose premises add a cofibration or a dimension binder
    take the two facts of well-formed contexts of [RenamingBase.v] as
    hypotheses.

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

From Loquat.LibCubical.Features Require Export RenamingBase.

(** * Kan composition, the empty system and the split *)

Module KanRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import K : KanSyntax I B) (Import KJ : KanTyping I D B BD J K).
  Module Import H := RenHints I D B BD Pr L SL J RB.
  Local Hint Rewrite tm_ren_com tm_ren_abort tm_ren_tsplit : ren_eqs.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Section Cases.
  Hypotheses (Hcof : cof_stable) (Hdsh : dshift_stable).

  Lemma ren_T_com phi Gamma A r r' a t b :
    ren_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
    ren_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
    ren_has_ty phi Gamma b (ty_dsubst1 r A) ->
    ren_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
    ren_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
  Proof. rcase T_com. Qed.
  Lemma ren_T_split phi Gamma A a t b u :
    entails phi (cor a b) -> ren_wf_ty phi Gamma A ->
    ren_has_ty (a :: phi) Gamma t A -> ren_has_ty (b :: phi) Gamma u A ->
    ren_tm_eq (b :: a :: phi) Gamma t u A ->
    ren_has_ty phi Gamma (tsplit a t b u) A.
  Proof. rcase T_split. Qed.
  Lemma ren_TE_split phi Gamma A A' a b :
    entails phi (cor a b) -> ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma A' ->
    ren_ty_eq (a :: phi) Gamma A A' -> ren_ty_eq (b :: phi) Gamma A A' ->
    ren_ty_eq phi Gamma A A'.
  Proof. rcase TE_split. Qed.
  Lemma ren_E_com phi Gamma A A' r r1 r' r1' a a' t t' b b' :
    ren_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    ren_ty_eq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
    entails phi (ceq r r1) -> entails phi (ceq r' r1') ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    ren_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t t' A ->
    ren_tm_eq phi Gamma b b' (ty_dsubst1 r A) ->
    ren_tm_eq phi Gamma (com A r r' a t b) (com A' r1 r1' a' t' b') (ty_dsubst1 r' A).
  Proof. rcase E_com. Qed.
  Lemma ren_E_split phi Gamma A a a' t t' b b' u u' :
    ren_has_ty phi Gamma (tsplit a t b u) A ->
    entails (a :: phi) a' -> entails (a' :: phi) a ->
    entails (b :: phi) b' -> entails (b' :: phi) b ->
    ren_tm_eq (a :: phi) Gamma t t' A -> ren_tm_eq (b :: phi) Gamma u u' A ->
    ren_tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A.
  Proof. rcase E_split. Qed.
  End Cases.

  Lemma ren_T_abort phi Gamma A :
    entails phi cbot -> ren_wf_ty phi Gamma A -> ren_has_ty phi Gamma abort A.
  Proof. rcase T_abort. Qed.
  Lemma ren_TE_absurd phi Gamma A A' :
    entails phi cbot -> ren_wf_ty phi Gamma A -> ren_wf_ty phi Gamma A' ->
    ren_ty_eq phi Gamma A A'.
  Proof. rcase TE_absurd. Qed.
  Lemma ren_E_com_refl phi Gamma A r r' a t b :
    ren_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi (ceq r r') ->
    ren_tm_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
  Proof. rcase E_com_refl. Qed.
  Lemma ren_E_com_tube phi Gamma A r r' a t b :
    ren_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
    entails phi a ->
    ren_tm_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
  Proof. rcase E_com_tube. Qed.
  Lemma ren_E_absurd phi Gamma t A :
    entails phi cbot -> ren_has_ty phi Gamma t A -> ren_tm_eq phi Gamma t abort A.
  Proof. rcase E_absurd. Qed.
  Lemma ren_E_split_l phi Gamma A a t b u :
    ren_has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
    ren_tm_eq phi Gamma (tsplit a t b u) t A.
  Proof. rcase E_split_l. Qed.
  Lemma ren_E_split_r phi Gamma A a t b u :
    ren_has_ty phi Gamma (tsplit a t b u) A -> entails phi b ->
    ren_tm_eq phi Gamma (tsplit a t b u) u A.
  Proof. rcase E_split_r. Qed.
  Lemma ren_E_split_eta phi Gamma A a t b :
    ren_has_ty phi Gamma t A -> entails phi (cor a b) ->
    ren_tm_eq phi Gamma t (tsplit a t b t) A.
  Proof. rcase E_split_eta. Qed.

  Global Hint Resolve ren_T_com ren_T_split ren_TE_split ren_E_com ren_E_split ren_T_abort
    ren_TE_absurd ren_E_com_refl ren_E_com_tube ren_E_absurd ren_E_split_l ren_E_split_r
    ren_E_split_eta : ren_cases.
End KanRen.

(** * Composition at the booleans *)

Module KanBoolRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import K : KanSyntax I B) (Import Bo : BoolSyntax I B)
    (Import KBJ : KanBoolTyping I D B BD J K Bo).
  Module Import H := RenHints I D B BD Pr L SL J RB.
  Local Hint Rewrite tm_ren_com ty_ren_TBool tm_ren_ttrue tm_ren_tfalse : ren_eqs.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Section Cases.
  Hypotheses (Hcof : cof_stable) (Hdsh : dshift_stable).

  Lemma ren_E_com_true phi Gamma r r' a t b :
    ren_has_ty phi Gamma (com TBool r r' a t b) TBool ->
    ren_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t ttrue TBool ->
    ren_tm_eq phi Gamma b ttrue TBool ->
    ren_tm_eq phi Gamma (com TBool r r' a t b) ttrue TBool.
  Proof. rcase E_com_true. Qed.
  Lemma ren_E_com_false phi Gamma r r' a t b :
    ren_has_ty phi Gamma (com TBool r r' a t b) TBool ->
    ren_tm_eq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t tfalse TBool ->
    ren_tm_eq phi Gamma b tfalse TBool ->
    ren_tm_eq phi Gamma (com TBool r r' a t b) tfalse TBool.
  Proof. rcase E_com_false. Qed.
  End Cases.

  Global Hint Resolve ren_E_com_true ren_E_com_false : ren_cases.
End KanBoolRen.

(** * Composition at Π: renaming commutes with Π's composition *)

Module KanPiRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J)
    (Import K : KanSyntax I B) (Import KD : KanDefsT I D B K) (Import P : PiSyntax I B)
    (Import KPD : KanPiDefsT I D B BD K KD P) (Import KPJ : KanPiTyping I D B BD J K KD P KPD).
  Module Import H := RenHints I D B BD Pr L SL J RB.

  (** Under Π's binder, the body's instance at a term. *)
  Lemma ty_ren_up_subst xi u C :
    ty_ren (up_ren xi) (ty_subst (scons u (fun n => var (S n))) C)
    = ty_subst (scons (tm_ren (up_ren xi) u) (fun n => var (S n))) (ty_ren (up_ren xi) C).
  Proof.
    rewrite (ty_ren_subst C), (ty_subst_ren C).
    apply ty_subst_ext; intros [|n]; cbn; [reflexivity | now rewrite tm_ren_var].
  Qed.

  Lemma tm_ren_com_pi xi A B0 r r' a t b :
    tm_ren xi (com_pi A B0 r r' a t b)
    = com_pi (ty_ren xi A) (ty_ren (up_ren xi) B0) r r' a (tm_ren xi t) (tm_ren xi b).
  Proof.
    unfold com_pi, fill, coe; cbv zeta.
    rewrite tm_ren_lam, tm_ren_com, ty_ren_up_subst, !tm_ren_app, !tm_ren_com,
      !tm_ren_up_shift, !ty_ren_up_shift, ty_ren_dsubst, tm_ren_dsubst, tm_ren_dsubst,
      tm_ren_abort, tm_ren_var, ty_ren_up_shift.
    reflexivity.
  Qed.

  Local Hint Rewrite tm_ren_com ty_ren_TPi tm_ren_com_pi : ren_eqs.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Lemma ren_E_com_pi phi Gamma A B0 r r' a t b :
    ren_has_ty phi Gamma (com (TPi A B0) r r' a t b) (ty_dsubst1 r' (TPi A B0)) ->
    ren_tm_eq phi Gamma (com (TPi A B0) r r' a t b) (com_pi A B0 r r' a t b)
      (ty_dsubst1 r' (TPi A B0)).
  Proof. rcase E_com_pi. Qed.

  Global Hint Resolve ren_E_com_pi : ren_cases.
End KanPiRen.
