(** Stability of the feature pilot's judgments at stage 1 under the
    renaming of term variables, the base's part: [ren_ok ξ Γ Δ], its
    laws at a binder, at weakening and past a dimension binder, the
    renaming equations of the typing rules' single substitutions, read
    from the product's laws of substitution, the four judgments'
    statements of stability (a rule's conclusion holds of its renaming
    in any well-formed context into which the renaming maps its context,
    given that each of its premises does), the tactic of each former's
    cases, and the cases of the base's rules. A product's induction over
    its judgments assembles the cases of every former.
    Two facts of well-formed contexts are stated here, which Kan
    composition's cases take as hypotheses: a context stays well formed
    under one more cofibration and past a dimension binder. C5 takes
    them from its stability under cofibrations and dimension
    substitutions ([CofStability.v], [DimStability.v]), which the pilot
    does not state, so a product's renaming takes them as hypotheses
    too.

    Source: Written here, following C5's [Renaming.v] (CartesianTarget),
    its [judg_ren] at these formers, and [ren_ok] and its laws of
    LibCubical's [ContextLaws.v]; Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.6 (the admissible weakening and exchange
    of term variables, p. 441).
    Part (p4) of the reuse plan, version (ii): one module type per
    former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibCubical.Features Require Export Typing.

(** * The laws a product proves that the cases read

    Their names are those of a product's laws, so that its modules of
    laws are these module types' rows as they stand. *)

Module Type RenLawsT (Import I : Interval) (Import B : Base I) (Import Pr : BasePredsT I B).
  Parameter Inline ty_ren_ext : forall A, ren_ext_ty A.
  Parameter Inline tm_ren_ext : forall t, ren_ext_tm t.
  Parameter Inline ty_ren_comp : forall A, ren_comp_ty A.
  Parameter Inline tm_ren_comp : forall t, ren_comp_tm t.
  Parameter Inline ty_dsubst_ren : forall A, dsubst_ren_ty A.
  Parameter Inline tm_dsubst_ren : forall t, dsubst_ren_tm t.
End RenLawsT.

Module Type SubstRenLawsT (Import I : Interval) (Import B : Base I)
    (Import Pr : BasePredsT I B).
  Parameter Inline ty_subst_ext : forall A, subst_ext_ty A.
  Parameter Inline tm_subst_ext : forall t, subst_ext_tm t.
  Parameter Inline ty_subst_ren : forall A, subst_ren_ty A.
  Parameter Inline tm_subst_ren : forall t, subst_ren_tm t.
  Parameter Inline ty_ren_subst : forall A, ren_subst_ty A.
  Parameter Inline tm_ren_subst : forall t, ren_subst_tm t.
End SubstRenLawsT.

(** * The tactic of a case

    Unfold the statements of stability; instantiate the hypothesis of
    each premise at the renaming and the target context, lifted past
    the premise's binder or past its dimension binder; rewrite with the
    renaming equations of [ren_eqs]; apply the rule, and close its
    premises with the hypotheses, the hypotheses of the two facts of
    contexts and the hints of [ren_hints]. *)

Create HintDb ren_motives.
Create HintDb ren_eqs.
Create HintDb ren_hints.
Create HintDb ren_cases.

Ltac rcase_with ok_up ok_dshift R :=
  intros; autounfold with ren_motives in *;
  let xi := fresh "xi" in let Delta := fresh "Delta" in
  let Hxi := fresh "Hxi" in let HD := fresh "HD" in
  intros xi Delta Hxi HD;
  repeat match goal with
  | IH : forall x : nat -> nat, _ |- _ =>
      first [ specialize (IH xi Delta Hxi)
            | specialize (IH xi _ (ok_dshift _ _ _ Hxi))
            | specialize (IH (up_ren xi) _ (ok_up _ _ _ _ Hxi)) ];
      try specialize (IH HD)
  end;
  autorewrite with ren_eqs in *;
  eapply R; eauto with ren_hints.

(** * The base *)

Module RenBase (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD).

  (** [ren_ok ξ Γ Δ]: [ξ] maps each variable of [Γ] to one of [Δ] of the
      renamed type. *)
  Definition ren_ok (xi : nat -> nat) (Gamma Delta : list ty) : Prop :=
    forall n A, in_ctx Gamma n A -> in_ctx Delta (xi n) (ty_ren xi A).

  Lemma up_ren_0 xi : up_ren xi 0 = 0.
  Proof. reflexivity. Qed.

  Lemma ty_ren_up_shift xi A : ty_ren (up_ren xi) (ty_ren S A) = ty_ren S (ty_ren xi A).
  Proof.
    rewrite (ty_ren_comp A), (ty_ren_comp A); apply ty_ren_ext; reflexivity.
  Qed.

  Lemma tm_ren_up_shift xi t : tm_ren (up_ren xi) (tm_ren S t) = tm_ren S (tm_ren xi t).
  Proof.
    rewrite (tm_ren_comp t), (tm_ren_comp t); apply tm_ren_ext; reflexivity.
  Qed.

  Lemma ty_ren_dsubst xi sigma A :
    ty_ren xi (ty_dsubst sigma A) = ty_dsubst sigma (ty_ren xi A).
  Proof. symmetry; apply ty_dsubst_ren. Qed.

  Lemma tm_ren_dsubst xi sigma t :
    tm_ren xi (tm_dsubst sigma t) = tm_dsubst sigma (tm_ren xi t).
  Proof. symmetry; apply tm_dsubst_ren. Qed.

  Lemma ty_ren_subst1 xi u C :
    ty_ren xi (ty_subst1 u C) = ty_subst1 (tm_ren xi u) (ty_ren (up_ren xi) C).
  Proof.
    unfold ty_subst1; rewrite (ty_ren_subst C), (ty_subst_ren C).
    apply ty_subst_ext; intros [|n]; cbn; [reflexivity | apply tm_ren_var].
  Qed.

  Lemma tm_ren_subst1 xi u t :
    tm_ren xi (tm_subst1 u t) = tm_subst1 (tm_ren xi u) (tm_ren (up_ren xi) t).
  Proof.
    unfold tm_subst1; rewrite (tm_ren_subst t), (tm_subst_ren t).
    apply tm_subst_ext; intros [|n]; cbn; [reflexivity | apply tm_ren_var].
  Qed.

  Lemma ty_ren_dsubst1 xi r A : ty_ren xi (ty_dsubst1 r A) = ty_dsubst1 r (ty_ren xi A).
  Proof. apply ty_ren_dsubst. Qed.

  Lemma tm_ren_dsubst1 xi r t : tm_ren xi (tm_dsubst1 r t) = tm_dsubst1 r (tm_ren xi t).
  Proof. apply tm_ren_dsubst. Qed.

  Lemma ty_ren_dshift xi A : ty_ren xi (ty_dshift A) = ty_dshift (ty_ren xi A).
  Proof. apply ty_ren_dsubst. Qed.

  Lemma ren_ok_up xi Gamma Delta A :
    ren_ok xi Gamma Delta -> ren_ok (up_ren xi) (A :: Gamma) (ty_ren xi A :: Delta).
  Proof.
    intros H n B Hn; inversion Hn; subst; cbn [up_ren]; rewrite ty_ren_up_shift;
      constructor; auto.
  Qed.

  Lemma ren_ok_shift Gamma B : ren_ok S Gamma (B :: Gamma).
  Proof. intros n A Hn; now apply in_there. Qed.

  Lemma in_ctx_dshift Gamma n A : in_ctx Gamma n A -> in_ctx (dshift_ctx Gamma) n (ty_dshift A).
  Proof.
    induction 1; unfold ty_dshift; rewrite <- ty_ren_dsubst; constructor; auto.
  Qed.

  Lemma in_ctx_dshift_inv Gamma n B :
    in_ctx (dshift_ctx Gamma) n B -> exists A, B = ty_dshift A /\ in_ctx Gamma n A.
  Proof.
    intros H; remember (dshift_ctx Gamma) as G eqn:E; revert Gamma E.
    induction H as [G0 C | G0 C D m Hm IH]; intros [|C' Gamma'] E; try discriminate E;
      injection E as -> ->.
    - exists (ty_ren S C'); split; [apply ty_ren_dsubst | constructor].
    - destruct (IH Gamma' eq_refl) as [A [-> HA]].
      exists (ty_ren S A); split; [apply ty_ren_dsubst | now constructor].
  Qed.

  Lemma ren_ok_dshift xi Gamma Delta :
    ren_ok xi Gamma Delta -> ren_ok xi (dshift_ctx Gamma) (dshift_ctx Delta).
  Proof.
    intros H n B Hn; destruct (in_ctx_dshift_inv _ _ _ Hn) as [A [-> HA]].
    rewrite ty_ren_dshift; apply in_ctx_dshift, H, HA.
  Qed.

  (** ** The statements of stability, and the two facts of contexts *)

  Definition ren_wf_ty phi Gamma A := forall xi Delta,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta -> wf_ty phi Delta (ty_ren xi A).
  Definition ren_has_ty phi Gamma t A := forall xi Delta,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
    has_ty phi Delta (tm_ren xi t) (ty_ren xi A).
  Definition ren_ty_eq phi Gamma A A1 := forall xi Delta,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
    ty_eq phi Delta (ty_ren xi A) (ty_ren xi A1).
  Definition ren_tm_eq phi Gamma t u A := forall xi Delta,
    ren_ok xi Gamma Delta -> wf_ctx phi Delta ->
    tm_eq phi Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A).

  Definition cof_stable := forall phi a Delta,
    wf_ctx phi Delta -> wf_ctx (a :: phi) Delta.
  Definition dshift_stable := forall phi Delta,
    wf_ctx phi Delta -> wf_ctx (cshift_ctx phi) (dshift_ctx Delta).

  (** ** The base's cases *)

  Local Hint Unfold ren_wf_ty ren_has_ty ren_ty_eq ren_tm_eq : ren_motives.
  Local Hint Rewrite tm_ren_var : ren_eqs.
  Local Ltac rcase R := rcase_with ren_ok_up ren_ok_dshift R.

  Lemma ren_T_var phi Gamma n A : in_ctx Gamma n A -> ren_has_ty phi Gamma (var n) A.
  Proof. intros Hn xi Delta Hxi HD; rewrite tm_ren_var; apply T_var; auto. Qed.
  Lemma ren_T_conv phi Gamma t A A' :
    ren_has_ty phi Gamma t A -> ren_ty_eq phi Gamma A A' -> ren_has_ty phi Gamma t A'.
  Proof. rcase T_conv. Qed.
  Lemma ren_TE_refl phi Gamma A : ren_wf_ty phi Gamma A -> ren_ty_eq phi Gamma A A.
  Proof. rcase TE_refl. Qed.
  Lemma ren_TE_sym phi Gamma A A' : ren_ty_eq phi Gamma A A' -> ren_ty_eq phi Gamma A' A.
  Proof. rcase TE_sym. Qed.
  Lemma ren_TE_trans phi Gamma A A' A'' :
    ren_ty_eq phi Gamma A A' -> ren_ty_eq phi Gamma A' A'' -> ren_ty_eq phi Gamma A A''.
  Proof. rcase TE_trans. Qed.
  Lemma ren_E_refl phi Gamma t A : ren_has_ty phi Gamma t A -> ren_tm_eq phi Gamma t t A.
  Proof. rcase E_refl. Qed.
  Lemma ren_E_sym phi Gamma t u A : ren_tm_eq phi Gamma t u A -> ren_tm_eq phi Gamma u t A.
  Proof. rcase E_sym. Qed.
  Lemma ren_E_trans phi Gamma t u v A :
    ren_tm_eq phi Gamma t u A -> ren_tm_eq phi Gamma u v A -> ren_tm_eq phi Gamma t v A.
  Proof. rcase E_trans. Qed.
  Lemma ren_E_conv phi Gamma t u A A' :
    ren_tm_eq phi Gamma t u A -> ren_ty_eq phi Gamma A A' -> ren_tm_eq phi Gamma t u A'.
  Proof. rcase E_conv. Qed.
End RenBase.

Module Type RenBaseT (I : Interval) (D : IntervalDefsT I) (B : Base I)
    (BD : BaseDefsT I D B) (Pr : BasePredsT I B) (L : RenLawsT I B Pr)
    (SL : SubstRenLawsT I B Pr) (J : BaseTyping I D B BD).
  Include RenBase I D B BD Pr L SL J.
End RenBaseT.

(** The base's hints, which each former's cases apply in their own
    body, and the base's cases for a product's induction. *)
Module RenHints (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J).
  Global Hint Unfold ren_wf_ty ren_has_ty ren_ty_eq ren_tm_eq cof_stable dshift_stable
    : ren_motives.
  Global Hint Rewrite tm_ren_var up_ren_0 ty_ren_subst1 tm_ren_subst1 ty_ren_dsubst1
    tm_ren_dsubst1 ty_ren_up_shift tm_ren_up_shift : ren_eqs.
  Global Hint Resolve C_cons : ren_hints.
End RenHints.

Module BaseRen (Import I : Interval) (Import D : IntervalDefsT I) (Import B : Base I)
    (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : RenLawsT I B Pr) (Import SL : SubstRenLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import RB : RenBaseT I D B BD Pr L SL J).
  Global Hint Resolve ren_T_var ren_T_conv ren_TE_refl ren_TE_sym ren_TE_trans ren_E_refl
    ren_E_sym ren_E_trans ren_E_conv : ren_cases.
End BaseRen.
