(** Stability of the feature pilot's judgments at stage 1 under the
    substitution of dimension terms, the base's part: the laws of the
    product's syntax that the cases read, how a substitution meets the
    typing rules' single substitutions, the shift past a dimension
    binder and a variable's type in a context, the five judgments'
    statements of stability (a judgment holds of its image under any
    substitution [σ], in the images of its contexts), the tactic of
    each former's cases, and the cases of the base's rules. A product's
    induction over its judgments assembles the cases of every former.

    Source: Written here, following C5's [DimStability.v]
    (CartesianTarget), its [judg_dsubst] at these formers, its [dnorm]
    and [dprep], and the laws of its [SyntaxLaws.v] and [TypingLaws.v]
    and of C1a's [SyntaxLaws.v] (CartesianInterval) that [dnorm]
    rewrites with; Angiuli, Brunerie, Coquand, Harper, Hou (Favonia)
    and Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.3 (the admissible weakening, exchange and substitution
    for the dimension context, p. 436). Part (p4) of the reuse plan,
    version (ii): one module type per former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.Features Require Export Typing IntervalLaws.
Import ListNotations.

(** * The laws a product proves that the cases read

    Their names are those of a product's laws, so that its modules of
    laws are these module types' rows as they stand. *)

Module Type DimLawsT (Import I : Interval) (Import B : Base I) (Import Pr : BasePredsT I B).
  Parameter Inline ty_dsubst_ext : forall A, dsubst_ext_ty A.
  Parameter Inline tm_dsubst_ext : forall t, dsubst_ext_tm t.
  Parameter Inline ty_dsubst_comp : forall A, dsubst_comp_ty A.
  Parameter Inline tm_dsubst_comp : forall t, dsubst_comp_tm t.
  Parameter Inline ty_dsubst_ren : forall A, dsubst_ren_ty A.
  Parameter Inline tm_dsubst_ren : forall t, dsubst_ren_tm t.
End DimLawsT.

Module Type DimSubstLawsT (Import I : Interval) (Import B : Base I)
    (Import Pr : BasePredsT I B).
  Parameter Inline ty_subst_ext : forall A, subst_ext_ty A.
  Parameter Inline tm_subst_ext : forall t, subst_ext_tm t.
  Parameter Inline ty_dsubst_subst : forall A, dsubst_subst_ty A.
  Parameter Inline tm_dsubst_subst : forall t, dsubst_subst_tm t.
End DimSubstLawsT.

(** * The tactic of a case

    Unfold the statements of stability; instantiate the hypothesis of
    each premise at [σ] and at [σ] lifted past a dimension binder, and
    each entailment at [σ]; reduce the images of the contexts and
    rewrite with the equations of [ds_eqs], so that the images of the
    premises and of the conclusion meet; apply the rule, and close its
    premises with the hypotheses and the hints of [ds_hints]. *)

Create HintDb ds_motives.
Create HintDb ds_eqs.
Create HintDb ds_hints.
Create HintDb ds_cases.

Ltac dnorm := repeat progress (cbn [List.map] in *; autorewrite with ds_eqs in *).

Ltac dcase_with up esubst R :=
  intros; autounfold with ds_motives in *;
  let sigma := fresh "sigma" in intros sigma;
  repeat match goal with
  | IH : forall s : nat -> _, _ |- _ => generalize (IH sigma) (IH (up sigma)); clear IH
  | H : _ |- _ => generalize (esubst _ _ H sigma); clear H
  end;
  intros; dnorm; eapply R; eauto with ds_hints.

(** * The base *)

Module DimBase (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD).

  (** ** The interval *)

  Lemma dup_S sigma n : dup sigma (S n) = dsubst dshift (sigma n).
  Proof. now rewrite <- dup_shift, dshift_dvar, dsubst_dvar. Qed.

  (** A substitution, then one for index 0, is the one for index 0,
      then the lifted substitution. *)
  Lemma dscons_comp sigma r n :
    dsubst sigma (dscons r dvar n) = dsubst (dscons (dsubst sigma r) dvar) (dup sigma n).
  Proof.
    destruct n as [|n]; cbn [dscons]; [now rewrite dup_0, dsubst_dvar |].
    rewrite dsubst_dvar, dup_S, dsubst_comp.
    rewrite (dsubst_ext _ dvar (sigma n)); [symmetry; apply dsubst_id |].
    intros m; now rewrite dshift_dvar, dsubst_dvar.
  Qed.

  Lemma csubst_up_shift sigma a : csubst (dup sigma) (cshift a) = cshift (csubst sigma a).
  Proof. unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros n; apply dup_shift. Qed.

  Lemma cshift_ctx_dsubst sigma phi :
    map (csubst (dup sigma)) (cshift_ctx phi) = cshift_ctx (map (csubst sigma) phi).
  Proof.
    unfold cshift_ctx; induction phi as [|a phi IH]; cbn [map]; [reflexivity |].
    now rewrite csubst_up_shift, IH.
  Qed.

  (** ** The syntax *)

  Lemma ty_dsubst_ren_comm sigma xi A :
    ty_dsubst sigma (ty_ren xi A) = ty_ren xi (ty_dsubst sigma A).
  Proof. apply ty_dsubst_ren. Qed.

  Lemma tm_dsubst_ren_comm sigma xi t :
    tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t).
  Proof. apply tm_dsubst_ren. Qed.

  Lemma ty_dsubst_dsubst1 sigma r A :
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
  Proof.
    unfold ty_dsubst1; rewrite (ty_dsubst_comp A), (ty_dsubst_comp A).
    apply ty_dsubst_ext; apply dscons_comp.
  Qed.

  Lemma tm_dsubst_dsubst1 sigma r t :
    tm_dsubst sigma (tm_dsubst1 r t) = tm_dsubst1 (dsubst sigma r) (tm_dsubst (dup sigma) t).
  Proof.
    unfold tm_dsubst1; rewrite (tm_dsubst_comp t), (tm_dsubst_comp t).
    apply tm_dsubst_ext; apply dscons_comp.
  Qed.

  Lemma ty_dsubst_subst1 sigma u C :
    ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C).
  Proof.
    unfold ty_subst1; rewrite (ty_dsubst_subst C).
    apply ty_subst_ext; intros [|n]; cbn [scons]; [reflexivity | apply tm_dsubst_var].
  Qed.

  Lemma tm_dsubst_subst1 sigma u t :
    tm_dsubst sigma (tm_subst1 u t) = tm_subst1 (tm_dsubst sigma u) (tm_dsubst sigma t).
  Proof.
    unfold tm_subst1; rewrite (tm_dsubst_subst t).
    apply tm_subst_ext; intros [|n]; cbn [scons]; [reflexivity | apply tm_dsubst_var].
  Qed.

  Lemma dshift_ctx_dsubst sigma Gamma :
    map (ty_dsubst (dup sigma)) (dshift_ctx Gamma) = dshift_ctx (map (ty_dsubst sigma) Gamma).
  Proof.
    unfold dshift_ctx, ty_dshift; induction Gamma as [|A Gamma IH]; cbn [map];
      [reflexivity |].
    rewrite IH, (ty_dsubst_comp A), (ty_dsubst_comp A); f_equal.
    apply ty_dsubst_ext; intros n; apply dup_shift.
  Qed.

  Lemma in_ctx_dsubst sigma Gamma n A :
    in_ctx Gamma n A -> in_ctx (map (ty_dsubst sigma) Gamma) n (ty_dsubst sigma A).
  Proof. induction 1; cbn [map]; rewrite ty_dsubst_ren_comm; constructor; auto. Qed.

  (** ** The statements of stability *)

  Definition ds_wf_ctx phi Gamma := forall sigma,
    wf_ctx (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma).
  Definition ds_wf_ty phi Gamma A := forall sigma,
    wf_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A).
  Definition ds_has_ty phi Gamma t A := forall sigma,
    has_ty (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (tm_dsubst sigma t)
      (ty_dsubst sigma A).
  Definition ds_ty_eq phi Gamma A A1 := forall sigma,
    ty_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (ty_dsubst sigma A)
      (ty_dsubst sigma A1).
  Definition ds_tm_eq phi Gamma t u A := forall sigma,
    tm_eq (map (csubst sigma) phi) (map (ty_dsubst sigma) Gamma) (tm_dsubst sigma t)
      (tm_dsubst sigma u) (ty_dsubst sigma A).

  (** ** The base's cases *)

  Local Hint Unfold ds_wf_ctx ds_wf_ty ds_has_ty ds_ty_eq ds_tm_eq : ds_motives.
  Local Hint Rewrite tm_dsubst_var ty_dsubst_ren_comm tm_dsubst_ren_comm ty_dsubst_dsubst1
    tm_dsubst_dsubst1 ty_dsubst_subst1 tm_dsubst_subst1 csubst_up_shift cshift_ctx_dsubst
    dshift_ctx_dsubst csubst_ceq csubst_cbot csubst_cor : ds_eqs.
  Local Hint Resolve in_ctx_dsubst : ds_hints.
  Local Ltac dcase R := dcase_with dup entails_subst R.

  Lemma ds_C_nil phi : ds_wf_ctx phi [].
  Proof. dcase C_nil. Qed.
  Lemma ds_C_cons phi Gamma A :
    ds_wf_ctx phi Gamma -> ds_wf_ty phi Gamma A -> ds_wf_ctx phi (A :: Gamma).
  Proof. dcase C_cons. Qed.
  Lemma ds_T_var phi Gamma n A :
    ds_wf_ctx phi Gamma -> in_ctx Gamma n A -> ds_has_ty phi Gamma (var n) A.
  Proof. dcase T_var. Qed.
  Lemma ds_T_conv phi Gamma t A A' :
    ds_has_ty phi Gamma t A -> ds_ty_eq phi Gamma A A' -> ds_has_ty phi Gamma t A'.
  Proof. dcase T_conv. Qed.
  Lemma ds_TE_refl phi Gamma A : ds_wf_ty phi Gamma A -> ds_ty_eq phi Gamma A A.
  Proof. dcase TE_refl. Qed.
  Lemma ds_TE_sym phi Gamma A A' : ds_ty_eq phi Gamma A A' -> ds_ty_eq phi Gamma A' A.
  Proof. dcase TE_sym. Qed.
  Lemma ds_TE_trans phi Gamma A A' A'' :
    ds_ty_eq phi Gamma A A' -> ds_ty_eq phi Gamma A' A'' -> ds_ty_eq phi Gamma A A''.
  Proof. dcase TE_trans. Qed.
  Lemma ds_E_refl phi Gamma t A : ds_has_ty phi Gamma t A -> ds_tm_eq phi Gamma t t A.
  Proof. dcase E_refl. Qed.
  Lemma ds_E_sym phi Gamma t u A : ds_tm_eq phi Gamma t u A -> ds_tm_eq phi Gamma u t A.
  Proof. dcase E_sym. Qed.
  Lemma ds_E_trans phi Gamma t u v A :
    ds_tm_eq phi Gamma t u A -> ds_tm_eq phi Gamma u v A -> ds_tm_eq phi Gamma t v A.
  Proof. dcase E_trans. Qed.
  Lemma ds_E_conv phi Gamma t u A A' :
    ds_tm_eq phi Gamma t u A -> ds_ty_eq phi Gamma A A' -> ds_tm_eq phi Gamma t u A'.
  Proof. dcase E_conv. Qed.
End DimBase.

Module Type DimBaseT (I : Interval) (D : IntervalDefsT I) (IL : IntervalLaws I) (B : Base I)
    (BD : BaseDefsT I D B) (Pr : BasePredsT I B) (L : DimLawsT I B Pr)
    (SL : DimSubstLawsT I B Pr) (J : BaseTyping I D B BD).
  Include DimBase I D IL B BD Pr L SL J.
End DimBaseT.

(** The base's hints, which each former's cases apply in their own
    body, and the base's cases for a product's induction. *)
Module DimHints (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J).
  Global Hint Unfold ds_wf_ctx ds_wf_ty ds_has_ty ds_ty_eq ds_tm_eq : ds_motives.
  Global Hint Rewrite tm_dsubst_var ty_dsubst_ren_comm tm_dsubst_ren_comm ty_dsubst_dsubst1
    tm_dsubst_dsubst1 ty_dsubst_subst1 tm_dsubst_subst1 csubst_up_shift cshift_ctx_dsubst
    dshift_ctx_dsubst csubst_ceq csubst_cbot csubst_cor : ds_eqs.
  Global Hint Resolve in_ctx_dsubst : ds_hints.
End DimHints.

Module BaseDim (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import Pr : BasePredsT I B)
    (Import L : DimLawsT I B Pr) (Import SL : DimSubstLawsT I B Pr)
    (Import J : BaseTyping I D B BD) (Import DB : DimBaseT I D IL B BD Pr L SL J).
  Global Hint Resolve ds_C_nil ds_C_cons ds_T_var ds_T_conv ds_TE_refl ds_TE_sym ds_TE_trans
    ds_E_refl ds_E_sym ds_E_trans ds_E_conv : ds_cases.
End BaseDim.
