(** Stability of the feature pilot's judgments at stage 1 under the
    substitution of dimension terms, the base's part: the laws of the
    product's syntax that the cases read, a class whose instance the
    product gives, how a substitution meets the typing rules' single
    substitutions, the shift past a dimension binder and a variable's
    type in a context, the five judgments'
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
    version (i): one class per former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureClasses Require Export Typing IntervalLaws.
Import ListNotations.

(** In a module of its own, since C1a's [SyntaxLaws.v] and
    [Stability.v], LibCubical's [DimSubst.v], [TermSubst.v] and
    [ContextLaws.v] and version (iii)'s stability state lemmas of the
    same names. *)
Module ClassDim.
Import ClassIntervalLaws.

(** * The laws a product proves that the cases read *)

Class DimLaws (dim cof ty tm : Type) {HI : Interval dim cof} {HB : Base dim ty tm} := {
  law_ty_dsubst_ext : forall A : ty, dsubst_ext_ty A;
  law_tm_dsubst_ext : forall t : tm, dsubst_ext_tm t;
  law_ty_dsubst_comp : forall A : ty, dsubst_comp_ty A;
  law_tm_dsubst_comp : forall t : tm, dsubst_comp_tm t;
  law_ty_dsubst_ren : forall A : ty, dsubst_ren_ty A;
  law_tm_dsubst_ren : forall t : tm, dsubst_ren_tm t;
  law_ty_subst_ext : forall A : ty, subst_ext_ty A;
  law_tm_subst_ext : forall t : tm, subst_ext_tm t;
  law_ty_dsubst_subst : forall A : ty, dsubst_subst_ty A;
  law_tm_dsubst_subst : forall t : tm, dsubst_subst_tm t }.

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

(** A lemma named in a tactic's definition takes no implicit argument,
    so these name all of them. *)
Ltac dcase R := dcase_with (@dup _ _ _) (@entails_subst _ _ _ _) R.

(** * The base *)

Section DimBase.
Context {dim cof : Type} {HI : Interval dim cof} {HIL : IntervalLaws dim cof} {ty tm : Type}
  {HB : Base dim ty tm} {HL : DimLaws dim cof ty tm} {HJ : BaseTyping dim cof ty tm}.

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
  Proof. apply law_ty_dsubst_ren. Qed.

  Lemma tm_dsubst_ren_comm sigma xi t :
    tm_dsubst sigma (tm_ren xi t) = tm_ren xi (tm_dsubst sigma t).
  Proof. apply law_tm_dsubst_ren. Qed.

  Lemma ty_dsubst_dsubst1 sigma r A :
    ty_dsubst sigma (ty_dsubst1 r A) = ty_dsubst1 (dsubst sigma r) (ty_dsubst (dup sigma) A).
  Proof.
    unfold ty_dsubst1; rewrite (law_ty_dsubst_comp A), (law_ty_dsubst_comp A).
    apply law_ty_dsubst_ext; apply dscons_comp.
  Qed.

  Lemma tm_dsubst_dsubst1 sigma r t :
    tm_dsubst sigma (tm_dsubst1 r t) = tm_dsubst1 (dsubst sigma r) (tm_dsubst (dup sigma) t).
  Proof.
    unfold tm_dsubst1; rewrite (law_tm_dsubst_comp t), (law_tm_dsubst_comp t).
    apply law_tm_dsubst_ext; apply dscons_comp.
  Qed.

  Lemma ty_dsubst_subst1 sigma u C :
    ty_dsubst sigma (ty_subst1 u C) = ty_subst1 (tm_dsubst sigma u) (ty_dsubst sigma C).
  Proof.
    unfold ty_subst1; rewrite (law_ty_dsubst_subst C).
    apply law_ty_subst_ext; intros [|n]; cbn [scons]; [reflexivity | apply tm_dsubst_var].
  Qed.

  Lemma tm_dsubst_subst1 sigma u t :
    tm_dsubst sigma (tm_subst1 u t) = tm_subst1 (tm_dsubst sigma u) (tm_dsubst sigma t).
  Proof.
    unfold tm_subst1; rewrite (law_tm_dsubst_subst t).
    apply law_tm_subst_ext; intros [|n]; cbn [scons]; [reflexivity | apply tm_dsubst_var].
  Qed.

  Lemma dshift_ctx_dsubst sigma Gamma :
    map (ty_dsubst (dup sigma)) (dshift_ctx Gamma) = dshift_ctx (map (ty_dsubst sigma) Gamma).
  Proof.
    unfold dshift_ctx, ty_dshift; induction Gamma as [|A Gamma IH]; cbn [map];
      [reflexivity |].
    rewrite IH, (law_ty_dsubst_comp A), (law_ty_dsubst_comp A); f_equal.
    apply law_ty_dsubst_ext; intros n; apply dup_shift.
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

(** The base's hints, and its cases for a product's induction. The
    equations that read the laws' instances, which a global rewrite
    hint cannot find, each former's section registers. *)
Global Hint Unfold ds_wf_ctx ds_wf_ty ds_has_ty ds_ty_eq ds_tm_eq : ds_motives.
Global Hint Rewrite @tm_dsubst_var @csubst_up_shift @cshift_ctx_dsubst : ds_eqs.
Global Hint Resolve in_ctx_dsubst : ds_hints.
Global Hint Resolve ds_C_nil ds_C_cons ds_T_var ds_T_conv ds_TE_refl ds_TE_sym ds_TE_trans
  ds_E_refl ds_E_sym ds_E_trans ds_E_conv : ds_cases.

End ClassDim.
