(** Stability of the declarative judgments of D3 under well-typed
    substitutions: typing, type formation and both conversions are
    preserved by a substitution from a well-formed context, the same
    substitution on both sides of a conversion; single substitution
    follows.

    Source: Written here, following the proof of stability under
    weakening in MLTTUniverses.TypingProperties.DeclarativeProperties
    (adapted from LogRel-Coq), with renamings replaced by substitutions.
    D1 and D2 obtain this from the fundamental lemma of their logical
    relations, as LogRel-Coq does; D3's is proved by induction on the
    derivations, which needs no logical relation. Functionality in
    convertible substitutions, which D2 also states, is not proved here.
    well_subst_lift and well_subst_single, written here, are instances
    of LibLogRel's SubstBasics, restated for the audit; they were in
    TypingProperties/SubstitutionBasics.v until 2026-11-16.
    elimSuccHypTy_subst is adapted from LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), file theories/LogicalRelation/Introductions/Nat.v at
    commit 9ca549d.

    System: MLTTUniverses. Layer: syntactic metatheory.

    License: MIT; elimSuccHypTy_subst adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTUniverses.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance.
From Loquat.LibLogRel Require SubstBasics.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** A well-typed substitution lifted under a binder, and the
    substitution of one term for the last variable: LibLogRel's
    SubstBasics at the declarative rules, restated for the audit. *)
Lemma well_subst_lift (Γ Δ : context) A σ :
  [Δ |- A[σ]] ->
  [Δ |-s σ : Γ] ->
  [Δ ,, A[σ] |-s up_term_term σ : Γ ,, A].
Proof. exact (SubstBasics.well_subst_lift A σ). Qed.

Lemma well_subst_single (Γ : context) A a :
  [|- Γ] ->
  [Γ |- a : A] ->
  [Γ |-s a.. : Γ ,, A].
Proof. exact (SubstBasics.well_subst_single A a). Qed.

(** The predicates proved by substitution, one for each judgment. *)

Definition SbTy (Γ : context) (A : term) :=
  forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- A[σ]].
Definition SbTm (Γ : context) (A t : term) :=
  forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] : A[σ]].
Definition SbTyEq (Γ : context) (A B : term) :=
  forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- A[σ] ≅ B[σ]].
Definition SbTmEq (Γ : context) (A t u : term) :=
  forall Δ σ, [|- Δ] -> [Δ |-s σ : Γ] -> [Δ |- t[σ] ≅ u[σ] : A[σ]].

Lemma sb_var {Γ Δ σ n decl} : in_ctx Γ n decl -> [Δ |-s σ : Γ] ->
  [Δ |- σ n : decl[σ]].
Proof.
  intros hin; revert Δ σ; induction hin; intros Δ σ hσ.
  all: inversion hσ; subst.
  - eapply typing_meta_conv; tea; now asimpl.
  - eapply typing_meta_conv.
    1: now eapply (IHhin _ (↑ >> σ)).
    now asimpl.
Qed.

Lemma elimSuccHypTy_subst {P} σ :
  elimSuccHypTy P[up_term_term σ] = (elimSuccHypTy P)[σ].
Proof.
  unfold elimSuccHypTy.
  cbn. rewrite shift_up_eq.
  erewrite liftSubstComm.
  rewrite up_liftSubst_eq.
  now rewrite wk1_ren.
  Unshelve. all: tea; constructor.
Qed.

Lemma sb_lift {Γ Δ A A' σ} : [Δ |- A'] -> [Δ |-s σ : Γ] -> A[σ] = A' ->
  [Δ,, A' |-s up_term_term σ : Γ,, A].
Proof. intros ?? <-; now eapply well_subst_lift. Qed.

(** The context of the motive of J, and the substitution lifted over it. *)

Lemma sb_idElim_ctx {Γ Δ A x σ} : [|- Δ] -> [Δ |-s σ : Γ] -> SbTy Γ A ->
  SbTm Γ A x ->
  [|- Δ,, A[σ],, tId A[σ]⟨@wk1 Δ A[σ]⟩ x[σ]⟨@wk1 Δ A[σ]⟩ (tRel 0)].
Proof.
  intros ?? ihA ihx.
  assert [Δ |- A[σ]] by now eapply ihA.
  assert [|- Δ,, A[σ]] by now constructor.
  constructor; tea.
  constructor.
  - now eapply typing_wk.
  - eapply typing_wk; tea; now eapply ihx.
  - rewrite wk1_ren_on; econstructor; tea; constructor.
Qed.

Lemma sb_idElim_subst {Γ Δ A x σ} : [|- Δ] -> [Δ |-s σ : Γ] -> SbTy Γ A ->
  SbTm Γ A x ->
  [Δ,, A[σ],, tId A[σ]⟨@wk1 Δ A[σ]⟩ x[σ]⟨@wk1 Δ A[σ]⟩ (tRel 0) |-s
    up_term_term (up_term_term σ) : Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)].
Proof.
  intros ?? ihA ihx.
  pose proof (sb_idElim_ctx (Γ := Γ) (σ := σ) ltac:(tea) ltac:(tea) ihA ihx) as hctx.
  eapply sb_lift.
  - now eapply boundary_ctx_tip.
  - eapply sb_lift; tea.
    + now eapply ihA.
    + reflexivity.
  - rewrite !wk1_ren_on; now asimpl.
Qed.

(** Closing the premises of a rule from the induction hypotheses. *)

Ltac sb_ty :=
  first [ multimatch goal with H : _ |- _ => solve [ eapply H; eassumption ] end
        | now constructor
        | econstructor;
          multimatch goal with H : _ |- _ => solve [ eapply H; eassumption ] end ].

Ltac sb_bind :=
  first [ eapply sb_idElim_ctx; eassumption
        | eapply sb_idElim_subst; eassumption
        | constructor; [ eassumption | cbn; sb_ty ]
        | eapply sb_lift; [ sb_ty | eassumption | now asimpl ] ].

Ltac sb_eq :=
  first [ reflexivity | now asimpl | rewrite elimSuccHypTy_subst; cbn; reflexivity
        | now bsimpl ].

Ltac sb_use H :=
  solve [ eapply H; eassumption
        | eapply H; sb_bind
        | eapply typing_meta_conv; [ eapply H; eassumption | sb_eq ]
        | eapply typing_meta_conv; [ eapply H; sb_bind | sb_eq ]
        | eapply convtm_meta_conv; [ eapply H; eassumption | sb_eq | sb_eq ]
        | eapply convtm_meta_conv; [ eapply H; sb_bind | sb_eq | sb_eq ] ].

Ltac sb_prem :=
  first [ eassumption | multimatch goal with H : _ |- _ => sb_use H end | sb_eq ].

Ltac sb C :=
  unfold SbTy, SbTm, SbTyEq, SbTmEq in *; intros; cbn in *;
  lazymatch goal with
  | |- [ _ |-[ de ] _ : _ ] => eapply typing_meta_conv; [ eapply C | ]
  | |- [ _ |-[ de ] _ ≅ _ : _ ] => eapply convtm_meta_conv; [ eapply C | | ]
  | _ => eapply C
  end;
  sb_prem.

Theorem typing_subst : WfDeclInductionConcl (fun _ => True) SbTy SbTm SbTyEq SbTmEq.
Proof.
  apply WfDeclInduction.
  - trivial.
  - trivial.
  - sb @wfTypeU.
  - sb @wfTypeProd.
  - sb @wfTypeNat.
  - sb @wfTypeEmpty.
  - sb @wfTypeSig.
  - sb @wftTypeId.
  - sb @wfTypeEl.
  - intros * ?? hin Δ σ ? hσ; cbn; now eapply sb_var.
  - sb @wfTermLam.
  - sb @wfTermApp.
  - sb @wfTermZero.
  - sb @wfTermSucc.
  - sb @wfTermNatElim.
  - sb @wfTermEmptyElim.
  - sb @wfTermPair.
  - sb @wfTermFst.
  - sb @wfTermSnd.
  - sb @wfTermRefl.
  - sb @wfTermIdElim.
  - sb @wfTermcU.
  - sb @wfTermcNat.
  - sb @wfTermcEmpty.
  - sb @wfTermcProd.
  - sb @wfTermcSig.
  - sb @wfTermcId.
  - sb @wfTermcLift.
  - sb @wfTermConv.
  - sb @TypePiCong.
  - sb @TypeSigCong.
  - sb @TypeIdCong.
  - sb @TypeRefl.
  - sb @TypeElCong.
  - sb @TypeElU.
  - sb @TypeElNat.
  - sb @TypeElEmpty.
  - sb @TypeElProd.
  - sb @TypeElSig.
  - sb @TypeElId.
  - sb @TypeElLift.
  - sb @TypeSym.
  - sb @TypeTrans.
  - sb @TermBRed.
  - sb @TermAppCong.
  - sb @TermLambdaCong.
  - intros * _ ihf Δ σ ??; cbn.
    assert (e : f⟨↑⟩[up_term_term σ] = f[σ]⟨↑⟩) by now asimpl.
    rewrite e; eapply TermFunEta; now eapply ihf.
  - sb @TermSuccCong.
  - sb @TermNatElimCong.
  - sb @TermNatElimZero.
  - sb @TermNatElimSucc.
  - sb @TermEmptyElimCong.
  - sb @TermPairCong.
  - sb @TermPairEta.
  - sb @TermFstCong.
  - sb @TermFstBeta.
  - sb @TermSndCong.
  - sb @TermSndBeta.
  - sb @TermReflCong.
  - sb @TermIdElim.
  - sb @TermIdElimRefl.
  - sb @TermcProdCong.
  - sb @TermcSigCong.
  - sb @TermcIdCong.
  - sb @TermcLiftCong.
  - sb @TermcLiftU.
  - sb @TermcLiftNat.
  - sb @TermcLiftEmpty.
  - sb @TermcLiftProd.
  - sb @TermcLiftSig.
  - sb @TermcLiftId.
  - sb @TermRefl.
  - sb @TermConv.
  - sb @TermSym.
  - sb @TermTrans.
Qed.

(** Substitution of one term for the last variable. *)
Corollary typing_subst1 Γ T t : [Γ |- t : T] ->
  (forall A, [Γ,, T |- A] -> [Γ |- A[t..]]) ×
  (forall A u, [Γ,, T |- u : A] -> [Γ |- u[t..] : A[t..]]) ×
  (forall A B, [Γ,, T |- A ≅ B] -> [Γ |- A[t..] ≅ B[t..]]) ×
  (forall A u v, [Γ,, T |- u ≅ v : A] -> [Γ |- u[t..] ≅ v[t..] : A[t..]]).
Proof.
  intros Ht.
  assert [|- Γ] by now eapply boundary_tm_ctx.
  assert [Γ |-s t.. : Γ,, T] by now eapply well_subst_single.
  destruct typing_subst as (_ & hty & htm & htyeq & htmeq).
  repeat split; intros.
  - now eapply hty.
  - now eapply htm.
  - now eapply htyeq.
  - now eapply htmeq.
Qed.
