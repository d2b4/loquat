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
    TypingProperties/SubstitutionBasics.v until 2026-11-16. The
    predicates proved, the variable case and the binder lemmas of the
    cases are LibLogRel's SubstPremises at the declarative rules, moved
    there from this file by part (i7d5) of docs/plans/d5-families.md;
    the tactics that close a rule's premises stay here.

    System: MLTTUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTUniverses.TypingProperties Require Import DeclarativeBoundaries
  WeakDeclarativeInstance.
From Loquat.LibLogRel Require SubstBasics SubstPremises.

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

(** LibLogRel's SubstPremises at the declarative rules and these
    terms: the predicates proved by substitution, one for each
    judgment; the variable case; a substitution lifted under a binder;
    the context of the motive of J and the substitution lifted over
    it; the type of the successor case substituted. *)

Notation SbTy := (SubstPremises.SbTy (term := term) (ta := de)).
Notation SbTm := (SubstPremises.SbTm (term := term) (ta := de)).
Notation SbTyEq := (SubstPremises.SbTyEq (term := term) (ta := de)).
Notation SbTmEq := (SubstPremises.SbTmEq (term := term) (ta := de)).
Notation sb_var := (SubstPremises.sb_var (term := term) (ta := de)).
Notation sb_lift := (SubstPremises.sb_lift (term := term) (ta := de)
  subst_term upRen_term_term up_term_term).
Notation sb_idElim_ctx := (SubstPremises.sb_idElim_ctx (term := term)
  (ta := de) (Rel := tRel) (Prod := tProd) (Lam := tLambda) (App := tApp)
  (Sig := tSig) (Id := tId)).
Notation sb_idElim_subst := (SubstPremises.sb_idElim_subst (term := term)
  (ta := de) (Rel := tRel) (Prod := tProd) (Lam := tLambda) (App := tApp)
  (Sig := tSig) (Pair := tPair) (Fst := tFst) (Snd := tSnd) (Id := tId)
  (Refl := tRefl) (IdElim := tIdElim)
  subst_term upRen_term_term up_term_term).
Notation elimSuccHypTy_subst := (SubstPremises.elimSuccHypTy_subst
  (term := term) (Rel := tRel) (Prod := tProd) (Lam := tLambda) (App := tApp)
  (Nat := tNat) (Succ := tSucc)
  subst_term upRen_term_term up_term_term elimSuccHypTy (fun _ => eq_refl)).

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
  unfold SubstPremises.SbTy, SubstPremises.SbTm, SubstPremises.SbTyEq,
    SubstPremises.SbTmEq in *; intros; cbn in *;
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
