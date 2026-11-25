(** The premises of the cases of D5's stability under substitution
    (MLTTTarget.TypingProperties.Substitution): LibLogRel's
    SubstPremises at the declarative rules and D5's terms, which gives
    the predicates it proves, the variable case, and the contexts and
    lifted substitutions under the binders of the eliminators; and the
    tactics that close a rule's premises from the induction hypotheses,
    which call D5's own simplification of substitutions.

    Source: Written here, as D3's
    MLTTUniverses.TypingProperties.Substitution writes its tactics, with
    one more equation for the branches of the eliminator of sums, whose
    motives are instantiated by injections. The lemmas were stated here
    until part (i7d5) of docs/plans/d5-families.md moved them to
    LibLogRel's SubstPremises.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import WeakDeclarativeInstance.
From Loquat.LibLogRel Require SubstPremises.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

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
        | now bsimpl | asimpl; now substify ].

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
