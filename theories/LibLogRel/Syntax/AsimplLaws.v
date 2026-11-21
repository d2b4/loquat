(** The rewriting laws of renaming and substitution that the [asimpl]
    tactic uses, stated for the functions that AutoSubst generates for a
    system's terms, and derived from the classes [SubstitutionLaws] and
    [SubstFunctionLaws]; the morphisms by which [setoid_rewrite] reaches
    under those functions and under [List.map]; and [asimpl] itself,
    which takes a system's instance of the laws and the system's own
    unfolding and computation steps as arguments. A system that uses
    this file gives an instance of [AsimplLaws] and names its tactics
    by applying [asimpl_with]; its rewriting then follows the same laws
    in the same order as the [asimpl] of a system's own
    AutoSubst/AstNotations.v, with [List.map]'s two laws added.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/AutoSubst/Ast.v at commit 9ca549d, which Autosubst 2
    (Stark, Schäfer and Kaiser, CPP 2019) generated: its morphisms and
    its [asimpl] tactic, stated here over the classes of
    LibLogRel.Syntax.SubstitutionLaws, from which the laws are derived
    here.

    System: LibLogRel. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Morphisms List.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import SubstitutionLaws.
Import UnscopedNotations.

(** The laws, for a sort's variables [var], renaming [ren] and
    substitution [subst], under the names AutoSubst gives them. *)
Class AsimplLaws {term : Type} (var : nat -> term)
  (ren : (nat -> nat) -> term -> term)
  (subst : (nat -> term) -> term -> term) := {
  al_ext (σ τ : nat -> term) : (forall x, σ x = τ x) ->
    forall s, subst σ s = subst τ s ;
  al_extRen (ξ ζ : nat -> nat) : (forall x, ξ x = ζ x) ->
    forall s, ren ξ s = ren ζ s ;
  al_substSubst (σ τ : nat -> term) (s : term) :
    subst τ (subst σ s) = subst (funcomp (subst τ) σ) s ;
  al_substRen (σ : nat -> term) (ζ : nat -> nat) (s : term) :
    ren ζ (subst σ s) = subst (funcomp (ren ζ) σ) s ;
  al_renSubst (ξ : nat -> nat) (τ : nat -> term) (s : term) :
    subst τ (ren ξ s) = subst (funcomp τ ξ) s ;
  al_renRen (ξ ζ : nat -> nat) (s : term) :
    ren ζ (ren ξ s) = ren (funcomp ζ ξ) s ;
  al_varLRen (ξ : nat -> nat) (x : nat) : ren ξ (var x) = var (ξ x) ;
  al_varL (σ : nat -> term) (x : nat) : subst σ (var x) = σ x ;
  al_rinstId (s : term) : ren id s = s ;
  al_instId (s : term) : subst var s = s ;
  al_rinstInst (ξ : nat -> nat) (s : term) :
    ren ξ s = subst (funcomp var ξ) s
}.

(** The laws hold of a system whose substitution satisfies
    [SubstitutionLaws] and is the function [sub] of
    [SubstFunctionLaws], with renaming the function [ren] of its [Ren1]
    instance. *)
Section FromSubstitutionLaws.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {sub : (nat -> term) -> term -> term} {upr ups}
    {FLaws : SubstFunctionLaws term sub upr ups}
    (ren : (nat -> nat) -> term -> term)
    (ren_eq : forall ξ t, ren ξ t = t⟨ξ⟩).

  Let sub_eq σ t : sub σ t = t[σ].
  Proof. exact (subst_fun_eq (SubstFunctionLaws := FLaws) σ t). Qed.

  Let ren_sub ξ t : ren ξ t = sub (funcomp ids ξ) t.
  Proof. rewrite ren_eq, sub_eq. apply ren_as_subst. Qed.

  Let sub_sub σ τ t : sub τ (sub σ t) = sub (funcomp (sub τ) σ) t.
  Proof.
    rewrite !sub_eq, subst_comp. apply subst_ext.
    intros n; unfold funcomp. now rewrite sub_eq.
  Qed.

  Let sub_ext σ τ : (forall x, σ x = τ x) -> forall t, sub σ t = sub τ t.
  Proof. intros e t. rewrite !sub_eq. now apply subst_ext. Qed.

  Let sub_var σ x : sub σ (ids x) = σ x.
  Proof. rewrite sub_eq. apply subst_var. Qed.

  Definition asimpl_laws_of : AsimplLaws ids ren sub.
  Proof.
    split.
    - exact sub_ext.
    - intros ξ ζ e t. rewrite !ren_sub. apply sub_ext.
      intros x; unfold funcomp; now rewrite e.
    - exact sub_sub.
    - intros σ ζ t. rewrite !ren_sub, sub_sub. apply sub_ext.
      intros x; unfold funcomp. now rewrite ren_sub.
    - intros ξ τ t. rewrite ren_sub, sub_sub. apply sub_ext.
      intros x; unfold funcomp. now rewrite sub_var.
    - intros ξ ζ t. rewrite !ren_sub, sub_sub. apply sub_ext.
      intros x; unfold funcomp. now rewrite sub_var.
    - intros ξ x. rewrite ren_sub. now rewrite sub_var.
    - exact sub_var.
    - intros t. rewrite ren_sub, sub_eq. apply subst_ids.
    - intros t. rewrite sub_eq. apply subst_ids.
    - exact ren_sub.
  Qed.
End FromSubstitutionLaws.

(** The pointwise forms, by which [setoid_rewrite] rewrites a
    composition of functions. *)
Section Pointwise.
  Context {term : Type} {var ren subst} {L : @AsimplLaws term var ren subst}.

  Lemma al_substSubst_pointwise (σ τ : nat -> term) :
    pointwise_relation _ eq (funcomp (subst τ) (subst σ))
      (subst (funcomp (subst τ) σ)).
  Proof. intros s. apply al_substSubst. Qed.

  Lemma al_substRen_pointwise (σ : nat -> term) (ζ : nat -> nat) :
    pointwise_relation _ eq (funcomp (ren ζ) (subst σ))
      (subst (funcomp (ren ζ) σ)).
  Proof. intros s. apply al_substRen. Qed.

  Lemma al_renSubst_pointwise (ξ : nat -> nat) (τ : nat -> term) :
    pointwise_relation _ eq (funcomp (subst τ) (ren ξ))
      (subst (funcomp τ ξ)).
  Proof. intros s. apply al_renSubst. Qed.

  Lemma al_renRen_pointwise (ξ ζ : nat -> nat) :
    pointwise_relation _ eq (funcomp (ren ζ) (ren ξ)) (ren (funcomp ζ ξ)).
  Proof. intros s. apply al_renRen. Qed.

  Lemma al_varLRen_pointwise (ξ : nat -> nat) :
    pointwise_relation _ eq (funcomp (ren ξ) var) (funcomp var ξ).
  Proof. intros x. apply al_varLRen. Qed.

  Lemma al_varL_pointwise (σ : nat -> term) :
    pointwise_relation _ eq (funcomp (subst σ) var) σ.
  Proof. intros x. apply al_varL. Qed.

  Lemma al_rinstId_pointwise : pointwise_relation _ eq (ren id) id.
  Proof. intros s. apply al_rinstId. Qed.

  Lemma al_instId_pointwise : pointwise_relation _ eq (subst var) id.
  Proof. intros s. apply al_instId. Qed.

  Lemma al_rinstInst_pointwise (ξ : nat -> nat) :
    pointwise_relation _ eq (ren ξ) (subst (funcomp var ξ)).
  Proof. intros s. apply al_rinstInst. Qed.

  (** Renaming and substitution respect pointwise equality, so that
      [setoid_rewrite] reaches under them. *)

  Lemma al_subst_morphism :
    Proper (pointwise_relation _ eq ==> eq ==> eq) subst.
  Proof. intros σ τ e s ? <-. now apply al_ext. Qed.

  Lemma al_subst_morphism2 :
    Proper (pointwise_relation _ eq ==> pointwise_relation _ eq) subst.
  Proof. intros σ τ e s. now apply al_ext. Qed.

  Lemma al_ren_morphism :
    Proper (pointwise_relation _ eq ==> eq ==> eq) ren.
  Proof. intros ξ ζ e s ? <-. now apply al_extRen. Qed.

  Lemma al_ren_morphism2 :
    Proper (pointwise_relation _ eq ==> pointwise_relation _ eq) ren.
  Proof. intros ξ ζ e s. now apply al_extRen. Qed.
End Pointwise.

(** [List.map] respects pointwise equality, so that [setoid_rewrite]
    reaches the terms of a list. *)
#[global]
Instance map_pointwise_morphism {A B : Type} :
  Proper (pointwise_relation A eq ==> eq ==> eq) (@List.map A B).
Proof.
intros f g H l l' <-.
exact (map_ext f g H l).
Qed.

(** The rewriting steps of [asimpl], for an instance [L] of the laws:
    [unfold_ups] unfolds the system's liftings and [cbn_ops] computes
    its renaming and substitution, as the steps of a system's own
    [asimpl'] do. [asimpl] fuses two [List.map]s and drops an identity
    map too. *)
Ltac asimpl_with L unfold_ups cbn_ops :=
  repeat (first
    [ progress setoid_rewrite (al_substSubst_pointwise (L := L))
    | progress setoid_rewrite (al_substSubst (AsimplLaws := L))
    | progress setoid_rewrite (al_substRen_pointwise (L := L))
    | progress setoid_rewrite (al_substRen (AsimplLaws := L))
    | progress setoid_rewrite (al_renSubst_pointwise (L := L))
    | progress setoid_rewrite (al_renSubst (AsimplLaws := L))
    | progress setoid_rewrite (al_renRen_pointwise (L := L))
    | progress setoid_rewrite (al_renRen (AsimplLaws := L))
    | progress setoid_rewrite (al_varLRen_pointwise (L := L))
    | progress setoid_rewrite (al_varLRen (AsimplLaws := L))
    | progress setoid_rewrite (al_varL_pointwise (L := L))
    | progress setoid_rewrite (al_varL (AsimplLaws := L))
    | progress setoid_rewrite (al_rinstId_pointwise (L := L))
    | progress setoid_rewrite (al_rinstId (AsimplLaws := L))
    | progress setoid_rewrite (al_instId_pointwise (L := L))
    | progress setoid_rewrite (al_instId (AsimplLaws := L))
    | progress setoid_rewrite List.map_map
    | progress setoid_rewrite List.map_id
    | progress unfold_ups
    | progress cbn_ops
    | progress fsimpl ]).
