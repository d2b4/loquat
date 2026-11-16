(** Equations between substitutions, generic over the terms: a shifted
    term ignores the first substitute, a single substitution commutes
    with any other, lifting a substitution and then substituting one
    term is extending it, and substituting the variables does nothing.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/AutoSubst/Extra.v at commit 9ca549d: shift_up_eq,
    shift_one_eq, up_single_subst, eta_up_single_subst, subst_rel,
    singleSubstComm, singleSubstComm', up_liftSubst_eq and
    liftSubst_scons_eq. Moved here from the copies of AutoSubst/Extra.v
    in MLTT, MLTTSigmaId, MLTTSigmaId_WeakJ, MLTTUniverses and
    MLTTTarget, with the terms, their renaming, substitution and
    variables, the substitution laws, and the substitution and lifting
    of substitutions that AutoSubst generates for the terms made
    section variables; the variables of the terms are [ids] where the
    copies wrote their constructor, and the proofs that used AutoSubst's
    simplification use the laws instead. subst_scons2, from
    theories/Validity/Introductions/Id.v at the same commit, moved here
    from the copies of that file in MLTTSigmaId and MLTTSigmaId_WeakJ;
    subst_upup_scons2, from the same file, for J's validity in
    ValidityIntroIdElimProp.

    System: LibLogRel. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import SubstitutionLaws.
Import UnscopedNotations.

Section SubstLemmas.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {SLaws : SubstitutionLaws term}
  (subst_fun : (nat -> term) -> term -> term)
  (up_ren_fun : (nat -> nat) -> nat -> nat)
  (up_subst_fun : (nat -> term) -> nat -> term)
  {FLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}.

(** Every lemma takes every section variable, so that each system
    names it for its terms in the same way. *)
Local Set Default Proof Using "All".

(** The substitution of a term for the first variable, keeping the
    others, as the systems write it with their substitution. *)
Local Notation "s [ t ]⇑" := (subst_fun (scons t (shift >> ids)) s)
  (at level 7, left associativity).

(** The laws of the functions, with the functions given, so that
    rewriting finds them. *)
Local Definition subst_fun_eq' := subst_fun_eq (subst_fun := subst_fun).
Local Definition up_ren_fun_eq' := up_ren_fun_eq (up_ren_fun := up_ren_fun).
Local Definition up_subst_fun_eq' :=
  up_subst_fun_eq (up_subst_fun := up_subst_fun).

(** Turns every renaming into a substitution and composes the
    substitutions, then compares them at each variable, a side with no
    substitution substituted by the variables. *)
Local Ltac subst_step :=
  rewrite ?subst_fun_eq', ?ren_as_subst, ?subst_comp;
  first
    [ reflexivity
    | first
        [ apply subst_ext
        | etransitivity; [|apply subst_ids]; apply subst_ext
        | symmetry; etransitivity; [|apply subst_ids]; apply subst_ext ];
      intros [|[|?]];
      repeat progress (cbv [funcomp shift]; cbn;
        rewrite ?subst_var, ?up_subst_fun_eq', ?up_ren_fun_eq') ].

Local Ltac subst_pointwise :=
  subst_step; try subst_step; try subst_step; try reflexivity.

Lemma shift_up_eq {t σ} : t⟨↑⟩[up_subst_fun σ] = t[σ]⟨↑⟩.
Proof. subst_pointwise. Qed.

Lemma shift_one_eq t a : t⟨↑⟩[a..] = t.
Proof. subst_pointwise. Qed.

Lemma up_single_subst {t σ u} : t[up_subst_fun σ][u..] = t[u .: σ].
Proof. subst_pointwise. Qed.

Lemma eta_up_single_subst A σ :
  A[up_subst_fun (↑ >> σ)][(σ var_zero)..] = A[σ].
Proof. subst_pointwise. Qed.

Lemma subst_rel t : t[ids] = t.
Proof. apply subst_ids. Qed.

Lemma singleSubstComm G t σ : G[t..][σ] = G[t[σ] .: σ].
Proof. subst_pointwise. Qed.

Lemma singleSubstComm' G t σ : G[t..][σ] = G[up_subst_fun σ][t[σ]..].
Proof. subst_pointwise. Qed.

Lemma up_liftSubst_eq {σ t u} :
  t[up_subst_fun σ][u]⇑ = t[u .: ↑ >> up_subst_fun σ].
Proof. subst_pointwise. Qed.

Lemma liftSubst_scons_eq {t u v : term} σ :
  t[u]⇑[v .: σ] = t[u[v .: σ] .: σ].
Proof. subst_pointwise. Qed.

Lemma subst_scons2 (P e y : term) σ : P[e .: y..][σ] = P[e[σ] .: (y[σ] .: σ)].
Proof. subst_pointwise. Qed.

Lemma subst_upup_scons2 (P e y : term) σ :
  P[up_subst_fun (up_subst_fun σ)][e .: y..] = P[e .: (y .: σ)].
Proof.
  subst_step; try subst_pointwise.
  rewrite ?ren_as_subst, ?subst_comp, ?subst_var; cbv [funcomp shift]; cbn;
    rewrite ?subst_var; reflexivity.
Qed.

End SubstLemmas.
