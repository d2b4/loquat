(** Untyped weak-head reduction of D3, one step and many, with the facts
    that normal forms do not reduce and that reduction is deterministic.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/UntypedReduction.v at commit 9ca549d. The rest of
    that file is in MLTTUniverses.Syntax.UntypedReductionLemmas. The
    reductions of decoding and lifts are written here.

    System: MLTTUniverses. Layer: specification.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, MLTTUniverses.Notations,
    MLTTUniverses.AutoSubst.Extra,
    MLTTUniverses.Syntax.Context, MLTTUniverses.Syntax.NormalForms,
    MLTTUniverses.Syntax.NormalFormsCanonical,
    MLTTUniverses.Syntax.Weakening, MLTTUniverses.Syntax.WeakeningSimpl,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils Tactics.
From Loquat.MLTTUniverses Require Import Notations.
From Loquat.MLTTUniverses.AutoSubst Require Import Extra.
From Loquat.MLTTUniverses.Syntax Require Import Context NormalForms
  NormalFormsCanonical Weakening WeakeningSimpl.

(** ** Reductions *)

(** *** One-step reduction. *)

Inductive OneRedAlg : term -> term -> Type :=
| BRed {A a t} :
    [ tApp (tLambda A t) a ⤳ t[a..] ]
| appSubst {t u a} :
    [ t ⤳ u ] ->
    [ tApp t a ⤳ tApp u a ]
| natElimSubst {P hz hs n n'} :
    [ n ⤳ n' ] ->
    [ tNatElim P hz hs n ⤳ tNatElim P hz hs n' ]
| natElimZero {P hz hs} :
    [ tNatElim P hz hs tZero ⤳ hz ]
| natElimSucc {P hz hs n} :
    [ tNatElim P hz hs (tSucc n) ⤳ tApp (tApp hs n) (tNatElim P hz hs n) ]
| emptyElimSubst {P e e'} :
    [e ⤳ e'] ->
    [tEmptyElim P e ⤳ tEmptyElim P e']
| fstSubst {p p'} :
    [ p ⤳ p'] ->
    [ tFst p ⤳ tFst p']
| fstPair {A B a b} :
    [ tFst (tPair A B a b) ⤳ a ]
| sndSubst {p p'} :
    [ p ⤳ p'] ->
    [ tSnd p ⤳ tSnd p']
| sndPair {A B a b} :
    [ tSnd (tPair A B a b) ⤳ b ]
| idElimRefl {A x P hr y A' z} :
  [ tIdElim A x P hr y (tRefl A' z) ⤳ hr ]
| idElimSubst {A x P hr y e e'} :
  [e ⤳ e'] ->
  [ tIdElim A x P hr y e ⤳ tIdElim A x P hr y e' ]
| elSubst {a a'} :
  [a ⤳ a'] ->
  [ tEl a ⤳ tEl a' ]
| elU {l j} :
  [ tEl (cU l j) ⤳ tSort j ]
| elNat {l} :
  [ tEl (cNat l) ⤳ tNat ]
| elEmpty {l} :
  [ tEl (cEmpty l) ⤳ tEmpty ]
| elProd {a b} :
  [ tEl (cProd a b) ⤳ tProd (tEl a) (tEl b) ]
| elSig {a b} :
  [ tEl (cSig a b) ⤳ tSig (tEl a) (tEl b) ]
| elId {a x y} :
  [ tEl (cId a x y) ⤳ tId (tEl a) x y ]
| elLift {n} :
  whne n ->
  [ tEl (cLift n) ⤳ tEl n ]
| liftSubst {a a'} :
  [a ⤳ a'] ->
  [ cLift a ⤳ cLift a' ]
| liftU {l j} :
  [ cLift (cU l j) ⤳ cU (S l) j ]
| liftNat {l} :
  [ cLift (cNat l) ⤳ cNat (S l) ]
| liftEmpty {l} :
  [ cLift (cEmpty l) ⤳ cEmpty (S l) ]
| liftProd {a b} :
  [ cLift (cProd a b) ⤳ cProd (cLift a) (cLift b) ]
| liftSig {a b} :
  [ cLift (cSig a b) ⤳ cSig (cLift a) (cLift b) ]
| liftId {a x y} :
  [ cLift (cId a x y) ⤳ cId (cLift a) x y ]

where "[ t ⤳ t' ]" := (OneRedAlg t t') : typing_scope.

(* Keep in sync with OneRedTermDecl! *)

(** *** Multi-step reduction *)

Inductive RedClosureAlg : term -> term -> Type :=
  | redIdAlg {t} :
    [ t ⤳* t ]
  | redSuccAlg {t t' u} :
    [ t ⤳ t'] ->
    [ t' ⤳* u ] ->
    [ t ⤳* u ]
  where "[ t ⤳* t' ]" := (RedClosureAlg t t') : typing_scope.

#[export] Instance RedAlgTrans : PreOrder RedClosureAlg.
  Proof.
    split.
    - now econstructor.
    - intros * ; induction 1.
      1: easy.
      intros.
      now econstructor.
  Qed.

(** *** Co-reduction *)
(** The symmetric of reduction, in Prop. The well-founded relation on which the reduction
  machine operates. *)

Record cored t t' : Prop := { _ : [t' ⤳ t] }.

(** ** Properties *)

(** *** Weak-head normal forms do not reduce *)

Ltac inv_whne :=
  match goal with [ H : whne _ |- _ ] => inversion H end.

Lemma whne_nored n u :
  whne n -> [n ⤳ u] -> False.
Proof.
  intros ne red.
  induction red in ne |- *.
  all: inversion ne ; subst ; clear ne.
  all: try solve [eauto | now inv_whne | discriminate].
Qed.

Lemma whnf_nored n u :
  whnf n -> [n ⤳ u] -> False.
Proof.
  intros nf red.
  destruct nf ; [..|now eapply whne_nored].
  all: inversion red.
Qed.

(** *** Determinism of reduction *)

Lemma ored_det {t u v} :
  [t ⤳ u] -> [t ⤳ v] ->
  u = v.
Proof.
  intros red red'.
  induction red in v, red' |- *.
  all: inversion red' ; subst ; clear red' ; try reflexivity.
  all: try solve [f_equal ; eauto].
  all: exfalso.
  all: first
    [ eapply whnf_nored ; [|eassumption] ; now constructor
    | eapply whne_nored ; [|eassumption] ; now constructor ].
Qed.

Lemma red_whne t u : [t ⤳* u] -> whne t -> t = u.
Proof.
  intros [] ?.
  1: reflexivity.
  exfalso.
  eauto using whne_nored.
Qed.

Lemma red_whnf t u : [t ⤳* u] -> whnf t -> t = u.
Proof.
  intros [] ?.
  1: reflexivity.
  exfalso.
  eauto using whnf_nored.
Qed.

Lemma whred_red_det t u u' :
  whnf u ->
  [t ⤳* u] -> [t ⤳* u'] ->
  [u' ⤳* u].
Proof.
  intros whnf red red'.
  induction red in whnf, u', red' |- *.
  - eapply red_whnf in red' as -> ; tea.
    now econstructor.
  - destruct red' as [? | ? ? ? o'].
    + now econstructor.
    + unshelve epose proof (ored_det o o') as <-.
      now eapply IHred.
Qed.

Corollary whred_det t u u' :
  whnf u -> whnf u' ->
  [t ⤳* u] -> [t ⤳* u'] ->
  u = u'.
Proof.
  intros.
  eapply red_whnf ; tea.
  now eapply whred_red_det.
Qed.
