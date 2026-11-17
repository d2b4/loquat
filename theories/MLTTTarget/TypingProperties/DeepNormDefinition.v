(** Deep normalisation for D5: terms and types whose weak-head normal
    forms have, recursively, deeply normalising subterms, at a type, so
    that a function normalises when its η-expansion does. Its cases
    follow those of D5's algorithmic conversion: codes at universes,
    decodings of neutral codes, and lifts of neutral codes; every
    weak-head normal form of the unit type is a deep normal form, as
    algorithmic conversion relates any two by η, and the annotations of
    injections are not normalised, as it does not compare them.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationDefinition.v at commit
    9ca549d, from its section on deep normalisation up to the
    induction principle, as adapted for D2 in
    MLTTSigmaId.TypingProperties.DeepNormDefinition. The cases of
    universes, decodings, codes and lifts are written here.

    The file is D3's MLTTUniverses.TypingProperties.DeepNormDefinition,
    with the cases of unit, booleans, sums and their codes added.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.

(** ** Deep normalisation, based on a type to incorporate η laws *)

(** Deeply normalising terms, at a given type. *)
Inductive dnorm_tm : context -> term -> term -> Type :=
| termDeepRed {Γ t t' A A'} :
  [A ⤳* A'] ->
  [t ⤳* t'] ->
  dnf_tm Γ A' t' ->
  dnorm_tm Γ A t
(** Deep normal forms: weak-head normal forms whose subterms deeply
    normalise. *)
with dnf_tm : context -> term -> term -> Type :=
| termDeepZero {Γ} :
    dnf_tm Γ tNat tZero
| termDeepSucc {Γ t} :
    dnorm_tm Γ tNat t ->
    dnf_tm Γ tNat (tSucc t)
| termDeepFun {Γ f A B} :
    whnf f ->
    dnorm_tm (Γ,,A) B (eta_expand f) ->
    dnf_tm Γ (tProd A B) f
| termDeepPair {Γ p A B} :
  whnf p ->
  dnorm_tm Γ A (tFst p) ->
  dnorm_tm Γ B[(tFst p)..] (tSnd p) ->
  dnf_tm Γ (tSig A B) p
| termDeepRefl {Γ A A' x y y'} :
  dnf_tm Γ (tId A' y y') (tRefl A x)
| termDeepUnit {Γ t} :
  whnf t ->
  dnf_tm Γ tUnit t
| termDeepTrue {Γ} :
  dnf_tm Γ tBool tTrue
| termDeepFalse {Γ} :
  dnf_tm Γ tBool tFalse
| termDeepInl {Γ A B A' B' a} :
  dnorm_tm Γ A' a ->
  dnf_tm Γ (tSum A' B') (tInl A B a)
| termDeepInr {Γ A B A' B' b} :
  dnorm_tm Γ B' b ->
  dnf_tm Γ (tSum A' B') (tInr A B b)
| termDeepcU {Γ l j} :
  dnf_tm Γ (U l) (cU l j)
| termDeepcNat {Γ l} :
  dnf_tm Γ (U l) (cNat l)
| termDeepcEmpty {Γ l} :
  dnf_tm Γ (U l) (cEmpty l)
| termDeepcProd {Γ l a b} :
  dnorm_tm Γ (U l) a ->
  dnorm_tm (Γ,, tEl a) (U l) b ->
  dnf_tm Γ (U l) (cProd a b)
| termDeepcSig {Γ l a b} :
  dnorm_tm Γ (U l) a ->
  dnorm_tm (Γ,, tEl a) (U l) b ->
  dnf_tm Γ (U l) (cSig a b)
| termDeepcId {Γ l a x y} :
  dnorm_tm Γ (U l) a ->
  dnorm_tm Γ (tEl a) x ->
  dnorm_tm Γ (tEl a) y ->
  dnf_tm Γ (U l) (cId a x y)
| termDeepcUnit {Γ l} :
  dnf_tm Γ (U l) (cUnit l)
| termDeepcBool {Γ l} :
  dnf_tm Γ (U l) (cBool l)
| termDeepcSum {Γ l a b} :
  dnorm_tm Γ (U l) a ->
  dnorm_tm Γ (U l) b ->
  dnf_tm Γ (U l) (cSum a b)
| termDeepNeu {Γ m T P} :
  dneu Γ T m ->
  isPosType P ->
  dnf_tm Γ P m
(** Deep neutrals: weak-head neutrals whose subterms deeply normalise
    or are deep neutrals. The type is inferred. *)
with dneu : context -> term -> term -> Type :=
| neuDeepVar {Γ n decl} :
  in_ctx Γ n decl ->
  dneu Γ decl (tRel n)
| neuDeepApp {Γ n t A B} :
  dneu_red Γ (tProd A B) n ->
  dnorm_tm Γ A t ->
  dneu Γ B[t..] (tApp n t)
| neuDeepNatElim {Γ n P hz hs} :
  dneu_red Γ tNat n ->
  dnorm_ty (Γ,,tNat) P ->
  dnorm_tm Γ P[tZero..] hz ->
  dnorm_tm Γ (elimSuccHypTy P) hs ->
  dneu Γ P[n..] (tNatElim P hz hs n)
| neuDeepEmptyElim {Γ P n} :
  dneu_red Γ tEmpty n ->
  dnorm_ty (Γ,,tEmpty) P ->
  dneu Γ P[n..] (tEmptyElim P n)
| neuDeepFst {Γ n A B} :
  dneu_red Γ (tSig A B) n ->
  dneu Γ A (tFst n)
| neuDeepSnd {Γ n A B} :
  dneu_red Γ (tSig A B) n ->
  dneu Γ B[(tFst n)..] (tSnd n)
| neuDeepIdElim {Γ A A' x x' P hr y y' n} :
  dneu_red Γ (tId A' x' y') n ->
  dnorm_ty (Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
  dnorm_tm Γ P[tRefl A x .: x..] hr ->
  dneu Γ P[n .: y..] (tIdElim A x P hr y n)
| neuDeepBoolElim {Γ P ht hf n} :
  dneu_red Γ tBool n ->
  dnorm_ty (Γ,,tBool) P ->
  dnorm_tm Γ P[tTrue..] ht ->
  dnorm_tm Γ P[tFalse..] hf ->
  dneu Γ P[n..] (tBoolElim P ht hf n)
| neuDeepSumElim {Γ A B A' B' P hl hr n} :
  dneu_red Γ (tSum A' B') n ->
  dnorm_ty (Γ,, tSum A B) P ->
  dnorm_tm (Γ,, A) P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hl ->
  dnorm_tm (Γ,, B) P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hr ->
  dneu Γ P[n..] (tSumElim A B P hl hr n)
| neuDeepLift {Γ l n} :
  dneu_red Γ (U l) n ->
  dneu Γ (U (S l)) (cLift n)

with dneu_red : context -> term -> term -> Type :=
| neuDeepRed {Γ n A A'} :
  dneu Γ A n ->
  [A ⤳* A'] ->
  whnf A' ->
  dneu_red Γ A' n

(** Deeply normalising types. *)
with dnorm_ty : context -> term -> Type :=
| typeDeepNorm {Γ A A'} :
  [A ⤳* A'] ->
  dnf_ty Γ A' ->
  dnorm_ty Γ A
(** Deep normal forms of types. *)
with dnf_ty : context -> term -> Type :=
| typeDeepU {Γ l} :
  dnf_ty Γ (U l)
| typeDeepPi {Γ A B} :
  dnorm_ty Γ A ->
  dnorm_ty (Γ,,A) B ->
  dnf_ty Γ (tProd A B)
| typeDeepNat {Γ} :
  dnf_ty Γ tNat
| typeDeepEmpty {Γ} :
  dnf_ty Γ tEmpty
| typeDeepSig {Γ A B} :
  dnorm_ty Γ A ->
  dnorm_ty (Γ,,A) B ->
  dnf_ty Γ (tSig A B)
| typeDeepId {Γ A x y} :
  dnorm_ty Γ A ->
  dnorm_tm Γ A x ->
  dnorm_tm Γ A y ->
  dnf_ty Γ (tId A x y)
| typeDeepUnit {Γ} :
  dnf_ty Γ tUnit
| typeDeepBool {Γ} :
  dnf_ty Γ tBool
| typeDeepSum {Γ A B} :
  dnorm_ty Γ A ->
  dnorm_ty Γ B ->
  dnf_ty Γ (tSum A B)
| typeDeepEl {Γ m T} :
  whne (tEl m) ->
  dneu Γ T m ->
  dnf_ty Γ (tEl m).

(** The successor of zero deeply normalises at the natural numbers. *)
Example dnorm_succ_zero : dnorm_tm ε tNat (tSucc tZero).
Proof.
  econstructor ; [reflexivity|reflexivity|].
  constructor.
  econstructor ; [reflexivity|reflexivity|].
  constructor.
Qed.

(** So does the code of the function type from natural numbers to
    natural numbers, at its universe. *)
Example dnorm_code_arrow : dnorm_tm ε (U 0) (cProd (cNat 0) (cNat 0)).
Proof.
  econstructor ; [reflexivity|reflexivity|].
  constructor; (econstructor ; [reflexivity|reflexivity|constructor]).
Qed.

(** So do the code of the sum of booleans and unit, at its universe,
    and the left injection of true into that sum. *)
Example dnorm_code_sum : dnorm_tm ε (U 0) (cSum (cBool 0) (cUnit 0)).
Proof.
  econstructor ; [reflexivity|reflexivity|].
  constructor; (econstructor ; [reflexivity|reflexivity|constructor]).
Qed.

Example dnorm_inl_true : dnorm_tm ε (tSum tBool tUnit) (tInl tBool tUnit tTrue).
Proof.
  econstructor ; [reflexivity|reflexivity|].
  constructor; econstructor ; [reflexivity|reflexivity|constructor].
Qed.

(** ** Induction principle *)

Section InductionScheme.

  Scheme
    Minimality for dnorm_tm Sort Type with
    Minimality for dnf_tm   Sort Type with
    Minimality for dneu     Sort Type with
    Minimality for dneu_red Sort Type with
    Minimality for dnorm_ty Sort Type with
    Minimality for dnf_ty   Sort Type.

  Combined Scheme _DeepNormInduction from
      dnorm_tm_rect_nodep,
      dnf_tm_rect_nodep,
      dneu_rect_nodep,
      dneu_red_rect_nodep,
      dnorm_ty_rect_nodep,
      dnf_ty_rect_nodep.

  Let _DeepNormInductionType :=
    ltac:(let ind := fresh "ind" in
        pose (ind := _DeepNormInduction);
        refold ;
        let ind_ty := type of ind in
        exact ind_ty).

  Let DeepNormInductionType :=
    ltac: (let ind := eval cbv delta [_DeepNormInductionType] zeta
      in _DeepNormInductionType in
      let ind' := polymorphise ind in
    exact ind').

  Lemma DeepNormInduction : DeepNormInductionType.
  Proof.
    intros PNormTm PNfTm PNeu PNeuRed PNormTy PNfTy **.
    pose proof (_DeepNormInduction PNormTm PNfTm PNeu PNeuRed PNormTy PNfTy) as H.
    destruct H as (?&?&?&?&?&?).
    all: try (assumption ; fail).
    repeat (split;[assumption|]); assumption.
  Defined. (* computes: an eliminator, which reduces on constructors *)

  Definition DeepNormInductionConcl :=
    ltac:(
      let t := eval cbv delta [DeepNormInductionType] beta in DeepNormInductionType in
      let t' := remove_steps t in
      exact t').

End InductionScheme.
