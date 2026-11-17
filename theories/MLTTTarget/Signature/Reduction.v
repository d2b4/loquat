(** Weak-head reduction over a signature of D5: D5's rules, with a
    δ-step that unfolds a definition at the head to its body, and the
    decoding of a lift reducing only of a neutral whose head is an axiom
    or an opaque constant, never a definition. An opaque constant does
    not unfold. The elaboration maps each step to one step of D5 or, for
    δ, to none, so a reduction sequence over a signature elaborates to
    one of D5.

    Source: Written here, for the signatures of
    MLTTTarget.Signature.Judgments. The rules other than δ are D5's,
    MLTTTarget.Syntax.UntypedReduction, with the neutrals of the
    decoding of a lift taken over the signature.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.Signature Require Import Judgments Properties.

(** ** Unfolding a constant *)

(** The body of the constant [n] of a signature, shifted past the
    declarations after it, when the constant is a definition. *)
Fixpoint sig_body (Σ : signature) (n : nat) : option term :=
  match Σ, n with
  | cons (SigDef _ t) _, 0 => Some t⟨↑⟩
  | cons _ Σ', S n' => option_map (fun t => t⟨↑⟩) (sig_body Σ' n')
  | _, _ => None
  end.

(** A definition elaborates to the elaboration of its body. *)
Lemma sig_subst_body {Σ n b} : sig_body Σ n = Some b ->
  sig_subst Σ n = b[sig_subst Σ].
Proof.
  induction Σ as [|e Σ IH] in n, b |- *; [destruct n; discriminate|].
  destruct n as [|n]; cbn.
  - destruct e; try discriminate; intros [=<-].
    now rewrite shift_scons_sig_subst.
  - destruct (sig_body Σ n) as [b'|] eqn:e'; [|destruct e; discriminate].
    assert (h : option_map (fun t => t⟨↑⟩) (Some b') = Some b -> b = b'⟨↑⟩)
      by now intros [=<-].
    destruct e; intros hb; rewrite (h hb), ?shift_up_sig_subst,
      ?shift_scons_sig_subst; cbn; rewrite (IH _ _ e'); now asimpl.
Qed.

(** Any other constant, and a variable past the signature, elaborates
    to a variable. *)
Lemma sig_subst_rigid {Σ n} : sig_body Σ n = None ->
  { w & sig_subst Σ n = tRel w }.
Proof.
  induction Σ as [|e Σ IH] in n |- *; [intros; now exists n|].
  destruct n as [|n]; cbn.
  - destruct e; [intros; now exists 0|intros; now exists 0|discriminate].
  - destruct (sig_body Σ n) eqn:e'; [destruct e; discriminate|]; intros _.
    destruct (IH _ e') as [w ew].
    destruct e; cbn; [| |now exists w].
    all: exists (S w); unfold up_term_term; cbn; now rewrite ew.
Qed.

(** ** Neutrals over a signature *)

(** D5's weak-head neutrals whose head is not a definition. *)
Inductive sig_whne (Σ : signature) : term -> Type :=
  | sig_whne_tRel {v} : sig_body Σ v = None -> sig_whne Σ (tRel v)
  | sig_whne_tApp {n t} : sig_whne Σ n -> sig_whne Σ (tApp n t)
  | sig_whne_tNatElim {P hz hs n} : sig_whne Σ n -> sig_whne Σ (tNatElim P hz hs n)
  | sig_whne_tEmptyElim {P e} : sig_whne Σ e -> sig_whne Σ (tEmptyElim P e)
  | sig_whne_tFst {p} : sig_whne Σ p -> sig_whne Σ (tFst p)
  | sig_whne_tSnd {p} : sig_whne Σ p -> sig_whne Σ (tSnd p)
  | sig_whne_tIdElim {A x P hr y e} : sig_whne Σ e -> sig_whne Σ (tIdElim A x P hr y e)
  | sig_whne_tBoolElim {P ht hf b} : sig_whne Σ b -> sig_whne Σ (tBoolElim P ht hf b)
  | sig_whne_tSumElim {A B P hl hr s} : sig_whne Σ s ->
      sig_whne Σ (tSumElim A B P hl hr s)
  | sig_whne_tEl {n} : sig_whne Σ n -> isLift n = false -> sig_whne Σ (tEl n)
  | sig_whne_cLift {n} : sig_whne Σ n -> sig_whne Σ (cLift n).

(** A neutral over a signature elaborates to a neutral of D5. *)
Lemma sig_whne_subst {Σ n} : sig_whne Σ n -> whne n[sig_subst Σ].
Proof.
  induction 1; cbn; try now constructor.
  - destruct (sig_subst_rigid e) as [w ->]; constructor.
  - constructor; [assumption|].
    destruct H; cbn; try reflexivity; [|discriminate].
    now destruct (sig_subst_rigid e0) as [w ->].
Qed.

(** ** Reduction over a signature *)

(** One step: δ, and D5's rules. *)
Inductive SigRed (Σ : signature) : term -> term -> Type :=
| sigDelta {n b} : sig_body Σ n = Some b -> SigRed Σ (tRel n) b
| sigBRed {A a t} : SigRed Σ (tApp (tLambda A t) a) t[a..]
| sigAppSubst {t u a} : SigRed Σ t u -> SigRed Σ (tApp t a) (tApp u a)
| sigNatElimSubst {P hz hs n n'} : SigRed Σ n n' ->
    SigRed Σ (tNatElim P hz hs n) (tNatElim P hz hs n')
| sigNatElimZero {P hz hs} : SigRed Σ (tNatElim P hz hs tZero) hz
| sigNatElimSucc {P hz hs n} :
    SigRed Σ (tNatElim P hz hs (tSucc n)) (tApp (tApp hs n) (tNatElim P hz hs n))
| sigEmptyElimSubst {P e e'} : SigRed Σ e e' ->
    SigRed Σ (tEmptyElim P e) (tEmptyElim P e')
| sigFstSubst {p p'} : SigRed Σ p p' -> SigRed Σ (tFst p) (tFst p')
| sigFstPair {A B a b} : SigRed Σ (tFst (tPair A B a b)) a
| sigSndSubst {p p'} : SigRed Σ p p' -> SigRed Σ (tSnd p) (tSnd p')
| sigSndPair {A B a b} : SigRed Σ (tSnd (tPair A B a b)) b
| sigIdElimRefl {A x P hr y A' z} : SigRed Σ (tIdElim A x P hr y (tRefl A' z)) hr
| sigIdElimSubst {A x P hr y e e'} : SigRed Σ e e' ->
    SigRed Σ (tIdElim A x P hr y e) (tIdElim A x P hr y e')
| sigBoolElimSubst {P ht hf b b'} : SigRed Σ b b' ->
    SigRed Σ (tBoolElim P ht hf b) (tBoolElim P ht hf b')
| sigBoolElimTrue {P ht hf} : SigRed Σ (tBoolElim P ht hf tTrue) ht
| sigBoolElimFalse {P ht hf} : SigRed Σ (tBoolElim P ht hf tFalse) hf
| sigSumElimSubst {A B P hl hr s s'} : SigRed Σ s s' ->
    SigRed Σ (tSumElim A B P hl hr s) (tSumElim A B P hl hr s')
| sigSumElimInl {A B P hl hr A' B' a} :
    SigRed Σ (tSumElim A B P hl hr (tInl A' B' a)) hl[a..]
| sigSumElimInr {A B P hl hr A' B' b} :
    SigRed Σ (tSumElim A B P hl hr (tInr A' B' b)) hr[b..]
| sigElSubst {a a'} : SigRed Σ a a' -> SigRed Σ (tEl a) (tEl a')
| sigElU {l j} : SigRed Σ (tEl (cU l j)) (tSort j)
| sigElNat {l} : SigRed Σ (tEl (cNat l)) tNat
| sigElEmpty {l} : SigRed Σ (tEl (cEmpty l)) tEmpty
| sigElProd {a b} : SigRed Σ (tEl (cProd a b)) (tProd (tEl a) (tEl b))
| sigElSig {a b} : SigRed Σ (tEl (cSig a b)) (tSig (tEl a) (tEl b))
| sigElId {a x y} : SigRed Σ (tEl (cId a x y)) (tId (tEl a) x y)
| sigElUnit {l} : SigRed Σ (tEl (cUnit l)) tUnit
| sigElBool {l} : SigRed Σ (tEl (cBool l)) tBool
| sigElSum {a b} : SigRed Σ (tEl (cSum a b)) (tSum (tEl a) (tEl b))
| sigElLift {n} : sig_whne Σ n -> SigRed Σ (tEl (cLift n)) (tEl n)
| sigLiftSubst {a a'} : SigRed Σ a a' -> SigRed Σ (cLift a) (cLift a')
| sigLiftU {l j} : SigRed Σ (cLift (cU l j)) (cU (S l) j)
| sigLiftNat {l} : SigRed Σ (cLift (cNat l)) (cNat (S l))
| sigLiftEmpty {l} : SigRed Σ (cLift (cEmpty l)) (cEmpty (S l))
| sigLiftProd {a b} : SigRed Σ (cLift (cProd a b)) (cProd (cLift a) (cLift b))
| sigLiftSig {a b} : SigRed Σ (cLift (cSig a b)) (cSig (cLift a) (cLift b))
| sigLiftId {a x y} : SigRed Σ (cLift (cId a x y)) (cId (cLift a) x y)
| sigLiftUnit {l} : SigRed Σ (cLift (cUnit l)) (cUnit (S l))
| sigLiftBool {l} : SigRed Σ (cLift (cBool l)) (cBool (S l))
| sigLiftSum {a b} : SigRed Σ (cLift (cSum a b)) (cSum (cLift a) (cLift b)).

(** Many steps. *)
Inductive SigRedStar (Σ : signature) : term -> term -> Type :=
| sigRedRefl {t} : SigRedStar Σ t t
| sigRedStep {t t' u} : SigRed Σ t t' -> SigRedStar Σ t' u -> SigRedStar Σ t u.

(** ** Elaboration of a reduction *)

(** A step over a signature elaborates to one step of D5, or, for δ
    and the steps under an elimination that unfold, to none. *)
Theorem sig_red_elab {Σ t u} : SigRed Σ t u ->
  (t[sig_subst Σ] = u[sig_subst Σ]) + [t[sig_subst Σ] ⤳ u[sig_subst Σ]].
Proof.
  induction 1; cbn.
  (* the congruences *)
  all: try (destruct IHSigRed as [->|];
    [now left|right; now constructor]).
  1: left; now apply sig_subst_body.
  all: right; try now constructor.
  all: try (constructor; now apply sig_whne_subst).
  (* the steps that substitute, β and those of the sum's eliminator *)
  all: match goal with |- [ _ ⤳ ?X[?a..][?σ] ] =>
    replace X[a..][σ] with X[up_term_term σ][a[σ]..] by (now asimpl);
    now constructor end.
Qed.

(** A reduction sequence over a signature elaborates to one of D5. *)
Corollary sig_red_star_elab {Σ t u} : SigRedStar Σ t u ->
  [t[sig_subst Σ] ⤳* u[sig_subst Σ]].
Proof.
  induction 1; [reflexivity|].
  destruct (sig_red_elab s) as [e|h]; [now rewrite e|].
  now econstructor.
Qed.
