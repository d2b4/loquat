(** Examples of a signature over D5: an axiom [n : ℕ], an opaque
    constant [c := 0 : ℕ] and a definition [d := S n : ℕ], declared in
    that order. The signature is well formed, it elaborates to the
    context of [n] and [c], the definition elaborates to its body, its
    constant has its type, as the axiom [n] has, and it unfolds: [d] is
    convertible to [S n], and the recursor on [d] reduces by δ; the
    opaque constant does not: [c] is not convertible to [0], and it is
    a neutral that does not reduce, and a normal form over the
    signature, which [d] is not. The deciders, run by [vm_compute],
    find the same.

    Source: Written here, for the signatures of
    MLTTTarget.Signature.Judgments.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget Require AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.Algorithmic Require Import ConvCompleteness.
From Loquat.MLTTTarget.Signature Require Import Judgments Properties Stability
  Reduction Normalisation Decidability.
Import DeclarativeTypingData.

(** [n : ℕ], then [c := 0 : ℕ], then [d := S n : ℕ]; in [d]'s body,
    [n] is the variable 1, past [c]. *)
Definition sig_nat : signature :=
  cons (SigDef tNat (tSucc (tRel 1)))
    (cons (SigOpaque tNat tZero) (cons (SigAxiom tNat) nil)).

Example wf_sig_nat : WfSig sig_nat.
Proof.
  assert (H0 : [ |-[ de ] ε ,, tNat ])
    by (apply concons; [exact connil | apply wfTypeNat; exact connil]).
  assert (H1 : [ |-[ de ] ε ,, tNat ,, tNat ])
    by (apply concons; [exact H0 | now apply wfTypeNat]).
  unfold sig_nat; apply wfSigDef;
    [apply wfSigOpaque; [apply wfSigAxiom; [constructor|] | |] | |];
    unfold SigWfType, SigTyping; cbn.
  all: try (apply wfTypeNat; first [exact connil | assumption]).
  - now apply wfTermZero.
  - apply wfTermSucc. exact (wfVar H1 (in_there _ _ _ _ (in_here _ _))).
Qed.

(** The elaboration: the context of [n] and [c], and [d] replaced by
    its body, in which [n] is the variable 1. *)
Example sig_ctx_nat : sig_ctx sig_nat = ε ,, tNat ,, tNat.
Proof. reflexivity. Qed.

Example sig_subst_nat_def : (tRel 0)[sig_subst sig_nat] = tSucc (tRel 1).
Proof. reflexivity. Qed.

(** [d] is a natural number, and so is its successor. *)
Example ty_sig_def : SigTyping sig_nat (tRel 0) tNat.
Proof. exact (sig_def_typed wf_sig_nat). Qed.

Example ty_sig_def_succ : SigTyping sig_nat (tSucc (tRel 0)) tNat.
Proof. exact (wfTermSucc ty_sig_def). Qed.

(** The axiom [n], two declarations back, is a natural number. *)
Example ty_sig_axiom_n : SigTyping sig_nat (tRel 2) tNat.
Proof.
  exact (sig_const_typed wf_sig_nat
    (in_sig_there _ _ _ _ (in_sig_there _ _ _ _ (in_sig_here (SigAxiom tNat) nil)))).
Qed.

(** δ: [d] unfolds to [S n], where [n] is now the variable 2. *)
Example conv_sig_delta : SigConvTerm sig_nat (tRel 0) (tSucc (tRel 2)) tNat.
Proof. exact (sig_delta wf_sig_nat). Qed.

(** An opaque constant does not unfold: [c] is not convertible to its
    body [0], since its elaboration is a variable, and a variable and
    zero are not convertible at ℕ (by completeness of D5's algorithmic
    conversion). *)
Import AlgorithmicInstances.AlgorithmicTypedConvData.

Example not_conv_sig_opaque : ~ inhabited (SigConvTerm sig_nat (tRel 1) tZero tNat).
Proof.
  unfold SigConvTerm; cbn; intros [h]; destruct (algo_conv_tm_complete h) as [h'].
  inversion h' as [? ? t' ? u' ? A' rA rt ru hh]; subst.
  apply red_whnf in rA; [|constructor]; apply red_whnf in rt; [|do 2 constructor];
    apply red_whnf in ru; [|constructor]; subst.
  inversion hh; subst.
  all: match goal with H : _ |- _ => solve [inversion H] end.
Qed.

(** ** Reduction *)

(** The recursor on [d] reduces: δ unfolds [d] to [S n], and the
    recursor takes its successor step. *)
Example red_sig_delta P hz hs :
  SigRedStar sig_nat (tNatElim P hz hs (tRel 0))
    (tApp (tApp hs (tRel 2)) (tNatElim P hz hs (tRel 2))).
Proof.
  eapply sigRedStep; [apply sigNatElimSubst, sigDelta; reflexivity|].
  eapply sigRedStep; [apply sigNatElimSucc|apply sigRedRefl].
Qed.

(** The opaque constant [c] does not reduce: it is a neutral. *)
Example no_red_sig_opaque u : SigRed sig_nat (tRel 1) u -> False.
Proof. inversion 1; discriminate. Qed.

Example whne_sig_opaque : sig_whne sig_nat (tRel 1).
Proof. now constructor. Qed.

(** [c] is a normal form over the signature; [d] is not, since it
    unfolds. *)
Example whnf_sig_opaque : sig_whnf sig_nat (tRel 1).
Proof. constructor; [now do 2 constructor|reflexivity]. Qed.

Example not_whnf_sig_def : sig_whnf sig_nat (tRel 0) -> False.
Proof. intros h; inversion h as [? _ hr]; cbn in hr; discriminate hr. Qed.

(** The successor of [d] is a natural number over the signature, so it
    normalises there. *)
Example norm_sig_def_succ :
  inhabited { u & SigRedStar sig_nat (tSucc (tRel 0)) u × sig_whnf sig_nat u }.
Proof. exact (sig_tm_norm ty_sig_def_succ). Qed.

(** ** Deciding *)

(** Whether [Σ] is well formed. *)
Definition run_sig_wf (Σ : signature) : bool :=
  match sig_wf_dec Σ with inl _ => true | inr _ => false end.

(** Whether [t] has type [A] over [Σ], the signature and then [A]
    being checked first. *)
Definition run_sig_typing (Σ : signature) (A t : term) : bool :=
  match sig_wf_dec Σ with
  | inl w => match sig_wf_ty_dec Σ A w with
    | inl h => match sig_typing_dec Σ t A w h with inl _ => true | inr _ => false end
    | inr _ => false
    end
  | inr _ => false
  end.

(** The signature is well formed, and a definition whose body has the
    wrong type is not. *)
Example dec_wf_sig_nat : run_sig_wf sig_nat = true.
Proof. vm_compute. reflexivity. Qed.

Example dec_not_wf_sig_bad : run_sig_wf (cons (SigDef tNat tTrue) nil) = false.
Proof. vm_compute. reflexivity. Qed.

(** [S d] is a natural number; [d] and [S n] are equal, by δ, and [c]
    and [0] are not, [c] being opaque. *)
Example dec_ty_sig_def_succ : run_sig_typing sig_nat tNat (tSucc (tRel 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Example dec_conv_sig_delta :
  run_sig_typing sig_nat (tId tNat (tRel 0) (tSucc (tRel 2))) (tRefl tNat (tRel 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Example dec_not_conv_sig_opaque :
  run_sig_typing sig_nat (tId tNat (tRel 1) tZero) (tRefl tNat (tRel 1)) = false.
Proof. vm_compute. reflexivity. Qed.
