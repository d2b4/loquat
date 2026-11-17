(** Weak-head normalisation over a signature of D5: a well-typed term,
    or a well-formed type, over a signature reduces, δ-steps included, to
    a weak-head normal form over the signature, one whose head, if it
    has one, is an axiom or an opaque constant. The proof takes D5's
    normalisation of the elaboration and lifts the D5 reduction sequence
    back over the signature: δ-steps at the head terminate, since each
    unfolds a constant to a body declared earlier, whose head constant,
    if any, is older; and a term whose head is not a definition takes,
    over the signature, the step its elaboration takes in D5.

    Source: Written here, for the signatures of
    MLTTTarget.Signature.Judgments.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import NormalisationDefinition
  Normalisation.
From Loquat.MLTTTarget.Signature Require Import Judgments Properties Reduction.
Import DeclarativeTypingData.

(** ** The head of a term *)

(** The variable at the head of a term: at the end of its spine of
    eliminations. *)
Fixpoint whd_var (t : term) : option nat :=
  match t with
  | tRel n => Some n
  | tApp f _ | tNatElim _ _ _ f | tEmptyElim _ f | tFst f | tSnd f
  | tIdElim _ _ _ _ _ f | tBoolElim _ _ _ f | tSumElim _ _ _ _ _ f
  | tEl f | cLift f => whd_var f
  | _ => None
  end.

(** A term whose head is not a definition. *)
Definition head_rigid (Σ : signature) (t : term) : Prop :=
  match whd_var t with Some n => sig_body Σ n = None | None => True end.

(** The term with its head variable replaced. *)
Fixpoint repl_head (t b : term) : term :=
  match t with
  | tRel _ => b
  | tApp f a => tApp (repl_head f b) a
  | tNatElim P hz hs f => tNatElim P hz hs (repl_head f b)
  | tEmptyElim P f => tEmptyElim P (repl_head f b)
  | tFst f => tFst (repl_head f b)
  | tSnd f => tSnd (repl_head f b)
  | tIdElim A x P hr y f => tIdElim A x P hr y (repl_head f b)
  | tBoolElim P ht hf f => tBoolElim P ht hf (repl_head f b)
  | tSumElim A B P hl hr f => tSumElim A B P hl hr (repl_head f b)
  | tEl f => tEl (repl_head f b)
  | cLift f => cLift (repl_head f b)
  | _ => t
  end.

(** Renaming moves the head variable. *)
Lemma whd_var_ren (t : term) (ρ : nat -> nat) :
  whd_var t⟨ρ⟩ = option_map ρ (whd_var t).
Proof. induction t; cbn; auto. Qed.

(** The head of a definition's body, shifted past the declarations
    after it, is an older constant. *)
Lemma sig_body_head {Σ n b m} : sig_body Σ n = Some b -> whd_var b = Some m -> n < m.
Proof.
  induction Σ as [|e Σ IH] in n, b, m |- *; [destruct n; discriminate|].
  destruct n as [|n]; cbn.
  - destruct e; try discriminate; intros [=<-].
    rewrite whd_var_ren; destruct (whd_var t); cbn; intros [=<-]; unfold shift; lia.
  - destruct (sig_body Σ n) as [b'|] eqn:e'; [|destruct e; discriminate].
    assert (h : option_map (fun t => t⟨↑⟩) (Some b') = Some b -> b = b'⟨↑⟩)
      by now intros [=<-].
    destruct e; intros hb; rewrite (h hb), whd_var_ren;
      destruct (whd_var b') eqn:eb; cbn; intros [=<-]; specialize (IH _ _ _ e' eb);
      unfold shift; lia.
Qed.

Lemma sig_body_lt {Σ n b} : sig_body Σ n = Some b -> n < length Σ.
Proof.
  induction Σ as [|e Σ IH] in n, b |- *; [destruct n; discriminate|].
  destruct n as [|n]; cbn; [lia|].
  destruct (sig_body Σ n) as [b'|] eqn:e'; [|destruct e; discriminate].
  intros _; specialize (IH _ _ e'); lia.
Qed.

(** ** δ-steps at the head terminate *)

(** Replacing a definition at the head by its body is a δ-step, under
    the eliminations of the spine, and leaves the elaboration unchanged. *)
Lemma repl_head_red {Σ t n b} : whd_var t = Some n -> sig_body Σ n = Some b ->
  SigRed Σ t (repl_head t b).
Proof.
  induction t; cbn; try discriminate; intros h hb.
  1: injection h as <-; now constructor.
  all: constructor; auto.
Qed.

Lemma repl_head_whd {t n b} : whd_var t = Some n -> whd_var (repl_head t b) = whd_var b.
Proof. induction t; cbn; try discriminate; auto. Qed.

Lemma repl_head_subst {t n b} (σ : nat -> term) : whd_var t = Some n -> σ n = b[σ] ->
  (repl_head t b)[σ] = t[σ].
Proof.
  induction t; cbn; try discriminate; intros h hb.
  1: injection h as <-; now symmetry.
  all: f_equal; auto.
Qed.

(** The distance from the head constant to the end of the signature;
    each δ-step at the head decreases it. *)
Definition head_measure (Σ : signature) (t : term) : nat :=
  match whd_var t with Some n => length Σ - n | None => 0 end.

(** Every term reduces by δ-steps at the head to one whose head is not
    a definition, with the same elaboration. *)
Lemma sig_unfold_head Σ t : { t' & SigRedStar Σ t t' ×
  (t'[sig_subst Σ] = t[sig_subst Σ]) × head_rigid Σ t' }.
Proof.
  remember (head_measure Σ t) as k eqn:ek.
  induction k as [k IH] using (well_founded_induction_type Wf_nat.lt_wf) in t, ek |- *.
  unfold head_measure, head_rigid in *; destruct (whd_var t) as [n|] eqn:et.
  2: exists t; repeat split; [constructor|now rewrite et].
  destruct (sig_body Σ n) as [b|] eqn:eb.
  2: exists t; repeat split; [constructor|now rewrite et].
  destruct (IH (head_measure Σ (repl_head t b))) with (t := repl_head t b)
    as (t' & r & e & h); [|reflexivity|].
  - pose proof (sig_body_lt eb); unfold head_measure; rewrite (repl_head_whd et).
    destruct (whd_var b) as [m|] eqn:ebm; [pose proof (sig_body_head eb ebm)|]; lia.
  - exists t'; repeat split;
      [eapply sigRedStep; [exact (repl_head_red et eb)|exact r]| |exact h].
    rewrite e; apply repl_head_subst with (1 := et); exact (sig_subst_body eb).
Qed.

(** ** Normal forms over a signature *)

(** A term whose head is not a definition is a neutral over the
    signature when its elaboration is a neutral. *)
Lemma sig_whne_rigid {Σ n} : head_rigid Σ n -> whne n[sig_subst Σ] -> sig_whne Σ n.
Proof.
  unfold head_rigid; induction n; cbn; intros hr hn.
  all: try solve [inversion hn].
  1: now constructor.
  all: inversion hn; subst; constructor; auto.
  destruct n; cbn in *; try reflexivity; try discriminate.
Qed.

Lemma sig_whne_whne {Σ n} : sig_whne Σ n -> whne n.
Proof. induction 1; now constructor. Qed.

(** Weak-head normal forms over a signature: D5's, with a head, if
    any, that is not a definition. *)
Inductive sig_whnf (Σ : signature) : term -> Type :=
  | sig_whnf_nf {t} : whnf t -> head_rigid Σ t -> sig_whnf Σ t.

(** A term whose head is not a definition is a normal form over the
    signature when its elaboration is a normal form. *)
Lemma sig_whnf_rigid {Σ t} : head_rigid Σ t -> whnf t[sig_subst Σ] -> sig_whnf Σ t.
Proof.
  intros hr hf; constructor; [|exact hr].
  destruct t; cbn in hf; try now constructor.
  all: apply whnf_whne; try now constructor.
  all: apply (sig_whne_whne (Σ := Σ)), (sig_whne_rigid hr); cbn; now inversion hf.
Qed.

(** ** The steps of the elaboration, over the signature *)

(** A term whose head is not a definition takes, over the signature,
    the step its elaboration takes in D5. *)
Lemma sig_red_rigid {Σ t v} : head_rigid Σ t -> [t[sig_subst Σ] ⤳ v] ->
  { t' & SigRed Σ t t' × (t'[sig_subst Σ] = v) }.
Proof.
  unfold head_rigid; induction t in v |- *; cbn; intros hr hs.
  all: try solve [inversion hs].
  1: destruct (sig_subst_rigid hr) as [w e]; rewrite e in hs; inversion hs.
  all: inversion hs; subst.
  all: try (match goal with H : [ ?x[?σ] ⤳ _ ], IH : forall v, _ -> [ ?x[?σ] ⤳ v ] -> _ |- _ =>
      destruct (IH _ hr H) as (t' & r & <-) end;
      eexists; split; [constructor; exact r|reflexivity]).
  all: match goal with H : _ = ?x[?σ] |- _ =>
      destruct x; cbn in H, hr; try discriminate H;
      try (destruct (sig_subst_rigid hr) as [w ew]; rewrite ew in H; discriminate H) end.
  all: try (match goal with H : _ = _ |- _ => injection H; intros; subst end).
  all: try (eexists; split;
    [apply sigElLift, (sig_whne_rigid (Σ := Σ)); [exact hr|assumption]|reflexivity]).
  all: eexists; split; [solve [econstructor] | now asimpl].
Qed.

Lemma sig_red_star_trans {Σ t u v} : SigRedStar Σ t u -> SigRedStar Σ u v -> SigRedStar Σ t v.
Proof. induction 1; [easy|]; intros; econstructor; eauto. Qed.

(** ** Normalisation *)

(** A term whose elaboration reduces to a weak-head normal form of D5
    reduces over the signature to one over the signature. *)
Theorem sig_norm_elab {Σ t v} : [t[sig_subst Σ] ⤳* v] -> whnf v ->
  { u & SigRedStar Σ t u × sig_whnf Σ u }.
Proof.
  intros r; remember t[sig_subst Σ] as s eqn:es.
  induction r as [s|s s' v o r IH] in t, es |- *; intros hv; subst.
  all: destruct (sig_unfold_head Σ t) as (t' & r1 & e & h).
  - exists t'; split; [exact r1|]; apply (sig_whnf_rigid h); now rewrite e.
  - rewrite <- e in o; destruct (sig_red_rigid h o) as (t'' & r2 & e2).
    destruct (IH t'' (eq_sym e2) hv) as (u & r3 & hu).
    exists u; split; [|exact hu].
    exact (sig_red_star_trans r1 (sigRedStep _ r2 r3)).
Qed.

(** So well-typed terms and well-formed types over a signature
    normalise, from D5's normalisation. *)
Theorem sig_tm_norm {Σ t A} : SigTyping Σ t A ->
  inhabited { u & SigRedStar Σ t u × sig_whnf Σ u }.
Proof.
  intros h; destruct (tm_norm h) as [[v r hv]].
  constructor; exact (sig_norm_elab r hv).
Qed.

Theorem sig_ty_norm {Σ A} : SigWfType Σ A ->
  inhabited { B & SigRedStar Σ A B × sig_whnf Σ B }.
Proof.
  intros h; destruct (ty_norm h) as [[v r hv]].
  constructor; exact (sig_norm_elab r hv).
Qed.
