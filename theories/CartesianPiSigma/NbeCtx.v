(** The laws of C1c's relations of NbePer.v, by name: [cper] at a
    closure equal to some closure is a partial equivalence, the same as
    at that closure; equality of type closures is symmetric and
    transitive; and equality of environments at a valid context is a
    partial equivalence.

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46): valid contexts [⊨ Γ, T] and their PERs of
    environments [(ρ, a) = (ρ', a') ∈ ⟦Γ, T⟧], defined by induction on
    the length of the context. Departure: a context is valid at one
    stage; the semantic judgments will ask it at each stage they
    consider.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbePer, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export NbePer.
Import ListNotations.

(** * Partial equivalence *)

Corollary cper_teq A rho delta A' rho' delta' c c' :
  cteq A rho delta A' rho' delta' ->
  cper A rho delta c c' <-> cper A' rho' delta' c c'.
Proof. intros H; apply (cteq_claws _ _ _ _ _ _ H). Qed.

Corollary cper_sym A rho delta A' rho' delta' c c' :
  cteq A rho delta A' rho' delta' -> cper A rho delta c c' -> cper A rho delta c' c.
Proof. intros H; apply (cteq_claws _ _ _ _ _ _ H). Qed.

Corollary cper_trans A rho delta A' rho' delta' c c' c'' :
  cteq A rho delta A' rho' delta' ->
  cper A rho delta c c' -> cper A rho delta c' c'' -> cper A rho delta c c''.
Proof. intros H; apply (cteq_claws _ _ _ _ _ _ H). Qed.

Corollary cper_refl A rho delta A' rho' delta' c c' :
  cteq A rho delta A' rho' delta' -> cper A rho delta c c' -> cper A rho delta c c.
Proof. intros H; apply (claws_refl _ _ _ _ _ _ _ c' (cteq_claws _ _ _ _ _ _ H)). Qed.

(** * Equality of type closures *)

Theorem cteq_sym A : forall rho delta A' rho' delta',
  cteq A rho delta A' rho' delta' -> cteq A' rho' delta' A rho delta.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    intros rho delta A' rho' delta' H;
    destruct A' as [| A' B' | A' B' | A' a0' a1']; try contradiction H.
  - exact I.
  - destruct H as (HA & HB). split; [intros xi sigma; apply IHA, HA |].
    intros xi sigma a a' Ha. apply (cper_teq _ _ _ _ _ _ _ _ (HA xi sigma)) in Ha.
    apply IHB, HB, (cper_sym _ _ _ _ _ _ _ _ (HA xi sigma)), Ha.
  - destruct H as (HA & HB). split; [apply IHA, HA |].
    intros a a' Ha. apply (cper_teq _ _ _ _ _ _ _ _ HA) in Ha.
    apply IHB, HB, (cper_sym _ _ _ _ _ _ _ _ HA), Ha.
  - destruct H as (HS & H0 & H1 & Q0 & Q1).
    split; [intros sigma r; apply IHA, HS |].
    split; [apply IHA, H0 | split; [apply IHA, H1 | split]].
    + apply (cper_teq _ _ _ _ _ _ _ _ H0), (cper_sym _ _ _ _ _ _ _ _ H0), Q0.
    + apply (cper_teq _ _ _ _ _ _ _ _ H1), (cper_sym _ _ _ _ _ _ _ _ H1), Q1.
Qed.

Theorem cteq_trans A : forall rho delta A' rho' delta' A'' rho'' delta'',
  cteq A rho delta A' rho' delta' -> cteq A' rho' delta' A'' rho'' delta'' ->
  cteq A rho delta A'' rho'' delta''.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    intros rho delta A' rho' delta' A'' rho'' delta'' H H';
    destruct A' as [| A' B' | A' B' | A' a0' a1']; try contradiction H;
    destruct A'' as [| A'' B'' | A'' B'' | A'' a0'' a1'']; try contradiction H'.
  - exact I.
  - destruct H as (HA & HB), H' as (HA' & HB').
    split; [intros xi sigma; eapply IHA; [apply HA | apply HA'] |].
    intros xi sigma a a' Ha. eapply IHB.
    + apply HB, (cper_refl _ _ _ _ _ _ _ _ (HA xi sigma) Ha).
    + apply HB', (cper_teq _ _ _ _ _ _ _ _ (HA xi sigma)), Ha.
  - destruct H as (HA & HB), H' as (HA' & HB').
    split; [eapply IHA; [apply HA | apply HA'] |].
    intros a a' Ha. eapply IHB.
    + apply HB, (cper_refl _ _ _ _ _ _ _ _ HA Ha).
    + apply HB', (cper_teq _ _ _ _ _ _ _ _ HA), Ha.
  - destruct H as (HS & H0 & H1 & Q0 & Q1), H' as (HS' & H0' & H1' & Q0' & Q1').
    split; [intros sigma r; eapply IHA; [apply HS | apply HS'] |].
    split; [eapply IHA; [apply H0 | apply H0'] |].
    split; [eapply IHA; [apply H1 | apply H1'] | split].
    + eapply (cper_trans _ _ _ _ _ _ _ _ _ H0); [exact Q0 |].
      apply (cper_teq _ _ _ _ _ _ _ _ H0), Q0'.
    + eapply (cper_trans _ _ _ _ _ _ _ _ _ H1); [exact Q1 |].
      apply (cper_teq _ _ _ _ _ _ _ _ H1), Q1'.
Qed.

Corollary cteq_refl A rho delta A' rho' delta' :
  cteq A rho delta A' rho' delta' -> cteq A rho delta A rho delta.
Proof. intros H; eapply cteq_trans; [exact H | apply cteq_sym, H]. Qed.

(** * Environments of a context *)

Definition ctl (rho : cenv) : cenv := fun k => rho (S k).

(** [cenv_per Γ δ ρ ρ']: the environments are equal at [Γ], each type
    read under the left environment of the context before it, as
    Abel's [(ρ, a) = (ρ', a') ∈ ⟦Γ, T⟧]. *)
Fixpoint cenv_per (Gamma : list ty) (delta : stage) (rho rho' : cenv) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      cenv_per Gamma delta (ctl rho) (ctl rho') /\
      cper A (ctl rho) delta (rho 0) (rho' 0)
  end.

(** [Γ] is valid at [δ]: each type, read under equal environments of
    the context before it, gives equal closures, as Abel's [⊨ Γ, T]. *)
Fixpoint cctx (Gamma : list ty) (delta : stage) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      cctx Gamma delta /\
      forall rho rho', cenv_per Gamma delta rho rho' -> cteq A rho delta A rho' delta
  end.

Theorem cenv_per_sym Gamma delta rho rho' :
  cctx Gamma delta -> cenv_per Gamma delta rho rho' -> cenv_per Gamma delta rho' rho.
Proof.
  revert rho rho'; induction Gamma as [| A Gamma IH]; intros rho rho' HG H; [exact I |].
  destruct HG as (HG & HA), H as (H1 & H2). split; [apply IH; assumption |].
  apply (cper_teq _ _ _ _ _ _ _ _ (HA _ _ H1)), (cper_sym _ _ _ _ _ _ _ _ (HA _ _ H1)), H2.
Qed.

Theorem cenv_per_trans Gamma delta rho rho' rho'' :
  cctx Gamma delta -> cenv_per Gamma delta rho rho' -> cenv_per Gamma delta rho' rho'' ->
  cenv_per Gamma delta rho rho''.
Proof.
  revert rho rho' rho''; induction Gamma as [| A Gamma IH];
    intros rho rho' rho'' HG H H'; [exact I |].
  destruct HG as (HG & HA), H as (H1 & H2), H' as (H1' & H2').
  split; [eapply IH; eassumption |].
  eapply (cper_trans _ _ _ _ _ _ _ _ _ (HA _ _ H1)); [exact H2 |].
  apply (cper_teq _ _ _ _ _ _ _ _ (HA _ _ H1)), H2'.
Qed.
