(** The laws of C3's relations of NbePer.v, by name: [cper] at a
    closure equal to some closure is a partial equivalence, the same as
    at that closure; equality of type closures is reflexive where it
    holds; and equality of environments at a valid context is a partial
    equivalence.

    Source: Written here, following C2's NbeCtx.v (CartesianGlue),
    unchanged, and through it C1c's NbeCtx.v (CartesianPiSigma),
    unchanged but for its imports. C1c's file
    follows Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46): valid contexts [⊨ Γ, T] and their PERs of
    environments [(ρ, a) = (ρ', a') ∈ ⟦Γ, T⟧], defined by induction on
    the length of the context. Departure: a context is valid at one
    stage; the semantic judgments will ask it at each stage they
    consider.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbePerLaws,
    CartesianCircle.NbeRegular, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export NbePerLaws NbeRegular.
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

Corollary cper_refl_r A rho delta A' rho' delta' c c' :
  cteq A rho delta A' rho' delta' -> cper A rho delta c c' -> cper A rho delta c' c'.
Proof. intros H P; exact (cper_trans _ _ _ _ _ _ _ _ _ H (cper_sym _ _ _ _ _ _ _ _ H P) P). Qed.

(** * Equality of type closures *)

Corollary cteq_refl A rho delta A' rho' delta' :
  cteq A rho delta A' rho' delta' -> cteq A rho delta A rho delta.
Proof. intros H; eapply cteq_trans; [exact H | apply cteq_sym, H]. Qed.

(** A family related at related arguments is one type at two arguments
    related to a common one. *)
Corollary cteq_fam_common A rho delta B B' rho' D e e' W :
  (forall W W', cper A rho delta W W' -> cteq B (ccons W rho) D B' (ccons W' rho') D) ->
  cper A rho delta e e' -> cper A rho delta W e' -> cteq B (ccons W rho) D B (ccons e rho) D.
Proof. intros HB He HW; exact (cteq_trans _ _ _ _ _ _ _ _ _ (HB _ _ HW) (cteq_sym _ _ _ _ _ _ (HB _ _ He))). Qed.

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

(** [Γ] is valid at [δ]: each type, read under equal regular
    environments of the context before it, gives equal closures, as
    Abel's [⊨ Γ, T]. *)
Fixpoint cctx (Gamma : list ty) (delta : stage) : Prop :=
  match Gamma with
  | nil => True
  | A :: Gamma =>
      cctx Gamma delta /\
      forall rho rho', cereg rho -> cereg rho' -> cenv_per Gamma delta rho rho' ->
        cteq A rho delta A rho' delta
  end.

Lemma cereg_ctl rho : cereg rho -> cereg (ctl rho).
Proof. intros G k; apply G. Qed.

Theorem cenv_per_sym Gamma delta rho rho' : cctx Gamma delta -> cereg rho -> cereg rho' ->
  cenv_per Gamma delta rho rho' -> cenv_per Gamma delta rho' rho.
Proof.
  revert rho rho'; induction Gamma as [| A Gamma IH]; intros rho rho' HG G G' H; [exact I |].
  destruct HG as (HG & HA), H as (H1 & H2).
  pose proof (HA _ _ (cereg_ctl _ G) (cereg_ctl _ G') H1) as T.
  split; [apply IH; [| apply cereg_ctl | apply cereg_ctl |]; assumption |].
  apply (cper_teq _ _ _ _ _ _ _ _ T), (cper_sym _ _ _ _ _ _ _ _ T), H2.
Qed.

Theorem cenv_per_trans Gamma delta rho rho' rho'' :
  cctx Gamma delta -> cereg rho -> cereg rho' -> cereg rho'' ->
  cenv_per Gamma delta rho rho' -> cenv_per Gamma delta rho' rho'' ->
  cenv_per Gamma delta rho rho''.
Proof.
  revert rho rho' rho''; induction Gamma as [| A Gamma IH];
    intros rho rho' rho'' HG G G' G'' H H'; [exact I |].
  destruct HG as (HG & HA), H as (H1 & H2), H' as (H1' & H2').
  pose proof (HA _ _ (cereg_ctl _ G) (cereg_ctl _ G') H1) as T.
  split; [eapply IH; [| apply cereg_ctl, G | apply cereg_ctl, G' | apply cereg_ctl, G'' | |];
          eassumption |].
  eapply (cper_trans _ _ _ _ _ _ _ _ _ T); [exact H2 |].
  apply (cper_teq _ _ _ _ _ _ _ _ T), H2'.
Qed.
