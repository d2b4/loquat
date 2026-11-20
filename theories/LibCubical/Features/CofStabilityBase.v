(** Stability of the feature pilot's judgments at stage 1 under a
    change of the context of cofibrations, the base's part: [cof_le ψ φ]
    ([ψ] entails every cofibration of [φ]) and its laws at one more
    cofibration and past a dimension binder, the five judgments'
    statements of stability (a judgment made under [φ] holds under any
    [ψ] with [cof_le ψ φ]), the tactic of each former's cases, and the
    cases of the base's rules. A product's induction over its judgments
    assembles the cases of every former.

    Source: Written here, following C5's [CofStability.v]
    (CartesianTarget), its [judg_cof_le] at these formers, and
    C1a-Conj's [Stability.v] (CartesianInterval_Conj), whose [cof_le]
    and laws these are; Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.4 (the admissible weakening, exchange and
    substitution for cofibrations, p. 439). Part (p4) of the reuse
    plan, version (ii): one module type per former.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.Features Require Export Typing IntervalLaws.
Import ListNotations.

(** * The tactic of a case

    Unfold the statements of stability, take the new context [ψ] and
    its [cof_le ψ φ], apply the rule, and close its premises with the
    hypotheses, at [ψ] under one more cofibration or past a dimension
    binder by the laws of [cof_le], and an entailment by its cut. *)

Create HintDb cle_motives.
Create HintDb cle_hints.
Create HintDb cle_cases.

Ltac ccase R :=
  intros; autounfold with cle_motives in *;
  let psi := fresh "psi" in let Hle := fresh "Hle" in
  intros psi Hle; eapply R; eauto with cle_hints.

(** * The base *)

Module CofBase (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD).

  (** [cof_le ψ φ]: [ψ] entails every cofibration of [φ]. *)
  Definition cof_le (psi phi : list cof) : Prop :=
    forall c, In c phi -> entails psi c.

  Lemma entails_le phi psi a : entails phi a -> cof_le psi phi -> entails psi a.
  Proof. intros H Hle; exact (entails_cut_all _ _ H _ Hle). Qed.

  Lemma cof_le_tl phi a : cof_le (a :: phi) phi.
  Proof. intros c Hc; apply entails_hyp; now right. Qed.

  Lemma cof_le_cons phi psi a : cof_le psi phi -> cof_le (a :: psi) (a :: phi).
  Proof.
    intros H c [<- | Hc]; [now apply entails_hyp; left |].
    exact (entails_le _ _ _ (H c Hc) (cof_le_tl psi a)).
  Qed.

  Lemma cof_le_shift phi psi : cof_le psi phi -> cof_le (cshift_ctx psi) (cshift_ctx phi).
  Proof.
    intros H c Hc; apply in_map_iff in Hc; destruct Hc as (c0 & <- & Hc).
    exact (entails_subst _ _ (H _ Hc) dshift).
  Qed.

  (** ** The statements of stability *)

  Definition cle_wf_ctx phi Gamma := forall psi, cof_le psi phi -> wf_ctx psi Gamma.
  Definition cle_wf_ty phi Gamma A := forall psi, cof_le psi phi -> wf_ty psi Gamma A.
  Definition cle_has_ty phi Gamma t A := forall psi,
    cof_le psi phi -> has_ty psi Gamma t A.
  Definition cle_ty_eq phi Gamma A A1 := forall psi,
    cof_le psi phi -> ty_eq psi Gamma A A1.
  Definition cle_tm_eq phi Gamma t u A := forall psi,
    cof_le psi phi -> tm_eq psi Gamma t u A.

  (** ** The base's cases *)

  Local Hint Unfold cle_wf_ctx cle_wf_ty cle_has_ty cle_ty_eq cle_tm_eq : cle_motives.
  Local Hint Resolve cof_le_cons cof_le_shift entails_le : cle_hints.

  Lemma cle_C_nil phi : cle_wf_ctx phi [].
  Proof. ccase C_nil. Qed.
  Lemma cle_C_cons phi Gamma A :
    cle_wf_ctx phi Gamma -> cle_wf_ty phi Gamma A -> cle_wf_ctx phi (A :: Gamma).
  Proof. ccase C_cons. Qed.
  Lemma cle_T_var phi Gamma n A :
    cle_wf_ctx phi Gamma -> in_ctx Gamma n A -> cle_has_ty phi Gamma (var n) A.
  Proof. ccase T_var. Qed.
  Lemma cle_T_conv phi Gamma t A A' :
    cle_has_ty phi Gamma t A -> cle_ty_eq phi Gamma A A' -> cle_has_ty phi Gamma t A'.
  Proof. ccase T_conv. Qed.
  Lemma cle_TE_refl phi Gamma A : cle_wf_ty phi Gamma A -> cle_ty_eq phi Gamma A A.
  Proof. ccase TE_refl. Qed.
  Lemma cle_TE_sym phi Gamma A A' : cle_ty_eq phi Gamma A A' -> cle_ty_eq phi Gamma A' A.
  Proof. ccase TE_sym. Qed.
  Lemma cle_TE_trans phi Gamma A A' A'' :
    cle_ty_eq phi Gamma A A' -> cle_ty_eq phi Gamma A' A'' -> cle_ty_eq phi Gamma A A''.
  Proof. ccase TE_trans. Qed.
  Lemma cle_E_refl phi Gamma t A : cle_has_ty phi Gamma t A -> cle_tm_eq phi Gamma t t A.
  Proof. ccase E_refl. Qed.
  Lemma cle_E_sym phi Gamma t u A : cle_tm_eq phi Gamma t u A -> cle_tm_eq phi Gamma u t A.
  Proof. ccase E_sym. Qed.
  Lemma cle_E_trans phi Gamma t u v A :
    cle_tm_eq phi Gamma t u A -> cle_tm_eq phi Gamma u v A -> cle_tm_eq phi Gamma t v A.
  Proof. ccase E_trans. Qed.
  Lemma cle_E_conv phi Gamma t u A A' :
    cle_tm_eq phi Gamma t u A -> cle_ty_eq phi Gamma A A' -> cle_tm_eq phi Gamma t u A'.
  Proof. ccase E_conv. Qed.
End CofBase.

Module Type CofBaseT (I : Interval) (D : IntervalDefsT I) (IL : IntervalLaws I) (B : Base I)
    (BD : BaseDefsT I D B) (J : BaseTyping I D B BD).
  Include CofBase I D IL B BD J.
End CofBaseT.

(** The base's hints, which each former's cases apply in their own
    body, and the base's cases for a product's induction. *)
Module CofHints (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD)
    (Import CB : CofBaseT I D IL B BD J).
  Global Hint Unfold cle_wf_ctx cle_wf_ty cle_has_ty cle_ty_eq cle_tm_eq : cle_motives.
  Global Hint Resolve cof_le_cons cof_le_shift entails_le : cle_hints.
End CofHints.

Module BaseCof (Import I : Interval) (Import D : IntervalDefsT I) (Import IL : IntervalLaws I)
    (Import B : Base I) (Import BD : BaseDefsT I D B) (Import J : BaseTyping I D B BD)
    (Import CB : CofBaseT I D IL B BD J).
  Global Hint Resolve cle_C_nil cle_C_cons cle_T_var cle_T_conv cle_TE_refl cle_TE_sym
    cle_TE_trans cle_E_refl cle_E_sym cle_E_trans cle_E_conv : cle_cases.
End BaseCof.
