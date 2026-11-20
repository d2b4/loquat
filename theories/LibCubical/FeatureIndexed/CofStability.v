(** Stability of the feature pilot's judgments at stage 1 under a
    change of the context of cofibrations, at every feature set, given
    the laws of its interval: [cof_le ψ φ] ([ψ] entails every
    cofibration of [φ]) and its laws at one more cofibration and past a
    dimension binder, the five judgments' statements of stability (a
    judgment made under [φ] holds under any [ψ] with [cof_le ψ φ]), and
    their proof by one induction over the judgments, each rule's case
    by the rule itself, its guards those of the conclusion; and the
    first of the two facts of contexts that the renaming takes as
    hypotheses, a context well formed under one more cofibration.

    Source: Written here, following C5's [CofStability.v]
    (CartesianTarget), its [judg_cof_le] at these formers, and
    C1a-Conj's [Stability.v] (CartesianInterval_Conj), whose [cof_le]
    and laws these are; Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.4 (the admissible weakening, exchange and
    substitution for cofibrations, p. 439). Part (p4) of the reuse
    plan, version (iii): one syntax indexed by a feature record.

    System: LibCubical. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibCubical.FeatureIndexed Require Export IntervalLaws Renaming.
Import IndexLaws.

(** In a module of its own, since version (ii)'s functors state lemmas
    of the same names. *)
Module IndexCof.

Section CofStability.
Context {F : Features} (L : IntervalLaws (fint F)).
Local Notation cof := (fcof F).
Local Notation ty := (ty F).
Local Notation tm := (tm F).

(** [cof_le ψ φ]: [ψ] entails every cofibration of [φ]. *)
Definition cof_le (psi phi : list cof) : Prop :=
  forall c, In c phi -> entails psi c.

Lemma entails_le phi psi a : entails phi a -> cof_le psi phi -> entails psi a.
Proof. intros H Hle; exact (entails_cut_all L _ _ H _ Hle). Qed.

Lemma cof_le_tl phi a : cof_le (a :: phi) phi.
Proof. intros c Hc; apply (entails_hyp L); now right. Qed.

Lemma cof_le_cons phi psi a : cof_le psi phi -> cof_le (a :: psi) (a :: phi).
Proof.
  intros H c [<- | Hc]; [now apply (entails_hyp L); left |].
  exact (entails_le _ _ _ (H c Hc) (cof_le_tl psi a)).
Qed.

Lemma cof_le_shift phi psi : cof_le psi phi -> cof_le (cshift_ctx psi) (cshift_ctx phi).
Proof.
  intros H c Hc; apply in_map_iff in Hc; destruct Hc as (c0 & <- & Hc).
  exact (entails_subst L _ _ (H _ Hc) dshift).
Qed.

(** * The statements of stability *)

Definition cle_wf_ctx phi Gamma := forall psi, cof_le psi phi -> wf_ctx F psi Gamma.
Definition cle_wf_ty phi Gamma (A : ty) := forall psi,
  cof_le psi phi -> wf_ty F psi Gamma A.
Definition cle_has_ty phi Gamma (t : tm) A := forall psi,
  cof_le psi phi -> has_ty F psi Gamma t A.
Definition cle_ty_eq phi Gamma (A A1 : ty) := forall psi,
  cof_le psi phi -> ty_eq F psi Gamma A A1.
Definition cle_tm_eq phi Gamma (t u : tm) A := forall psi,
  cof_le psi phi -> tm_eq F psi Gamma t u A.

(** * Stability under cofibrations

    Each rule's case: take the new context [ψ] and its [cof_le ψ φ],
    apply the rule, and close its premises with the hypotheses, at [ψ]
    under one more cofibration or past a dimension binder by the laws
    of [cof_le], and an entailment by its cut. *)

#[local] Hint Unfold cle_wf_ctx cle_wf_ty cle_has_ty cle_ty_eq cle_tm_eq : cle_motives.
#[local] Hint Resolve cof_le_cons cof_le_shift entails_le : cle_hints.

Local Ltac ccase R :=
  intros; autounfold with cle_motives in *;
  let psi := fresh "psi" in let Hle := fresh "Hle" in
  intros psi Hle; eapply R; eauto with cle_hints.

Theorem judg_cof_le :
  (forall phi Gamma, wf_ctx F phi Gamma -> cle_wf_ctx phi Gamma) /\
  (forall phi Gamma A, wf_ty F phi Gamma A -> cle_wf_ty phi Gamma A) /\
  (forall phi Gamma t A, has_ty F phi Gamma t A -> cle_has_ty phi Gamma t A) /\
  (forall phi Gamma A B, ty_eq F phi Gamma A B -> cle_ty_eq phi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq F phi Gamma t u A -> cle_tm_eq phi Gamma t u A).
Proof.
  apply judg_mut; [>
    ccase C_nil | ccase C_cons |
    ccase W_bool | ccase W_pi | ccase W_U | ccase W_El | ccase W_sum |
    ccase T_var | ccase T_true | ccase T_false | ccase T_if | ccase T_lam |
    ccase T_app | ccase T_com | ccase T_abort | ccase T_split | ccase T_conv |
    ccase T_cU | ccase T_cbool | ccase T_cpi | ccase T_clift | ccase T_inl |
    ccase T_inr | ccase T_sumrec | ccase T_csum |
    ccase TE_refl | ccase TE_sym | ccase TE_trans | ccase TE_pi | ccase TE_absurd |
    ccase TE_split | ccase TE_El | ccase TE_El_U | ccase TE_El_bool | ccase TE_El_pi |
    ccase TE_El_lift | ccase TE_sum | ccase TE_El_sum |
    ccase E_refl | ccase E_sym | ccase E_trans | ccase E_conv | ccase E_if |
    ccase E_lam | ccase E_app | ccase E_com | ccase E_split | ccase E_cpi |
    ccase E_clift | ccase E_inl | ccase E_inr | ccase E_sumrec | ccase E_csum |
    ccase E_if_true | ccase E_if_false | ccase E_sumrec_inl | ccase E_sumrec_inr |
    ccase E_app_beta | ccase E_lam_eta | ccase E_com_refl | ccase E_com_tube |
    ccase E_com_true | ccase E_com_false | ccase E_com_inl | ccase E_com_inr |
    ccase E_com_pi | ccase E_lift_U | ccase E_lift_bool | ccase E_lift_pi |
    ccase E_lift_sum | ccase E_absurd | ccase E_split_l | ccase E_split_r |
    ccase E_split_eta ].
Qed.

(** A context stays well formed under one more cofibration: the first
    hypothesis of the renaming. *)
Corollary wf_ctx_cof_cons : IndexRen.cof_stable (F := F).
Proof. intros phi a Delta H; exact (proj1 judg_cof_le _ _ H _ (cof_le_tl phi a)). Qed.

End CofStability.

End IndexCof.
