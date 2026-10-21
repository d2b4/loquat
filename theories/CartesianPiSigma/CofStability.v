(** Stability of the judgments of C1c under a change of the context of
    cofibrations: a judgment made under [φ] holds under any [ψ] that
    entails every cofibration of [φ]. Weakening, exchange and
    contraction of cofibrations, and the cut of an entailed one, are
    instances.

    Source: Written here, following the admissible weakening, exchange
    and substitution for cofibrations of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.4, p. 439; C1b's [CofStability.v] with
    the rules of Π and Σ.

    System: CartesianPiSigma. Layer: syntactic metatheory.
    Dependencies: CartesianPiSigma.Induction, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export Induction.
Import ListNotations.

(** [cof_le ψ φ]: [ψ] entails every cofibration of [φ]. *)
Definition cof_le (psi phi : list cof) : Prop :=
  forall c, In c phi -> entails psi c.

Lemma cof_le_refl phi : cof_le phi phi.
Proof. intros c Hc; now apply E_hyp. Qed.

Lemma cof_le_incl phi psi : incl phi psi -> cof_le psi phi.
Proof. intros H c Hc; apply E_hyp; auto. Qed.

Lemma entails_le phi psi a : entails phi a -> cof_le psi phi -> entails psi a.
Proof. intros H Hle; exact (entails_cut_all _ _ H _ Hle). Qed.

Lemma cof_le_cons phi psi a : cof_le psi phi -> cof_le (a :: psi) (a :: phi).
Proof.
  intros H c [<- | Hc]; [now apply E_hyp; left|].
  apply (entails_weaken psi); [now apply H | intros x Hx; now right].
Qed.

Lemma cof_le_shift phi psi :
  cof_le psi phi -> cof_le (cshift_ctx psi) (cshift_ctx phi).
Proof.
  intros H c Hc; unfold cshift_ctx in Hc; apply in_map_iff in Hc.
  destruct Hc as [c' [<- Hc']]; apply entails_shift, H, Hc'.
Qed.

#[local] Hint Resolve cof_le_cons cof_le_shift entails_le : cofle.

Theorem judg_cof_le :
  (forall phi Gamma, wf_ctx phi Gamma ->
     forall psi, cof_le psi phi -> wf_ctx psi Gamma) /\
  (forall phi Gamma A, wf_ty phi Gamma A ->
     forall psi, cof_le psi phi -> wf_ty psi Gamma A) /\
  (forall phi Gamma t A, has_ty phi Gamma t A ->
     forall psi, cof_le psi phi -> has_ty psi Gamma t A) /\
  (forall phi Gamma A B, ty_eq phi Gamma A B ->
     forall psi, cof_le psi phi -> ty_eq psi Gamma A B) /\
  (forall phi Gamma t u A, tm_eq phi Gamma t u A ->
     forall psi, cof_le psi phi -> tm_eq psi Gamma t u A).
Proof.
  apply judg_mut; intros; [> eapply C_nil | eapply C_cons | eapply W_bool | eapply W_pi
  | eapply W_sigma | eapply W_path | eapply T_var | eapply T_true
  | eapply T_false | eapply T_if | eapply T_lam | eapply T_app
  | eapply T_pair | eapply T_fst | eapply T_snd | eapply T_plam
  | eapply T_papp | eapply T_com | eapply T_abort | eapply T_split
  | eapply T_conv | eapply TE_refl | eapply TE_sym | eapply TE_trans
  | eapply TE_pi | eapply TE_sigma | eapply TE_path | eapply TE_absurd
  | eapply TE_split | eapply E_refl | eapply E_sym | eapply E_trans
  | eapply E_conv | eapply E_if | eapply E_lam | eapply E_app
  | eapply E_pair | eapply E_fst | eapply E_snd | eapply E_plam
  | eapply E_papp | eapply E_com | eapply E_split | eapply E_if_true
  | eapply E_if_false | eapply E_app_beta | eapply E_lam_eta
  | eapply E_fst_beta | eapply E_snd_beta | eapply E_pair_eta
  | eapply E_path_beta | eapply E_path_eta | eapply E_papp0
  | eapply E_papp1 | eapply E_com_refl | eapply E_com_tube
  | eapply E_com_true | eapply E_com_false | eapply E_com_pi
  | eapply E_com_sigma | eapply E_com_path | eapply E_absurd
  | eapply E_split_l | eapply E_split_r | eapply E_split_eta ]; eauto with cofle.
Qed.

Corollary has_ty_cof_weaken phi a Gamma t A :
  has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A.
Proof.
  intros H; apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H).
  apply cof_le_incl; intros x Hx; now right.
Qed.

(** Cut: a cofibration that the context entails can be dropped. *)
Corollary has_ty_cof_cut phi a Gamma t A :
  entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A.
Proof.
  intros Ha H; apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H).
  intros c [<- | Hc]; [exact Ha | now apply E_hyp].
Qed.
