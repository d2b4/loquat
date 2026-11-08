(** Stability of the judgments of C5 under a change of the context of
    cofibrations: a judgment made under [φ] holds under any [ψ] that
    entails every cofibration of [φ]. Weakening, exchange and
    contraction of cofibrations, and the cut of an entailed one, are
    instances. Two terms equal on each side of a disjunction are equal.

    Source: Written here, following the admissible weakening, exchange
    and substitution for cofibrations of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.4, p. 439; C4's [CofStability.v]
    (CartesianUniverses), with the rules of the new types and the
    equality of cofibrations of [E_idpair].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Export CofEquality.
From Loquat.CartesianTarget Require Export Induction.

#[local] Hint Resolve cof_le_cons cof_le_shift entails_le cof_eq_le : cofle.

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
  | eapply W_sigma | eapply W_path | eapply W_glue | eapply W_s1
  | eapply W_U | eapply W_El | eapply W_nat | eapply W_empty | eapply W_unit
  | eapply W_sum | eapply W_id | eapply T_var | eapply T_true
  | eapply T_false | eapply T_if | eapply T_lam | eapply T_app
  | eapply T_pair | eapply T_fst | eapply T_snd | eapply T_plam
  | eapply T_papp | eapply T_com | eapply T_glue | eapply T_unglue
  | eapply T_base | eapply T_loop | eapply T_s1ind | eapply T_abort
  | eapply T_split | eapply T_conv | eapply T_cU | eapply T_cbool
  | eapply T_cs1 | eapply T_cpi | eapply T_csigma | eapply T_cpath
  | eapply T_cglue | eapply T_clift | eapply T_zero | eapply T_succ
  | eapply T_natrec | eapply T_emptyrec | eapply T_star | eapply T_inl
  | eapply T_inr | eapply T_sumrec | eapply T_idpair | eapply T_idJ
  | eapply T_cnat | eapply T_cempty | eapply T_cunit | eapply T_csum
  | eapply T_cid | eapply TE_refl | eapply TE_sym | eapply TE_trans
  | eapply TE_pi | eapply TE_sigma | eapply TE_path | eapply TE_glue
  | eapply TE_glue_face | eapply TE_absurd | eapply TE_split | eapply TE_El
  | eapply TE_El_U | eapply TE_El_bool | eapply TE_El_s1 | eapply TE_El_pi
  | eapply TE_El_sigma | eapply TE_El_path | eapply TE_El_glue
  | eapply TE_El_lift | eapply TE_sum | eapply TE_id | eapply TE_El_nat
  | eapply TE_El_empty | eapply TE_El_unit | eapply TE_El_sum
  | eapply TE_El_id | eapply Typing.E_refl | eapply E_sym | eapply E_trans
  | eapply E_conv | eapply E_if | eapply E_lam | eapply E_app
  | eapply E_pair | eapply E_fst | eapply E_snd | eapply E_plam
  | eapply E_papp | eapply E_com | eapply E_split | eapply E_glue
  | eapply E_unglue | eapply E_cpi | eapply E_csigma | eapply E_cpath
  | eapply E_cglue | eapply E_cglue_face | eapply E_clift | eapply E_succ
  | eapply E_natrec | eapply E_emptyrec | eapply E_inl | eapply E_inr
  | eapply E_sumrec | eapply E_idpair | eapply E_idJ | eapply E_csum
  | eapply E_cid | eapply E_if_true | eapply E_if_false
  | eapply E_natrec_zero | eapply E_natrec_succ | eapply E_unit_eta
  | eapply E_sumrec_inl | eapply E_sumrec_inr | eapply E_idJ_pair
  | eapply E_app_beta | eapply E_lam_eta | eapply E_fst_beta
  | eapply E_snd_beta | eapply E_pair_eta | eapply E_path_beta
  | eapply E_path_eta | eapply E_papp0 | eapply E_papp1 | eapply E_glue_face
  | eapply E_unglue_face | eapply E_unglue_beta | eapply E_glue_eta
  | eapply E_com_refl | eapply E_com_tube | eapply E_com_true
  | eapply E_com_false | eapply E_com_zero | eapply E_com_succ
  | eapply E_com_inl | eapply E_com_inr | eapply E_com_id | eapply E_com_pi
  | eapply E_com_sigma | eapply E_com_path | eapply E_com_glue
  | eapply E_com_U | eapply E_loop | eapply E_s1ind | eapply E_loop_end
  | eapply E_s1ind_base | eapply E_s1ind_loop | eapply E_s1ind_com
  | eapply E_lift_U | eapply E_lift_bool | eapply E_lift_s1
  | eapply E_lift_pi | eapply E_lift_sigma | eapply E_lift_path
  | eapply E_lift_glue | eapply E_lift_nat | eapply E_lift_empty
  | eapply E_lift_unit | eapply E_lift_sum | eapply E_lift_id
  | eapply Typing.E_absurd | eapply E_split_l | eapply E_split_r
  | eapply E_split_eta ]; eauto with cofle.
Qed.

Corollary wf_ty_cof_cons phi a Gamma A :
  wf_ty phi Gamma A -> wf_ty (a :: phi) Gamma A.
Proof.
  intros H; apply (proj1 (proj2 judg_cof_le) _ _ _ H).
  apply cof_le_tl.
Qed.

Corollary has_ty_cof_weaken phi a Gamma t A :
  has_ty phi Gamma t A -> has_ty (a :: phi) Gamma t A.
Proof.
  intros H; apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H).
  apply cof_le_tl.
Qed.

(** Cut: a cofibration that the context entails can be dropped. *)
Corollary has_ty_cof_cut phi a Gamma t A :
  entails phi a -> has_ty (a :: phi) Gamma t A -> has_ty phi Gamma t A.
Proof.
  intros Ha H; apply (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H).
  intros c [<- | Hc]; [exact Ha | now apply E_hyp].
Qed.

(** Two terms equal on each side of a disjunction are equal. *)
Lemma tm_eq_or phi Gamma a b t u A :
  entails phi (cor a b) -> wf_ty phi Gamma A ->
  has_ty phi Gamma t A -> has_ty phi Gamma u A ->
  tm_eq (a :: phi) Gamma t u A -> tm_eq (b :: phi) Gamma t u A ->
  tm_eq phi Gamma t u A.
Proof.
  intros Hab HA Ht Hu Ha Hb.
  apply (E_trans _ _ _ (tsplit a t b t)); [now apply E_split_eta |].
  apply (E_trans _ _ _ (tsplit a u b u)); [| apply E_sym; now apply E_split_eta].
  apply E_split; auto using E_hyp, in_eq.
  apply T_split; auto using has_ty_cof_weaken.
  apply Typing.E_refl; auto using has_ty_cof_weaken.
Qed.
