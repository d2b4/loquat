(** The rules of the natural numbers, the empty type and unit in C5's
    semantic judgments (GluingSemantic.v), but for the eliminators: their
    formation, [zero], the successor, the unit's element and the three
    codes. Each type is glued as [bool] is, a computation that reads
    normal forms of the term. The successor of a computation reads the
    successor of its reading, a normal form by [nf_succ]. Part (n5d5e1) of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSemantic.v ([bool]'s
    formation and constants) and GluingUniv.v (the closed codes), whose
    headers give the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingUniv GluingComBool NbeSemNat.
Import ListNotations.

(** * Formation *)

Lemma tyof_nat_self rho delta Delta : wf_ctx [] Delta -> tyof TNat rho delta Delta TNat.
Proof.
  intros HD; exists TNat; split; [exists 1; reflexivity | split; [apply nt_nat, HD | exists 1; reflexivity]].
Qed.

Lemma tyof_empty_self rho delta Delta : wf_ctx [] Delta -> tyof TEmpty rho delta Delta TEmpty.
Proof.
  intros HD; exists TEmpty; split; [exists 1; reflexivity | split; [apply nt_empty, HD | exists 1; reflexivity]].
Qed.

Lemma tyof_unit_self rho delta Delta : wf_ctx [] Delta -> tyof TUnit rho delta Delta TUnit.
Proof.
  intros HD; exists TUnit; split; [exists 1; reflexivity | split; [apply nt_unit, HD | exists 1; reflexivity]].
Qed.

Lemma gsem_W_nat phi Gamma : gsem_ty phi Gamma TNat.
Proof.
  apply (gsem_ty_intro _ _ _ 0); intros Delta tau rho delta (_ & _ & HD & _).
  eexists; eexists; split; [apply glu_nat; [apply gty_same_refl | apply gtm_same_refl] | exact (tyof_nat_self _ _ _ HD)].
Qed.

Lemma gsem_W_empty phi Gamma : gsem_ty phi Gamma TEmpty.
Proof.
  apply (gsem_ty_intro _ _ _ 0); intros Delta tau rho delta (_ & _ & HD & _).
  eexists; eexists; split; [apply glu_empty; [apply gty_same_refl | apply gtm_same_refl] | exact (tyof_empty_self _ _ _ HD)].
Qed.

Lemma gsem_W_unit phi Gamma : gsem_ty phi Gamma TUnit.
Proof.
  apply (gsem_ty_intro _ _ _ 0); intros Delta tau rho delta (_ & _ & HD & _).
  eexists; eexists; split; [apply glu_unit; [apply gty_same_refl | apply gtm_same_refl] | exact (tyof_unit_self _ _ _ HD)].
Qed.

(** * Introduction *)

Lemma gsem_T_zero phi Gamma : gsem_tm phi Gamma tzero TNat.
Proof.
  apply (gsem_tm_intro _ _ _ _ 0); intros Delta tau rho delta (_ & _ & HD & Gr & _).
  eexists; eexists; split; [apply glu_nat; [apply gty_same_refl | apply gtm_same_refl] |].
  assert (Ht : has_ty [] Delta tzero TNat) by (apply T_zero, HD).
  split; [exact (Logic.conj (creg_eval _ _ _ Gr) (Logic.conj Ht (tyof_nat_self _ _ _ HD))) |].
  intros [| m]; [split; [exact I | intros t Ht'; discriminate] |].
  split; [exact I |]; intros t Ht'; injection Ht' as <-.
  exact (nf_zero _ _ (Typing.E_refl _ _ _ _ Ht)).
Qed.

Lemma gsem_T_star phi Gamma : gsem_tm phi Gamma tstar TUnit.
Proof.
  apply (gsem_tm_intro _ _ _ _ 0); intros Delta tau rho delta (_ & _ & HD & Gr & _).
  eexists; eexists; split; [apply glu_unit; [apply gty_same_refl | apply gtm_same_refl] |].
  assert (Ht : has_ty [] Delta tstar TUnit) by (apply T_star, HD).
  split; [exact (Logic.conj (creg_eval _ _ _ Gr) (Logic.conj Ht (tyof_unit_self _ _ _ HD))) |].
  intros [| m]; [split; [exact I | intros t Ht'; discriminate] |].
  split; [exact I |]; intros t Ht'; injection Ht' as <-.
  exact (nf_star _ _ Ht).
Qed.

(** The successor of a computation related to [u] at the identity stage is
    related to the successor of [u]. *)
Lemma gnf_succ Delta u c : gnf Delta TNat u c -> gnf Delta TNat (tsucc u) (csucc c).
Proof.
  intros H m; destruct (H m) as (N & F); unfold csucc.
  destruct (c m dvar) eqn:Ec; cbn in N |- *; try contradiction;
    (split; [exact I | intros y Hy; cbn in Hy; try discriminate]).
  injection Hy as <-.
  pose proof (F _ eq_refl) as Ht.
  exact (nf_succ _ _ _ _ (Typing.E_refl _ _ _ _ (T_succ _ _ _ (nf_of_typed _ _ _ _ Ht))) Ht).
Qed.

Theorem gsem_T_succ phi Gamma u : gsem_tm phi Gamma u TNat -> gsem_tm phi Gamma (tsucc u) TNat.
Proof.
  intros Iu; apply (gsem_tm_intro _ _ _ _ 0); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & HD & Gr & _).
  destruct (gsem_tm_inst _ _ _ _ (gsem_W_nat _ _) Iu _ _ _ _ Hg) as (l & Gu).
  destruct (gl_id _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) Gu) as (P & E & D & He).
  destruct (glu_nat_inv _ _ _ _ _ _ D) as (_ & SE).
  destruct (proj1 (SE _ _ _ _) He) as ((_ & Tu & _) & Nu).
  eexists; eexists; split; [apply glu_nat; [apply gty_same_refl | apply gtm_same_refl] |].
  cbn [tm_dsubst tm_subst ty_dsubst ty_subst] in Tu |- *.
  split; [exact (Logic.conj (creg_eval _ _ _ Gr) (Logic.conj (T_succ _ _ _ Tu) (tyof_nat_self _ _ _ HD))) |].
  refine (gnf_c0le _ _ _ _ _ _ (gnf_succ _ _ _ Nu)).
  intros m; destruct (proj1 (ccof_eval_succ u rho delta Gr) m) as (m' & L).
  exists m'; exact (L dvar).
Qed.

(** * The codes *)

Theorem gsem_T_cnat phi Gamma l : wf_ctx phi Gamma -> gsem_tm phi Gamma (cnat l) (TU l).
Proof.
  intros HG; apply (gsem_code _ _ _ TNat); [apply ccon_cnat | apply T_cnat, HG | apply gsem_W_nat | apply TE_sym, TE_El_nat, HG |].
  intros Delta tau rho delta (_ & _ & HD & _) [| m] n Hb; [discriminate |]; destruct m; [discriminate |].
  injection Hb as <-; apply nf_cnat, Typing.E_refl, T_cnat, HD.
Qed.

Theorem gsem_T_cempty phi Gamma l : wf_ctx phi Gamma -> gsem_tm phi Gamma (cempty l) (TU l).
Proof.
  intros HG; apply (gsem_code _ _ _ TEmpty); [apply ccon_cempty | apply T_cempty, HG | apply gsem_W_empty |
    apply TE_sym, TE_El_empty, HG |].
  intros Delta tau rho delta (_ & _ & HD & _) [| m] n Hb; [discriminate |]; destruct m; [discriminate |].
  injection Hb as <-; apply nf_cempty, Typing.E_refl, T_cempty, HD.
Qed.

Theorem gsem_T_cunit phi Gamma l : wf_ctx phi Gamma -> gsem_tm phi Gamma (cunit l) (TU l).
Proof.
  intros HG; apply (gsem_code _ _ _ TUnit); [apply ccon_cunit | apply T_cunit, HG | apply gsem_W_unit |
    apply TE_sym, TE_El_unit, HG |].
  intros Delta tau rho delta (_ & _ & HD & _) [| m] n Hb; [discriminate |]; destruct m; [discriminate |].
  injection Hb as <-; apply nf_cunit, Typing.E_refl, T_cunit, HD.
Qed.

(** * Examples *)

(** One is glued at the natural numbers in the empty context. *)
Example gsem_one : gsem_tm [] [] (tsucc tzero) TNat.
Proof. exact (gsem_T_succ _ _ _ (gsem_T_zero _ _)). Qed.

(** The decoding of the code of the natural numbers is a glued type. *)
Example gsem_El_nat : gsem_ty [] [] (TEl (cnat 0)).
Proof. exact (gsem_W_El _ _ _ 0 (T_cnat _ _ _ (C_nil _)) (gsem_T_cnat _ _ _ (C_nil _))). Qed.
