(** Extensionality of substitution on D5-Ind terms, and the composition
    of two renamings.

    Source: Adapted from D5's file MLTTTarget/AutoSubst/AstExt.v, itself
    adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024) at commit 9ca549d, as D5's
    file's header and ledger row record. The family forms' cases are
    written here, each list of terms through List.map and the laws' list
    lemmas, in the form of the other cases.

    System: MLTTTarget_Ind. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.MLTTTarget_Ind.AutoSubst Require Import Ast AstSubst.

Lemma upExt_term_term (sigma : nat -> term) (tau : nat -> term)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_term_term sigma x = up_term_term tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_term shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_term (sigma_term : nat -> term) (tau_term : nat -> term)
(Eq_term : forall x, sigma_term x = tau_term x) (s : term) {struct s} :
subst_term sigma_term s = subst_term tau_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd s0 s1 =>
      congr_tProd (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | tLambda s0 s1 =>
      congr_tLambda (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 => congr_tSucc (ext_term sigma_term tau_term Eq_term s0)
  | tNatElim s0 s1 s2 s3 =>
      congr_tNatElim
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term sigma_term tau_term Eq_term s2)
        (ext_term sigma_term tau_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | tSig s0 s1 =>
      congr_tSig (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | tPair s0 s1 s2 s3 =>
      congr_tPair (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
        (ext_term sigma_term tau_term Eq_term s2)
        (ext_term sigma_term tau_term Eq_term s3)
  | tFst s0 => congr_tFst (ext_term sigma_term tau_term Eq_term s0)
  | tSnd s0 => congr_tSnd (ext_term sigma_term tau_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term sigma_term tau_term Eq_term s2)
  | tRefl s0 s1 =>
      congr_tRefl (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term (up_term_term (up_term_term sigma_term))
           (up_term_term (up_term_term tau_term))
           (upExt_term_term _ _ (upExt_term_term _ _ Eq_term)) s2)
        (ext_term sigma_term tau_term Eq_term s3)
        (ext_term sigma_term tau_term Eq_term s4)
        (ext_term sigma_term tau_term Eq_term s5)
  | tUnit => congr_tUnit
  | tTt => congr_tTt
  | tBool => congr_tBool
  | tTrue => congr_tTrue
  | tFalse => congr_tFalse
  | tBoolElim s0 s1 s2 s3 =>
      congr_tBoolElim
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term sigma_term tau_term Eq_term s2)
        (ext_term sigma_term tau_term Eq_term s3)
  | tSum s0 s1 =>
      congr_tSum (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | tInl s0 s1 s2 =>
      congr_tInl (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term sigma_term tau_term Eq_term s2)
  | tInr s0 s1 s2 =>
      congr_tInr (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term sigma_term tau_term Eq_term s2)
  | tSumElim s0 s1 s2 s3 s4 s5 =>
      congr_tSumElim (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s2)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s3)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s4)
        (ext_term sigma_term tau_term Eq_term s5)
  | tEl s0 => congr_tEl (ext_term sigma_term tau_term Eq_term s0)
  | cU s0 s1 => congr_cU (eq_refl s0) (eq_refl s1)
  | cNat s0 => congr_cNat (eq_refl s0)
  | cEmpty s0 => congr_cEmpty (eq_refl s0)
  | cProd s0 s1 =>
      congr_cProd (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | cSig s0 s1 =>
      congr_cSig (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | cId s0 s1 s2 =>
      congr_cId (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
        (ext_term sigma_term tau_term Eq_term s2)
  | cUnit s0 => congr_cUnit (eq_refl s0)
  | cBool s0 => congr_cBool (eq_refl s0)
  | cSum s0 s1 =>
      congr_cSum (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | cLift s0 => congr_cLift (ext_term sigma_term tau_term Eq_term s0)
  | tInd s0 s1 s2 =>
      congr_tInd (eq_refl s0)
        (map_ext_eq (ext_term sigma_term tau_term Eq_term) s1)
        (map_ext_eq (ext_term sigma_term tau_term Eq_term) s2)
  | tCon s0 s1 s2 s3 =>
      congr_tCon (eq_refl s0) (eq_refl s1)
        (map_ext_eq (ext_term sigma_term tau_term Eq_term) s2)
        (map_ext_eq (ext_term sigma_term tau_term Eq_term) s3)
  | tElim s0 s1 s2 s3 s4 s5 =>
      congr_tElim (eq_refl s0)
        (map_ext_eq (ext_term sigma_term tau_term Eq_term) s1)
        (ext_term sigma_term tau_term Eq_term s2)
        (map_ext_eq (ext_term sigma_term tau_term Eq_term) s3)
        (map_ext_eq (ext_term sigma_term tau_term Eq_term) s4)
        (ext_term sigma_term tau_term Eq_term s5)
  end.

Fixpoint compRenRen_term (xi_term : nat -> nat) (zeta_term : nat -> nat)
(rho_term : nat -> nat)
(Eq_term : forall x, funcomp zeta_term xi_term x = rho_term x) (s : term)
{struct s} : ren_term zeta_term (ren_term xi_term s) = ren_term rho_term s :=
  match s with
  | tRel s0 => ap (tRel) (Eq_term s0)
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd s0 s1 =>
      congr_tProd (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | tLambda s0 s1 =>
      congr_tLambda (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 =>
      congr_tSucc (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tNatElim s0 s1 s2 s3 =>
      congr_tNatElim
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tSig s0 s1 =>
      congr_tSig (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | tPair s0 s1 s2 s3 =>
      congr_tPair (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s3)
  | tFst s0 =>
      congr_tFst (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tSnd s0 =>
      congr_tSnd (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
  | tRefl s0 s1 =>
      congr_tRefl (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term (upRen_term_term (upRen_term_term xi_term))
           (upRen_term_term (upRen_term_term zeta_term))
           (upRen_term_term (upRen_term_term rho_term))
           (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_term)) s2)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s3)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s4)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s5)
  | tUnit => congr_tUnit
  | tTt => congr_tTt
  | tBool => congr_tBool
  | tTrue => congr_tTrue
  | tFalse => congr_tFalse
  | tBoolElim s0 s1 s2 s3 =>
      congr_tBoolElim
        (compRenRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upRen_term_term rho_term) (up_ren_ren _ _ _ Eq_term) s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s3)
  | tSum s0 s1 =>
      congr_tSum (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tInl s0 s1 s2 =>
      congr_tInl (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
  | tInr s0 s1 s2 =>
      congr_tInr (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
  | tSumElim s0 s1 s2 s3 s4 s5 =>
      congr_tSumElim (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upRen_term_term rho_term) (up_ren_ren _ _ _ Eq_term) s2)
        (compRenRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upRen_term_term rho_term) (up_ren_ren _ _ _ Eq_term) s3)
        (compRenRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upRen_term_term rho_term) (up_ren_ren _ _ _ Eq_term) s4)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s5)
  | tEl s0 =>
      congr_tEl (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | cU s0 s1 => congr_cU (eq_refl s0) (eq_refl s1)
  | cNat s0 => congr_cNat (eq_refl s0)
  | cEmpty s0 => congr_cEmpty (eq_refl s0)
  | cProd s0 s1 =>
      congr_cProd (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | cSig s0 s1 =>
      congr_cSig (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | cId s0 s1 s2 =>
      congr_cId (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
  | cUnit s0 => congr_cUnit (eq_refl s0)
  | cBool s0 => congr_cBool (eq_refl s0)
  | cSum s0 s1 =>
      congr_cSum (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | cLift s0 =>
      congr_cLift (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
  | tInd s0 s1 s2 =>
      congr_tInd (eq_refl s0)
        (map_comp_eq (compRenRen_term xi_term zeta_term rho_term Eq_term) s1)
        (map_comp_eq (compRenRen_term xi_term zeta_term rho_term Eq_term) s2)
  | tCon s0 s1 s2 s3 =>
      congr_tCon (eq_refl s0) (eq_refl s1)
        (map_comp_eq (compRenRen_term xi_term zeta_term rho_term Eq_term) s2)
        (map_comp_eq (compRenRen_term xi_term zeta_term rho_term Eq_term) s3)
  | tElim s0 s1 s2 s3 s4 s5 =>
      congr_tElim (eq_refl s0)
        (map_comp_eq (compRenRen_term xi_term zeta_term rho_term Eq_term) s1)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s2)
        (map_comp_eq (compRenRen_term xi_term zeta_term rho_term Eq_term) s3)
        (map_comp_eq (compRenRen_term xi_term zeta_term rho_term Eq_term) s4)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s5)
  end.
