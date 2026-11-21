(** Parallel substitution on D5-Ind terms, the identity law of
    substitution, and extensionality of renaming.

    Source: Adapted from D5's file MLTTTarget/AutoSubst/AstSubst.v,
    itself adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024) at commit 9ca549d,
    as D5's file's header and ledger row record. The family forms' cases
    are written here, each list of terms through List.map and the laws'
    list lemmas, in the form of the other cases.

    System: MLTTTarget_Ind. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.MLTTTarget_Ind.AutoSubst Require Import Ast.

Lemma up_term_term (sigma : nat -> term) : nat -> term.
Proof.
exact (scons (tRel var_zero) (funcomp (ren_term shift) sigma)).
Defined. (* computes: an operation on substitutions, applied in terms *)

Fixpoint subst_term (sigma_term : nat -> term) (s : term) {struct s} :
term :=
  match s with
  | tRel s0 => sigma_term s0
  | tSort s0 => tSort s0
  | tProd s0 s1 =>
      tProd (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | tLambda s0 s1 =>
      tLambda (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | tApp s0 s1 => tApp (subst_term sigma_term s0) (subst_term sigma_term s1)
  | tNat => tNat
  | tZero => tZero
  | tSucc s0 => tSucc (subst_term sigma_term s0)
  | tNatElim s0 s1 s2 s3 =>
      tNatElim (subst_term (up_term_term sigma_term) s0)
        (subst_term sigma_term s1) (subst_term sigma_term s2)
        (subst_term sigma_term s3)
  | tEmpty => tEmpty
  | tEmptyElim s0 s1 =>
      tEmptyElim (subst_term (up_term_term sigma_term) s0)
        (subst_term sigma_term s1)
  | tSig s0 s1 =>
      tSig (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | tPair s0 s1 s2 s3 =>
      tPair (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1) (subst_term sigma_term s2)
        (subst_term sigma_term s3)
  | tFst s0 => tFst (subst_term sigma_term s0)
  | tSnd s0 => tSnd (subst_term sigma_term s0)
  | tId s0 s1 s2 =>
      tId (subst_term sigma_term s0) (subst_term sigma_term s1)
        (subst_term sigma_term s2)
  | tRefl s0 s1 =>
      tRefl (subst_term sigma_term s0) (subst_term sigma_term s1)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      tIdElim (subst_term sigma_term s0) (subst_term sigma_term s1)
        (subst_term (up_term_term (up_term_term sigma_term)) s2)
        (subst_term sigma_term s3) (subst_term sigma_term s4)
        (subst_term sigma_term s5)
  | tUnit => tUnit
  | tTt => tTt
  | tBool => tBool
  | tTrue => tTrue
  | tFalse => tFalse
  | tBoolElim s0 s1 s2 s3 =>
      tBoolElim (subst_term (up_term_term sigma_term) s0)
        (subst_term sigma_term s1) (subst_term sigma_term s2)
        (subst_term sigma_term s3)
  | tSum s0 s1 => tSum (subst_term sigma_term s0) (subst_term sigma_term s1)
  | tInl s0 s1 s2 =>
      tInl (subst_term sigma_term s0) (subst_term sigma_term s1)
        (subst_term sigma_term s2)
  | tInr s0 s1 s2 =>
      tInr (subst_term sigma_term s0) (subst_term sigma_term s1)
        (subst_term sigma_term s2)
  | tSumElim s0 s1 s2 s3 s4 s5 =>
      tSumElim (subst_term sigma_term s0) (subst_term sigma_term s1)
        (subst_term (up_term_term sigma_term) s2)
        (subst_term (up_term_term sigma_term) s3)
        (subst_term (up_term_term sigma_term) s4) (subst_term sigma_term s5)
  | tEl s0 => tEl (subst_term sigma_term s0)
  | cU s0 s1 => cU s0 s1
  | cNat s0 => cNat s0
  | cEmpty s0 => cEmpty s0
  | cProd s0 s1 =>
      cProd (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | cSig s0 s1 =>
      cSig (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | cId s0 s1 s2 =>
      cId (subst_term sigma_term s0) (subst_term sigma_term s1)
        (subst_term sigma_term s2)
  | cUnit s0 => cUnit s0
  | cBool s0 => cBool s0
  | cSum s0 s1 => cSum (subst_term sigma_term s0) (subst_term sigma_term s1)
  | cLift s0 => cLift (subst_term sigma_term s0)
  | tInd s0 s1 s2 =>
      tInd s0 (List.map (subst_term sigma_term) s1)
        (List.map (subst_term sigma_term) s2)
  | tCon s0 s1 s2 s3 =>
      tCon s0 s1 (List.map (subst_term sigma_term) s2)
        (List.map (subst_term sigma_term) s3)
  | tElim s0 s1 s2 s3 s4 s5 =>
      tElim s0 (List.map (subst_term sigma_term) s1) (subst_term sigma_term s2)
        (List.map (subst_term sigma_term) s3) (List.map (subst_term sigma_term) s4)
        (subst_term sigma_term s5)
  end.

Lemma upId_term_term (sigma : nat -> term) (Eq : forall x, sigma x = tRel x)
  : forall x, up_term_term sigma x = tRel x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_term shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_term (sigma_term : nat -> term)
(Eq_term : forall x, sigma_term x = tRel x) (s : term) {struct s} :
subst_term sigma_term s = s :=
  match s with
  | tRel s0 => Eq_term s0
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd s0 s1 =>
      congr_tProd (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | tLambda s0 s1 =>
      congr_tLambda (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 => congr_tSucc (idSubst_term sigma_term Eq_term s0)
  | tNatElim s0 s1 s2 s3 =>
      congr_tNatElim
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term sigma_term Eq_term s2)
        (idSubst_term sigma_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s0)
        (idSubst_term sigma_term Eq_term s1)
  | tSig s0 s1 =>
      congr_tSig (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | tPair s0 s1 s2 s3 =>
      congr_tPair (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
        (idSubst_term sigma_term Eq_term s2)
        (idSubst_term sigma_term Eq_term s3)
  | tFst s0 => congr_tFst (idSubst_term sigma_term Eq_term s0)
  | tSnd s0 => congr_tSnd (idSubst_term sigma_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term sigma_term Eq_term s2)
  | tRefl s0 s1 =>
      congr_tRefl (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term (up_term_term (up_term_term sigma_term))
           (upId_term_term _ (upId_term_term _ Eq_term)) s2)
        (idSubst_term sigma_term Eq_term s3)
        (idSubst_term sigma_term Eq_term s4)
        (idSubst_term sigma_term Eq_term s5)
  | tUnit => congr_tUnit
  | tTt => congr_tTt
  | tBool => congr_tBool
  | tTrue => congr_tTrue
  | tFalse => congr_tFalse
  | tBoolElim s0 s1 s2 s3 =>
      congr_tBoolElim
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term sigma_term Eq_term s2)
        (idSubst_term sigma_term Eq_term s3)
  | tSum s0 s1 =>
      congr_tSum (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
  | tInl s0 s1 s2 =>
      congr_tInl (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term sigma_term Eq_term s2)
  | tInr s0 s1 s2 =>
      congr_tInr (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term sigma_term Eq_term s2)
  | tSumElim s0 s1 s2 s3 s4 s5 =>
      congr_tSumElim (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s2)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s3)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s4)
        (idSubst_term sigma_term Eq_term s5)
  | tEl s0 => congr_tEl (idSubst_term sigma_term Eq_term s0)
  | cU s0 s1 => congr_cU (eq_refl s0) (eq_refl s1)
  | cNat s0 => congr_cNat (eq_refl s0)
  | cEmpty s0 => congr_cEmpty (eq_refl s0)
  | cProd s0 s1 =>
      congr_cProd (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | cSig s0 s1 =>
      congr_cSig (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | cId s0 s1 s2 =>
      congr_cId (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
        (idSubst_term sigma_term Eq_term s2)
  | cUnit s0 => congr_cUnit (eq_refl s0)
  | cBool s0 => congr_cBool (eq_refl s0)
  | cSum s0 s1 =>
      congr_cSum (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
  | cLift s0 => congr_cLift (idSubst_term sigma_term Eq_term s0)
  | tInd s0 s1 s2 =>
      congr_tInd (eq_refl s0)
        (map_id_eq (idSubst_term sigma_term Eq_term) s1)
        (map_id_eq (idSubst_term sigma_term Eq_term) s2)
  | tCon s0 s1 s2 s3 =>
      congr_tCon (eq_refl s0) (eq_refl s1)
        (map_id_eq (idSubst_term sigma_term Eq_term) s2)
        (map_id_eq (idSubst_term sigma_term Eq_term) s3)
  | tElim s0 s1 s2 s3 s4 s5 =>
      congr_tElim (eq_refl s0)
        (map_id_eq (idSubst_term sigma_term Eq_term) s1)
        (idSubst_term sigma_term Eq_term s2)
        (map_id_eq (idSubst_term sigma_term Eq_term) s3)
        (map_id_eq (idSubst_term sigma_term Eq_term) s4)
        (idSubst_term sigma_term Eq_term s5)
  end.

Lemma upExtRen_term_term (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_term_term xi x = upRen_term_term zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_term (xi_term : nat -> nat) (zeta_term : nat -> nat)
(Eq_term : forall x, xi_term x = zeta_term x) (s : term) {struct s} :
ren_term xi_term s = ren_term zeta_term s :=
  match s with
  | tRel s0 => ap (tRel) (Eq_term s0)
  | tSort s0 => congr_tSort (eq_refl s0)
  | tProd s0 s1 =>
      congr_tProd (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | tLambda s0 s1 =>
      congr_tLambda (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
  | tNat => congr_tNat
  | tZero => congr_tZero
  | tSucc s0 => congr_tSucc (extRen_term xi_term zeta_term Eq_term s0)
  | tNatElim s0 s1 s2 s3 =>
      congr_tNatElim
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term xi_term zeta_term Eq_term s2)
        (extRen_term xi_term zeta_term Eq_term s3)
  | tEmpty => congr_tEmpty
  | tEmptyElim s0 s1 =>
      congr_tEmptyElim
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s0)
        (extRen_term xi_term zeta_term Eq_term s1)
  | tSig s0 s1 =>
      congr_tSig (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | tPair s0 s1 s2 s3 =>
      congr_tPair (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
        (extRen_term xi_term zeta_term Eq_term s2)
        (extRen_term xi_term zeta_term Eq_term s3)
  | tFst s0 => congr_tFst (extRen_term xi_term zeta_term Eq_term s0)
  | tSnd s0 => congr_tSnd (extRen_term xi_term zeta_term Eq_term s0)
  | tId s0 s1 s2 =>
      congr_tId (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term xi_term zeta_term Eq_term s2)
  | tRefl s0 s1 =>
      congr_tRefl (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
  | tIdElim s0 s1 s2 s3 s4 s5 =>
      congr_tIdElim (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term (upRen_term_term (upRen_term_term xi_term))
           (upRen_term_term (upRen_term_term zeta_term))
           (upExtRen_term_term _ _ (upExtRen_term_term _ _ Eq_term)) s2)
        (extRen_term xi_term zeta_term Eq_term s3)
        (extRen_term xi_term zeta_term Eq_term s4)
        (extRen_term xi_term zeta_term Eq_term s5)
  | tUnit => congr_tUnit
  | tTt => congr_tTt
  | tBool => congr_tBool
  | tTrue => congr_tTrue
  | tFalse => congr_tFalse
  | tBoolElim s0 s1 s2 s3 =>
      congr_tBoolElim
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term xi_term zeta_term Eq_term s2)
        (extRen_term xi_term zeta_term Eq_term s3)
  | tSum s0 s1 =>
      congr_tSum (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
  | tInl s0 s1 s2 =>
      congr_tInl (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term xi_term zeta_term Eq_term s2)
  | tInr s0 s1 s2 =>
      congr_tInr (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term xi_term zeta_term Eq_term s2)
  | tSumElim s0 s1 s2 s3 s4 s5 =>
      congr_tSumElim (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s2)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s3)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s4)
        (extRen_term xi_term zeta_term Eq_term s5)
  | tEl s0 => congr_tEl (extRen_term xi_term zeta_term Eq_term s0)
  | cU s0 s1 => congr_cU (eq_refl s0) (eq_refl s1)
  | cNat s0 => congr_cNat (eq_refl s0)
  | cEmpty s0 => congr_cEmpty (eq_refl s0)
  | cProd s0 s1 =>
      congr_cProd (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | cSig s0 s1 =>
      congr_cSig (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | cId s0 s1 s2 =>
      congr_cId (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
        (extRen_term xi_term zeta_term Eq_term s2)
  | cUnit s0 => congr_cUnit (eq_refl s0)
  | cBool s0 => congr_cBool (eq_refl s0)
  | cSum s0 s1 =>
      congr_cSum (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
  | cLift s0 => congr_cLift (extRen_term xi_term zeta_term Eq_term s0)
  | tInd s0 s1 s2 =>
      congr_tInd (eq_refl s0)
        (map_ext_eq (extRen_term xi_term zeta_term Eq_term) s1)
        (map_ext_eq (extRen_term xi_term zeta_term Eq_term) s2)
  | tCon s0 s1 s2 s3 =>
      congr_tCon (eq_refl s0) (eq_refl s1)
        (map_ext_eq (extRen_term xi_term zeta_term Eq_term) s2)
        (map_ext_eq (extRen_term xi_term zeta_term Eq_term) s3)
  | tElim s0 s1 s2 s3 s4 s5 =>
      congr_tElim (eq_refl s0)
        (map_ext_eq (extRen_term xi_term zeta_term Eq_term) s1)
        (extRen_term xi_term zeta_term Eq_term s2)
        (map_ext_eq (extRen_term xi_term zeta_term Eq_term) s3)
        (map_ext_eq (extRen_term xi_term zeta_term Eq_term) s4)
        (extRen_term xi_term zeta_term Eq_term s5)
  end.
