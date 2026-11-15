(** Equality under a cofibration of C5 from equality at the unifier of
    each consistent clause of its normal form ([tm_eq_clauses],
    [ty_eq_clauses]), which takes the place of C4's faces of a
    disjunction of equations (SysFaces.v), an absurd clause holding
    every equation; and a stuck composition's equality from its tubes'
    at those clauses ([com_stuck_eq]). For the uniqueness of the terms
    related to one normal form (NfOfUnique.v), part (n5c) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following LibCubical's SysFacesRow.v, over the
    clauses of C1a-Conj (CartesianInterval_Conj).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Import Clauses.
From Loquat.CartesianTarget Require Export NfOfInv NfOfCtx.
From Loquat.CartesianTarget Require Import CtxConv Presupposition.
Import ListNotations.

(** * Clauses *)

Lemma conj_inj C C' : conj C = conj C' -> C = C'.
Proof.
  revert C'; induction C as [| [r s] C IH]; intros [| [r' s'] C'] H; cbn in H;
    try discriminate; [reflexivity |].
  injection H as -> -> H; now rewrite (IH _ H).
Qed.

Lemma dnf_inj Cs Cs' : dnf Cs = dnf Cs' -> Cs = Cs'.
Proof.
  revert Cs'; induction Cs as [| C Cs IH]; intros [| C' Cs'] H; cbn in H;
    try discriminate; [reflexivity |].
  injection H as H1 H2; now rewrite (conj_inj _ _ H1), (IH _ H2).
Qed.

(** A consistent clause, added to any hypotheses, entails its
    unifier; an absurd one entails everything. *)
Lemma clause_unifier C phi : clause_ok C = true -> entails_unifier (conj C :: phi) (face_mgu C).
Proof.
  intros Hok k; apply (entails_weaken _ _ (entails_mgu C k Hok)); intros x [<- | []]; now left.
Qed.

Lemma clause_absurd_hyp C phi : clause_ok C = false -> entails (conj C :: phi) cbot.
Proof.
  intros Hok; apply (entails_weaken _ _ (clause_not_ok C Hok)); intros x [<- | []]; now left.
Qed.

(** * Equality from the instances at the clauses *)

(** Two terms equal at the unifier of each consistent clause of a list
    are equal under hypotheses that entail its disjunction. *)
Lemma tm_eq_clauses Cs : forall phi Gamma t t' T,
  (forall C, In C Cs -> clause_ok C = true ->
     tm_eq [] (dctx (face_mgu C) Gamma) (tm_dsubst (face_mgu C) t) (tm_dsubst (face_mgu C) t')
       (ty_dsubst (face_mgu C) T)) ->
  entails phi (dnf Cs) -> has_ty phi Gamma t T -> has_ty phi Gamma t' T ->
  tm_eq phi Gamma t t' T.
Proof.
  induction Cs as [| C Cs IH]; intros phi Gamma t t' T Hi Hc Ht Ht'; cbn in Hc.
  - exact (E_trans _ _ _ _ _ _ (Typing.E_absurd _ _ _ _ Hc Ht)
      (E_sym _ _ _ _ _ (Typing.E_absurd _ _ _ _ Hc Ht'))).
  - apply (tm_eq_or _ _ _ _ _ _ _ Hc (has_ty_wf_ty _ _ _ _ Ht) Ht Ht').
    2: { apply IH.
         - intros C' HC' Hok; apply Hi; [now right | exact Hok].
         - apply entails_head.
         - now apply has_ty_cof_weaken.
         - now apply has_ty_cof_weaken. }
    pose proof (has_ty_cof_weaken _ (conj C) _ _ _ Ht) as Hpt.
    pose proof (has_ty_cof_weaken _ (conj C) _ _ _ Ht') as Hpt'.
    destruct (clause_ok C) eqn:Hok.
    + pose proof (clause_unifier C phi Hok) as Hun.
      pose proof (tm_eq_unifier _ _ _ _ _ _ Hun (has_ty_wf_ctx _ _ _ _ Hpt)
        (Hi C (or_introl eq_refl) Hok)) as E.
      pose proof (ty_eq_dsubst_conv _ _ _ _ (has_ty_wf_ty _ _ _ _ Hpt) Hun) as ET.
      apply (E_trans _ _ _ (tm_dsubst (face_mgu C) t));
        [exact (tm_eq_dsubst_conv _ _ _ _ _ Hpt Hun) |].
      apply (E_trans _ _ _ (tm_dsubst (face_mgu C) t'));
        [exact (E_conv _ _ _ _ _ _ E (TE_sym _ _ _ _ ET)) |].
      exact (E_sym _ _ _ _ _ (tm_eq_dsubst_conv _ _ _ _ _ Hpt' Hun)).
    + pose proof (clause_absurd_hyp C phi Hok) as Hb.
      exact (E_trans _ _ _ _ _ _ (Typing.E_absurd _ _ _ _ Hb Hpt)
        (E_sym _ _ _ _ _ (Typing.E_absurd _ _ _ _ Hb Hpt'))).
Qed.

(** Types likewise. *)
Lemma ty_eq_clauses Cs : forall phi Gamma A A',
  (forall C, In C Cs -> clause_ok C = true ->
     ty_eq [] (dctx (face_mgu C) Gamma) (ty_dsubst (face_mgu C) A) (ty_dsubst (face_mgu C) A')) ->
  entails phi (dnf Cs) -> wf_ty phi Gamma A -> wf_ty phi Gamma A' ->
  ty_eq phi Gamma A A'.
Proof.
  induction Cs as [| C Cs IH]; intros phi Gamma A A' Hi Hc HA HA'; cbn in Hc.
  - exact (TE_absurd _ _ _ _ Hc HA HA').
  - apply (TE_split _ _ _ _ _ _ Hc HA HA').
    2: { apply IH.
         - intros C' HC' Hok; apply Hi; [now right | exact Hok].
         - apply entails_head.
         - now apply wf_ty_cof_cons.
         - now apply wf_ty_cof_cons. }
    pose proof (wf_ty_cof_cons _ (conj C) _ _ HA) as HpA.
    pose proof (wf_ty_cof_cons _ (conj C) _ _ HA') as HpA'.
    destruct (clause_ok C) eqn:Hok.
    + pose proof (clause_unifier C phi Hok) as Hun.
      pose proof (ty_eq_unifier _ _ _ _ _ Hun (wf_ty_wf_ctx _ _ _ HpA)
        (Hi C (or_introl eq_refl) Hok)) as E.
      apply (TE_trans _ _ _ (ty_dsubst (face_mgu C) A));
        [exact (ty_eq_dsubst_conv _ _ _ _ HpA Hun) |].
      apply (TE_trans _ _ _ (ty_dsubst (face_mgu C) A')); [exact E |].
      exact (TE_sym _ _ _ _ (ty_eq_dsubst_conv _ _ _ _ HpA' Hun)).
    + exact (TE_absurd _ _ _ _ (clause_absurd_hyp C phi Hok) HpA HpA').
Qed.

(** * Stuck compositions *)

(** Two compositions along equal lines, from one base point up to
    equality, with cofibrations equivalent to one [c] and tubes equal at
    the consistent clauses of [c]'s shift, are equal. *)
Lemma com_stuck_eq Gamma A B r r' a a0 c t t' b b' :
  has_ty [] Gamma (com A r r' a t b) (ty_dsubst1 r' A) ->
  has_ty [] Gamma (com B r r' a0 t' b') (ty_dsubst1 r' B) ->
  ty_eq [] (dshift_ctx Gamma) A B ->
  entails [a] c -> entails [c] a -> entails [a0] c -> entails [c] a0 ->
  (forall C, In C (CartesianInterval_Conj.Normal.nf (cshift c)) -> clause_ok C = true ->
     tm_eq [] (dctx (face_mgu C) (dshift_ctx Gamma)) (tm_dsubst (face_mgu C) t)
       (tm_dsubst (face_mgu C) t') (ty_dsubst (face_mgu C) A)) ->
  tm_eq [] Gamma b b' (ty_dsubst1 r A) ->
  tm_eq [] Gamma (com A r r' a t b) (com B r r' a0 t' b') (ty_dsubst1 r' A).
Proof.
  intros Hc Hc0 EAB Hac Hca Ha0c Hca0 Hs Eb.
  destruct (com_inv _ _ _ _ _ _ _ _ _ Hc) as (_ & Ht & _ & _).
  destruct (com_inv _ _ _ _ _ _ _ _ _ Hc0) as (_ & Ht' & _ & _).
  assert (Haa0 : entails [a] a0) by exact (entails1_trans _ _ _ Hac Hca0).
  assert (Ha0a : entails [a0] a) by exact (entails1_trans _ _ _ Ha0c Hca).
  assert (Hle : cof_le [cshift a] [cshift a0]).
  { apply cof_le_cons_r; [intros x [] | exact (entails_shift _ _ Haa0)]. }
  assert (Hle0 : cof_le [cshift a] []) by (intros x []).
  assert (Ht'' : has_ty [cshift a] (dshift_ctx Gamma) t' A).
  { apply (T_conv _ _ _ B).
    - exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Ht' _ Hle).
    - exact (TE_sym _ _ _ _ (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ EAB _ Hle0)). }
  assert (Et : tm_eq [cshift a] (dshift_ctx Gamma) t t' A).
  { apply (tm_eq_clauses _ _ _ _ _ _ Hs); [| exact Ht | exact Ht''].
    apply (proj1 (nf_equiv _ _)); exact (entails_shift _ _ Hac). }
  apply (E_com [] Gamma A B r r r' r' a a0 t t' b b' Hc EAB);
    [apply Entailment.E_refl | apply Entailment.E_refl | | | exact Et | exact Eb].
  - apply (entails_weaken _ _ Haa0); intros x [<- | []]; now left.
  - apply (entails_weaken _ _ Ha0a); intros x [<- | []]; now left.
Qed.

(** * Examples *)

(** [true] and [false] agree under the absurd cofibration, the
    disjunction of no clauses. *)
Example tm_eq_clauses_nil :
  tm_eq [cbot] [] ttrue tfalse TBool.
Proof.
  apply (tm_eq_clauses []); [intros C [] | apply entails_head | |];
    [apply T_true | apply T_false]; constructor.
Qed.
