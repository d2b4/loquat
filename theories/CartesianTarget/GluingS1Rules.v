(** The rules of the circle in C5's semantic judgments (GluingSemantic.v):
    its formation, [base] and [loop]. The relation's clause at the circle is
    GluingS1.v's [gs1]. [base] reads as itself, and [loop] at a dimension
    term as itself at a variable and as [base] at an endpoint
    ([E_loop_end]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingS1Rules.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Entailment.
From Loquat.CartesianTarget Require Export GluingSemantic.
From Loquat.CartesianTarget Require Import NbeSemS1.
Import ListNotations.

(** * Formation *)

Lemma tyof_s1_self rho delta Delta : wf_ctx [] Delta -> tyof TS1 rho delta Delta TS1.
Proof.
  intros HD; exists TS1; split; [exists 1; reflexivity | split; [apply nt_s1, HD | exists 1; reflexivity]].
Qed.

Lemma gsem_W_s1 phi Gamma : gsem_ty phi Gamma TS1.
Proof.
  apply (gsem_ty_intro _ _ _ 0); intros Delta tau rho delta (_ & _ & HD & _).
  eexists; eexists; split; [apply glu_s1; [apply gty_same_refl | apply gtm_same_refl] | exact (tyof_s1_self _ _ _ HD)].
Qed.

(** * [base] and [loop] *)

(** A term whose evaluation reads a normal form at the circle that it equals. *)
Lemma gsem_s1_nf phi Gamma t :
  (forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
     has_ty [] Delta (tm_subst tau (tm_dsubst delta t)) TS1 /\
     exists n, crnf (ceval t rho delta) n /\ gs1_head n /\
       nf_of Delta TS1 (tm_subst tau (tm_dsubst delta t)) n) ->
  gsem_tm phi Gamma t TS1.
Proof.
  intros H; apply (gsem_tm_intro _ _ _ _ 0); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & HD & Gr & _).
  destruct (H _ _ _ _ Hg) as (Ht & n & Hc & Hh & Hn).
  eexists; eexists; split; [apply glu_s1; [apply gty_same_refl | apply gtm_same_refl] |].
  split; [exact (Logic.conj (creg_eval _ _ _ Gr) (Logic.conj Ht (tyof_s1_self _ _ _ HD))) |].
  exact (gs1_nf _ _ _ _ Hc Hh Hn).
Qed.

Lemma gsem_T_base phi Gamma : gsem_tm phi Gamma tbase TS1.
Proof.
  apply gsem_s1_nf; intros Delta tau rho delta (_ & _ & HD & _).
  split; [apply T_base, HD |].
  exists tbase; split; [exists 1; intros [| m] Hm; [inversion Hm | reflexivity] | split; [exact I |]].
  apply nf_base, Typing.E_refl, T_base, HD.
Qed.

Lemma gsem_T_loop phi Gamma r : gsem_tm phi Gamma (tloop r) TS1.
Proof.
  apply gsem_s1_nf; intros Delta tau rho delta (_ & _ & HD & _).
  cbn [tm_dsubst tm_subst].
  split; [apply T_loop, HD |].
  exists (s1nf (dsubst delta r)); split; [| split].
  - exists 1; intros [| m] Hm; [inversion Hm |].
    cbn [ceval eval]; rewrite dsubst_id, rloop_s1nf; reflexivity.
  - destruct (dsubst delta r); exact I.
  - destruct (dsubst delta r) as [| | j]; cbn [s1nf].
    + apply nf_base, E_loop_end; [exact HD | apply CartesianInterval_Conj.Entailment.E_or_l, CartesianInterval_Conj.Entailment.E_refl].
    + apply nf_base, E_loop_end; [exact HD | apply CartesianInterval_Conj.Entailment.E_or_r, CartesianInterval_Conj.Entailment.E_refl].
    + apply nf_loop, Typing.E_refl, T_loop, HD.
Qed.

(** * Examples *)

(** [loop] at a variable is glued in a context of one dimension. *)
Example gsem_loop_var : gsem_tm [] [] (tloop (dvar 0)) TS1.
Proof. apply gsem_T_loop. Qed.
