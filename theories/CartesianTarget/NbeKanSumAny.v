(** The Kan predicate of C5's completeness model at a sum, against
    every right side, given it at the parts against every right side, at
    the environments of the compositions at a part ([csum_parts]), at
    the closure and at each instance at the identity stage
    ([ckan_at_sum_parts_any]). The right side is Kan as its head along
    the line (NbeKanGlueOn.v's [ckan_at_head_r]). At a sum it is
    NbeKanSum.v's [ckan_at_sum], whose predicate at the left side's
    parts with themselves is one of those against every right side. At
    a decoding it is NbeKanElNe.v's [ckan_at_el_any] with the sides
    swapped, each code read, at its head, being a sum
    ([teq_sum_chead]). Another head relates to no sum
    ([ckan_at_sum_off_l]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanSigmaAny.v.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeKanSum NbeKanPiAny NbeKanElNe NbeKanSelf NbeRegularRead
  NbeSumPart.
Import ListNotations.

(** * Parts against every right side *)

(** What [ckan_at_sum] asks of the parts, against every right side. *)
Definition csum_parts (l : nat) (A B : ty) (rho : cenv) (delta : stage) : Prop :=
  forall bp sigma s b t X E, cereg E ->
  ckan_at l (part_ty (dcomp s (dcomp sigma delta)) (spart bp A B)) X
    (part_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))) E dvar.

(** * Two sums *)

Theorem ckan_at_sum_parts l A B A1 B1 rho rho' delta : cereg rho -> cereg rho' ->
  csum_parts l A B rho delta -> ckan_at l (TSum A B) (TSum A1 B1) rho rho' delta.
Proof.
  intros G G' K; apply ckan_at_sum; [exact G | exact G' | |]; intros; apply K;
    apply cereg_part_env, cereg_shift, cereg_shift; assumption.
Qed.

(** * Another head *)

(** A code at its head equal to a sum is a sum. *)
Lemma teq_sum_chead l U A B rho delta A1 rho1 delta1 R :
  chead A1 delta1 -> teq_ l U (TSum A B) rho delta A1 rho1 delta1 R -> exists A2 B2, A1 = TSum A2 B2.
Proof.
  intros Hh D; inversion D; subst; cbn [chead] in Hh;
    first [contradiction | congruence | (do 2 eexists; reflexivity)].
Qed.

Lemma ckan_at_sum_off_l l A' A B rho rho' delta :
  match A' with
  | TSum _ _ | TEl _ => False
  | TGlue c _ _ _ => decide [] (csubst delta (call c)) = false
  | _ => True
  end ->
  ckan_at l (TSum A B) A' rho rho' delta.
Proof.
  intros HA0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  destruct (HA dshift (dvar 0)) as (R & D).
  destruct A'; try contradiction; try (rewrite NbeStageCases.decide_call_generic in HA0); inversion D; subst; congruence.
Qed.

(** * Against every right side *)

Section SumAny.

Variables (l : nat) (A B : ty) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (KP : csum_parts l A B rho delta)
  (KI : forall sigma, csum_parts l (ty_dsubst (dup (dcomp sigma delta)) A) (ty_dsubst (dup (dcomp sigma delta)) B)
     (cenv_shift sigma rho) dvar).

Lemma ckan_at_sum_el_r c : ckan_at l (TSum A B) (TEl c) rho rho' delta.
Proof.
  apply (ckan_at_sym _ _ _ _ _ _ G' G), (ckan_at_el_any _ _ _ _ _ _ G' G).
  intros r r1 r2 r3 c1 c2 t t' b b' P sigma A1 d1 Hc.
  pose proof (cereg_shift sigma _ G) as Gs.
  pose proof (cereg_shift sigma _ G') as Gs'.
  pose proof (cereg_shift dshift _ Gs') as Gg'.
  assert (GE : cereg (el_env c t b (cenv_shift sigma rho') (dcomp sigma delta) A1 d1)).
  { apply cereg_abs_env; [apply creg_eval, Gs' | apply creg_cvtube, creg_eval, Gg' |].
    apply cereg_code, creg_eval, Gg'. }
  destruct (ckan_prem_el_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hc) as (Hh & R & D2).
  destruct (teq_sum_chead _ _ _ _ _ _ _ _ _ _ Hh D2) as (A2 & B2 & ->).
  apply (ckan_at_sym _ _ _ _ _ _ Gs GE); cbn [ty_dsubst ty_abs].
  exact (ckan_at_sum_parts _ _ _ _ _ _ _ _ Gs GE (KI sigma)).
Qed.

Theorem ckan_at_sum_parts_any A' : ckan_at l (TSum A B) A' rho rho' delta.
Proof.
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh;
    try (apply ckan_at_sum_off_l; exact I).
  - apply ckan_at_sum_off_l; exact (ty_head_line_off _ _ _ _ _ _ Eh).
  - apply ckan_at_sum_el_r.
  - exact (ckan_at_sum_parts _ _ _ _ _ _ _ _ G G' KP).
Qed.

End SumAny.
