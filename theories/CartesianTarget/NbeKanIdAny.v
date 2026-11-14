(** The Kan predicate of C5's completeness model at an identity type,
    against every right side, given it at the path types against every
    right side, at the environments of the compositions at a path type
    ([cid_parts]), at the closure and at each instance at the identity
    stage ([ckan_at_id_parts_any]). The right side is Kan as its head
    along the line (NbeKanGlueOn.v's [ckan_at_head_r]). At an identity
    type it is NbeKanId.v's [ckan_at_id], whose predicate at the left
    side's path type with itself is one of those against every right
    side. At a decoding it is NbeKanElNe.v's [ckan_at_el_any] with the
    sides swapped, each code read, at its head, being an identity type
    ([teq_id_chead]). Another head relates to no identity type
    ([ckan_at_id_off_l]). Part (I3f) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanSumAny.v, with the path
    type in place of a sum's parts.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeKanId NbeKanPiAny NbeKanElNe NbeKanSelf NbeRegularRead
  NbeComId NbeIdPart.
Import ListNotations.

(** * The path types against every right side *)

(** What [ckan_at_id] asks of the path types, against every right
    side. *)
Definition cid_parts (l : nat) (A : ty) (a0 a1 : tm) (rho : cenv) (delta : stage) : Prop :=
  forall sigma s b t X E, cereg E ->
  ckan_at l (id_line (dcomp s (dcomp sigma delta)) A a0 a1) X
    (id_env b t (cenv_shift s (cenv_shift sigma rho)) (dcomp s (dcomp sigma delta))) E dvar.

(** * Two identity types *)

Theorem ckan_at_id_parts l A a0 a1 A1 b0 b1 rho rho' delta : cereg rho -> cereg rho' ->
  cid_parts l A a0 a1 rho delta -> ckan_at l (TId A a0 a1) (TId A1 b0 b1) rho rho' delta.
Proof.
  intros G G' K; apply ckan_at_id; [exact G | exact G' | |]; intros; apply K;
    apply cereg_id_env, cereg_shift, cereg_shift; assumption.
Qed.

(** * Another head *)

(** A code at its head equal to an identity type is an identity
    type. *)
Lemma teq_id_chead l U A a0 a1 rho delta A1 rho1 delta1 R :
  chead A1 delta1 -> teq_ l U (TId A a0 a1) rho delta A1 rho1 delta1 R ->
  exists A2 b0 b1, A1 = TId A2 b0 b1.
Proof.
  intros Hh D; inversion D; subst; cbn [chead] in Hh;
    first [contradiction | congruence | (do 3 eexists; reflexivity)].
Qed.

Lemma ckan_at_id_off_l l A' A a0 a1 rho rho' delta :
  match A' with
  | TId _ _ _ | TEl _ => False
  | TGlue c _ _ _ => decide [] (csubst delta (call c)) = false
  | _ => True
  end ->
  ckan_at l (TId A a0 a1) A' rho rho' delta.
Proof.
  intros HA0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  destruct (HA dshift (dvar 0)) as (R & D).
  destruct A'; try contradiction; try (rewrite NbeStageCases.decide_call_generic in HA0); inversion D; subst; congruence.
Qed.

(** * Against every right side *)

Section IdAny.

Variables (l : nat) (A : ty) (a0 a1 : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho') (KP : cid_parts l A a0 a1 rho delta)
  (KI : forall sigma, cid_parts l (ty_dsubst (dup (dcomp sigma delta)) A)
     (tm_dsubst (dup (dcomp sigma delta)) a0) (tm_dsubst (dup (dcomp sigma delta)) a1)
     (cenv_shift sigma rho) dvar).

Lemma ckan_at_id_el_r c : ckan_at l (TId A a0 a1) (TEl c) rho rho' delta.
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
  destruct (teq_id_chead _ _ _ _ _ _ _ _ _ _ _ Hh D2) as (A2 & b0 & b1 & ->).
  apply (ckan_at_sym _ _ _ _ _ _ Gs GE); cbn [ty_dsubst ty_abs].
  exact (ckan_at_id_parts _ _ _ _ _ _ _ _ _ _ Gs GE (KI sigma)).
Qed.

Theorem ckan_at_id_parts_any A' : ckan_at l (TId A a0 a1) A' rho rho' delta.
Proof.
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh;
    try (apply ckan_at_id_off_l; exact I).
  - apply ckan_at_id_off_l; exact (ty_head_line_off _ _ _ _ _ _ Eh).
  - apply ckan_at_id_el_r.
  - exact (ckan_at_id_parts _ _ _ _ _ _ _ _ _ _ G G' KP).
Qed.

End IdAny.
