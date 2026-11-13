(** The Kan predicate at a decoding against every right side in C5's
    completeness model. NbeKanElLeft.v's [ckan_at_el_l] asks, at each
    stage where the left code line reads a neutral code, the right
    side's composition related to itself, its tube and its base, which
    NbeKanElNeRR.v's [rr_at] gives with no Kan predicate of the right
    side, and a computation related to the right side's composition with
    which the left composition agrees: the right side's composition is
    one, since off the direction and the cofibration the two
    compositions read the reflections of one neutral composition
    (NbeKanRightStages.v's [rcof_com_el_ne_read]), which [cagree]'s
    neutral disjunct ([cneu]) compares. So a decoding is Kan against
    every right side, given only the Kan predicate at the abstraction of
    its decoding where its code line reads a code ([ckan_at_el_any]),
    and with itself ([ckan_at_el_self]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanElNe.v
    (CartesianUniverses), whose header gives the sources. Departure:
    NbeSumHead.v's [rcof_req], which C4 states in NbeKanElLeft.v.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeSumHead.
From Loquat.CartesianTarget Require Export NbeKanElNeRR.
From Loquat.CartesianTarget Require Import NbeKanSelf NbeKanIcomPrem NbeSemDsubst.
Import ListNotations.

(** * A decoding against every right side *)

(** A line with a decoding on the left is Kan against every right side,
    given the Kan predicate at the abstraction of the decoding where its
    code line reads a code. *)
Theorem ckan_at_el_any l c A' rho rho' delta : cereg rho -> cereg rho' ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
     forall sigma A1 delta1,
     ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) A')
       (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho') dvar) ->
  ckan_at l (TEl c) A' rho rho' delta.
Proof.
  intros G G' KA.
  assert (KR : forall r r1 r' r1' a a' t t' b b' (P : ckan_prem l (TEl c) A' rho rho' delta
      r r1 r' r1' a a' t t' b b') sigma e,
    ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
    ckan_rr (TEl c) A' (cenv_shift sigma rho) (cenv_shift sigma rho') (dcomp sigma delta)
      r r1 r' r1' a a' t' b')
    by (intros r r1 r' r1' a a' t t' b b' P;
        exact (rr_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P (KA _ _ _ _ _ _ _ _ _ _ P))).
  apply ckan_at_el_l; [exact G | exact G' | exact KR | exact KA |].
  intros r r1 r' r1' a a' t t' b b' P sigma e Hr Ha He.
  destruct (rcof_com_el_ne_read l c A' r r1 r' r1' a a' t t' b b' rho rho' delta sigma e
    G G' P Hr Ha He) as (N & _ & (C0 & rC0 & dC0 & GC0 & LC0 & HL) & C & rC & dC & GC & LC & HR).
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  set (d := dcomp sigma delta) in *; set (y := dsubst d r') in *.
  set (R := com A' r1 r1' a' t' b') in *.
  pose proof (seq_shift_cons sigma delta r') as S; fold d y in S.
  (* the right side's composition at the shifted environment, read at
     the identity stage, is its composition read at [σ] *)
  assert (HX : rcof (fun m => ceval R (cenv_shift sigma rho') d m dvar)
                 (fun m => ceval R rho' delta m sigma)).
  { pose proof (comp_eq_shift_eval sigma R rho' delta G') as Q.
    pose proof (creg_eval R rho' delta G') as (_ & Rt).
    refine (rcof_trans _ (fun m => comp_shift sigma (ceval R rho' delta) m dvar) _ _ _).
    - apply rcof_req; intros m; exact (req_sym _ _ (Q m dvar)).
    - split; intros m; exists m;
        [exact (proj1 (rrel_req _ _ (Rt m _ _ (dcomp_id_l _))))
        | exact (proj1 (rrel_req _ _ (Rt m _ _ (seq_sym _ _ (dcomp_id_l _)))))]. }
  exists (ceval R (cenv_shift sigma rho') d); split.
  - apply el_move; [exact G | exact G' | apply creg_eval, Gs' |].
    exact (proj1 (KR _ _ _ _ _ _ _ _ _ _ P sigma e He)).
  - right; exists N; split.
    + destruct (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs GC0 Gs GC0 (ceenv_refl _) (seq_sym _ _ S)
        (ceenv_refl _) (seq_refl _) LC0) as (R1 & D1).
      exists C0, rC0, dC0, R1; split; [exact GC0 | split; [exact D1 | exact HL]].
    + destruct (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs GC Gs GC (ceenv_refl _) (seq_sym _ _ S)
        (ceenv_refl _) (seq_refl _) LC) as (R2 & D2).
      exists C, rC, dC, R2; split; [exact GC | split; [exact D2 |]].
      exact (rcof_trans _ _ _ HX HR).
Qed.

(** So a decoding is Kan with itself, given only the Kan predicate at
    the abstraction of its decoding where its code line reads a code. *)
Corollary ckan_at_el_self l c rho delta : cereg rho ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) (TEl c) rho rho delta r r1 r' r1' a a' t t' b b' ->
     forall sigma A1 delta1,
     ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) (TEl c))
       (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho) dvar) ->
  ckan_at l (TEl c) (TEl c) rho rho delta.
Proof. intros G KA; exact (ckan_at_el_any _ _ _ _ _ _ G G KA). Qed.
