(** The Kan predicate at two decodings whose code lines read neutral
    codes alike in C4's completeness model (C4's Norm, part (n3d8g6d5a),
    docs/plans/c4-norm.md). NbeKanElLeft.v's [ckan_at_el_l] asks, at
    each stage where the left code line reads a neutral code, a
    computation related to the right side's composition with which the
    left composition agrees. Where the right side is a decoding [TEl c']
    whose code line reads there a neutral code with the same [unlift],
    as [teq_ne] relates them, the right side's composition is one: it
    is related to itself, since part (n3d8h1c2a) with no Kan predicate
    of the right side (NbeKanElNeRR.v's [rr_at]), and the two
    compositions read the reflections of one neutral composition
    (NbeComElNeAgree.v's [rcof_com_el_ne_agree]), which [cagree]'s
    neutral disjunct ([cneu]) compares ([ckan_at_el_ne]). So a decoding
    is Kan with itself, given only the Kan predicate at the abstraction
    of its decoding where its code line reads a code
    ([ckan_at_el_self]).

    Source: Written here, after C4's NbeKanElLeft.v, whose
    [el_stage] gives the stages where the code line reads a code; C3
    has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanElNeRR, CartesianUniverses.NbeKanSelf, CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeCtx,
    CartesianUniverses.NbeShiftLaws, CartesianInterval.Decision, CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stages.
From Loquat.CartesianUniverses Require Export NbeKanElNeRR.
From Loquat.CartesianUniverses Require Import NbeKanSelf NbeKanIcomPrem NbeSemDsubst NbeCtx
  NbeShiftLaws.
Import ListNotations.

(** * Two decodings at neutral codes *)

(** A line between two decodings is Kan, given the Kan predicate at
    the abstraction of the left decoding where its code line reads a
    code, and, where it reads a neutral code, the right code line's
    reading of a neutral code with the same [unlift]: the right side's
    composition is then related to itself, its tube and its base
    (NbeKanElNeRR.v's [rr_at]). *)
Theorem ckan_at_el_ne l c c' rho rho' delta : cereg rho -> cereg rho' ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) (TEl c') rho rho' delta r r1 r' r1' a a' t t' b b' ->
     forall sigma A1 delta1,
     ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) (TEl c'))
       (el_env c t b (cenv_shift sigma rho) (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho') dvar) ->
  (forall sigma e,
     ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))) dvar e ->
     exists e', ccne (ceval c' (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar e' /\
       unlift e = unlift e') ->
  ckan_at l (TEl c) (TEl c') rho rho' delta.
Proof.
  intros G G' KA HN.
  assert (KR : forall r r1 r' r1' a a' t t' b b' (P : ckan_prem l (TEl c) (TEl c') rho rho' delta
      r r1 r' r1' a a' t t' b b') sigma,
    ckan_rr (TEl c) (TEl c') (cenv_shift sigma rho) (cenv_shift sigma rho') (dcomp sigma delta)
      r r1 r' r1' a a' t' b')
    by (intros r r1 r' r1' a a' t t' b b' P;
        exact (rr_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P (KA _ _ _ _ _ _ _ _ _ _ P) HN)).
  apply ckan_at_el_l; [exact G | exact G' | | exact KA |].
  { intros r r1 r' r1' a a' t t' b b' P sigma e _; exact (KR _ _ _ _ _ _ _ _ _ _ P sigma). }
  intros r r1 r' r1' a a' t t' b b' P sigma e Hr Ha He.
  destruct (HN sigma e He) as (e' & He' & Hu).
  destruct (rcof_com_el_ne_agree l c c' r r1 r' r1' a a' t t' b b' rho rho' delta sigma e e'
    G G' P Hr Ha He He' Hu) as (N & _ & HL & HR).
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Gs' : cereg (cenv_shift sigma rho')) by (apply cereg_shift, G').
  pose proof (ckan_prem_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma G G' P) as PS.
  set (d := dcomp sigma delta) in *; set (y := dsubst d r') in *.
  set (R := com (TEl c') r1 r1' a' t' b') in *.
  pose proof (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y Gs Gs' PS) as LN.
  pose proof (seq_shift_cons sigma delta r') as S; fold d y in S.
  assert (LM : cteq l (TEl c) (cenv_shift sigma rho) (dcomp sigma (dscons (dsubst delta r') delta))
                 (TEl c') (cenv_shift sigma rho') (dscons y d))
    by exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs Gs' Gs Gs' (ceenv_refl _) (seq_sym _ _ S)
      (ceenv_refl _) (seq_refl _) LN).
  assert (LR : cteq l (TEl c) (cenv_shift sigma rho) (dcomp sigma (dscons (dsubst delta r') delta))
                 (TEl c) (cenv_shift sigma rho) (dscons y d))
    by exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gs Gs Gs Gs (ceenv_refl _) (seq_sym _ _ S)
      (ceenv_refl _) (seq_refl _) (cteq_refl _ _ _ _ _ _ _ Gs Gs' LN)).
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
    exact (proj1 (KR _ _ _ _ _ _ _ _ _ _ P sigma)).
  - right; exists N; split.
    + destruct LR as (R1 & D1); exists (TEl c), (cenv_shift sigma rho), (dscons y d), R1.
      split; [exact Gs | split; [exact D1 | exact HL]].
    + destruct LM as (R2 & D2); exists (TEl c'), (cenv_shift sigma rho'), (dscons y d), R2.
      split; [exact Gs' | split; [exact D2 |]].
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
Proof.
  intros G KA; apply (ckan_at_el_ne _ _ _ _ _ _ G G KA).
  intros sigma e He; exists e; split; [exact He | reflexivity].
Qed.
