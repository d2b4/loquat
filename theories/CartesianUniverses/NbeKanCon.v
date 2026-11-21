(** The Kan clause at the codes of the type formers without parts, in
    C4's completeness model (C4's Norm, part of (n3d8h3),
    docs/plans/c4-norm.md). Such a type [X], [TBool], [TS1] or [TU j],
    is its own abstraction under every substitution of dimensions, and
    related to no other type at its head. So it is Kan against every
    right side, given the predicate at [X] itself ([ckan_at_con_any]):
    the right side is Kan as its head along the line, which is [X], or a
    decoding, taken by NbeKanElNe.v's [ckan_at_el_any] with the sides
    swapped, each code the decoding reads being [X] at its head
    (NbeKanGlueAny.v's [ckan_prem_el_read]). The clause follows at every
    code whose decoding is [X] ([ucl_con], [ukel_con]), at every regular
    environment, so under every context ([csem_kan_cbool], [csem_kan_cs1], [csem_kan_cU]). At
    [TU j] the predicate needs the decodings of tubes related at [TU j]
    (NbeKanLineEl.v's [cuniv_all_el]) and the clauses of [com_u]'s codes
    (NbeKanUGlueOff.v's [cuhyps_kan_all]).

    Source: Written here, after NbeKanGlueAny.v's [ckan_at_glue_any];
    C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanGlueAny.
From Loquat.CartesianUniverses Require Import NbeKanPiAny NbeKanSigmaAny NbeKanPathAny NbeKanGlueOn NbeKanElNe NbeKanLineEl NbeKanSelf NbeKanSame NbeLineInstance
  NbeModelInstance NbeKanS1 NbeKanUniv NbeKanUGlueOff NbeSemCodes NbeSubst NbePerLaws NbeRegularRead.
Import ListNotations.

Section Con.

Variables (l : nat) (X : ty).
Hypotheses (Hsub : forall d, ty_dsubst d X = X) (Habs : ty_abs [] 2 X = X)
  (Hinv : forall E D A1 E1 D1 R, teq l X E D A1 E1 D1 R -> chead A1 D1 -> A1 = X)
  (HK : forall E E' D, cereg E -> cereg E' -> ckan_at l X X E E' D).

(** * Against every right side *)

Theorem ckan_at_con_any A' rho rho' delta : cereg rho -> cereg rho' -> ckan_at l X A' rho rho' delta.
Proof.
  intros G G'.
  assert (K : forall H, chead H (dscons (dvar 0) (dcomp dshift delta)) -> ckan_at l X H rho rho' delta).
  { intros H Hh r r1 r' r1' a a' t t' b b' Er Er' Ea HA.
    destruct (HA dshift (dvar 0)) as (R & D0).
    pose proof (Hinv _ _ _ _ _ _ D0 Hh) as ->.
    exact (HK _ _ _ G G' _ _ _ _ _ _ _ _ _ _ Er Er' Ea HA). }
  apply (ckan_at_head_r _ _ _ _ _ _ G G').
  destruct (ty_head_line A' delta) eqn:Eh; try (apply K; exact I).
  - apply K; cbn [chead].
    pose proof (ty_head_line_off _ _ _ _ _ _ Eh) as Ec.
    rewrite decide_call_generic in Ec; exact Ec.
  - apply (ckan_at_sym _ _ _ _ _ _ G' G), (ckan_at_el_any _ _ _ _ _ _ G' G).
    intros r r1 r2 r3 c1 c2 u u' b b' P sigma A1 d1 Hc.
    destruct (ckan_prem_el_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P Hc) as (Hh & R & D2).
    pose proof (Hinv _ _ _ _ _ _ D2 Hh) as ->.
    rewrite !Hsub, Habs.
    apply HK; [| apply cereg_shift, G].
    apply cereg_abs_env; [apply creg_eval, cereg_shift, G' | apply creg_cvtube, creg_eval, cereg_shift, cereg_shift, G' |].
    apply cereg_code, creg_eval, cereg_shift, cereg_shift, G'.
Qed.

(** * The clause at a code of [X] *)

Lemma ucl_con t rho delta : cereg rho -> ccon t X -> ucl (teq l) (ceval t rho delta).
Proof.
  intros G H A1 d1 Hc A2 r2 d2 Hs u v A' r' Ru Rv G'.
  pose proof (ccon_ccode _ _ _ _ _ _ _ H Hc) as ->.
  apply (proj1 (ckan_rel_abs_same _ _ _ _ _ _ _ Hs u v _ _ Ru Rv G')).
  assert (GX : cereg (abs_env u v (ty_parts [] (ty_dsubst d1 X)) (ccode_env (ceval t rho delta) dvar)))
    by (apply cereg_abs_env; [exact Ru | exact Rv | apply cereg_code, creg_eval, G]).
  apply (proj1 (ckan_rel_iff _ _ _ _ _ _ GX G')).
  rewrite Hsub in GX |- *; rewrite Habs; apply ckan_at_con_any; [exact GX | exact G'].
Qed.

Lemma ukel_con t rho delta : cereg rho -> ccon t X -> ukel (teq l) (ceval t rho delta).
Proof.
  intros G H xi s.
  pose proof (cereg_ren xi _ (cereg_shift s _ G)) as Gs.
  refine (ucl_ext _ _ _ (creg_eval _ _ _ Gs) (creg_ren _ _ (creg_shift _ _ (creg_eval _ _ _ G)))
    (comp_eq_sym _ _ (comp_eq_eval_kripke _ _ _ _ _ G)) (ucl_con _ _ _ Gs H)).
Qed.

End Con.

(** * The instances *)

Ltac con_inv :=
  intros E D A1 E1 D1 R Dt Hh; unfold teq in Dt; inversion Dt; subst; cbn [chead] in Hh;
  first [reflexivity | contradiction | congruence].

Lemma csem_kan_cbool phi Gamma l : csem_kan phi Gamma l (cbool l).
Proof.
  intros delta tau rho tau' rho' _ G _ _; apply (ukel_con l TBool); [reflexivity | reflexivity | con_inv | | exact G | apply ccon_cbool].
  intros E E' D GE GE'; exact (ckan_at_bool _ _ _ _ GE GE').
Qed.

Lemma csem_kan_cs1 phi Gamma l : csem_kan phi Gamma l (cs1 l).
Proof.
  intros delta tau rho tau' rho' _ G _ _; apply (ukel_con l TS1); [reflexivity | reflexivity | con_inv | | exact G | apply ccon_cs1].
  intros E E' D GE GE'; exact (ckan_at_s1 _ _ _ _ GE GE').
Qed.

Lemma csem_kan_cU phi Gamma l j : csem_kan phi Gamma l (cU l j).
Proof.
  intros delta tau rho tau' rho' _ G _ _; apply (ukel_con l (TU j)); [reflexivity | reflexivity | con_inv | | exact G | apply ccon_cU].
  intros E E' D GE GE'.
  exact (ckan_at_univ _ _ _ _ _ GE GE' (cuniv_all_el _ _ _ _ GE GE') (cuhyps_kan_all _ _ _ _ GE GE')).
Qed.

(** * Examples *)

(** Formers whose parts are not decodings are Kan against every right side, from
    their parts' predicate. *)
Lemma ckan_at_bool_any l A' rho rho' delta : cereg rho -> cereg rho' -> ckan_at l TBool A' rho rho' delta.
Proof.
  intros G G'; apply ckan_at_con_any; [reflexivity | reflexivity | con_inv | | exact G | exact G'].
  intros E E' D GE GE'; exact (ckan_at_bool _ _ _ _ GE GE').
Qed.

Lemma ckan_at_s1_any l A' rho rho' delta : cereg rho -> cereg rho' -> ckan_at l TS1 A' rho rho' delta.
Proof.
  intros G G'; apply ckan_at_con_any; [reflexivity | reflexivity | con_inv | | exact G | exact G'].
  intros E E' D GE GE'; exact (ckan_at_s1 _ _ _ _ GE GE').
Qed.

Lemma ckan_at_univ_any l j A' rho rho' delta : cereg rho -> cereg rho' -> ckan_at l (TU j) A' rho rho' delta.
Proof.
  intros G G'; apply ckan_at_con_any; [reflexivity | reflexivity | con_inv | | exact G | exact G'].
  intros E E' D GE GE'.
  exact (ckan_at_univ _ _ _ _ _ GE GE' (cuniv_all_el _ _ _ _ GE GE') (cuhyps_kan_all _ _ _ _ GE GE')).
Qed.

Example cpi_parts_bool l rho delta : cereg rho -> cpi_parts l TBool TBool rho delta.
Proof.
  intros G; split.
  - intros xi sigma z e He s x A1 E1 GE; destruct (cper_reg _ _ _ _ _ He) as (R & _).
    apply ckan_at_bool_any; [| exact GE].
    apply cereg_shift, cereg_ccons; [exact R | apply cereg_ren, cereg_shift, G].
  - intros xi sigma z e He u _ B1 E1 GE; destruct (cper_reg _ _ _ _ _ He) as (R & _).
    apply ckan_at_bool_any; [| exact GE].
    apply cereg_ccons; [exact R | apply cereg_ren, cereg_shift, G].
Qed.

Example ckan_at_pi_bool_any l A' rho rho' delta : cereg rho -> cereg rho' -> ckan_at l (TPi TBool TBool) A' rho rho' delta.
Proof.
  intros G G'; apply ckan_at_pi_parts_any; [exact G | exact G' | apply cpi_parts_bool, G |].
  intros sigma; apply cpi_parts_bool, cereg_shift, G.
Qed.

Example ckan_at_sigma_bool_any l A' rho rho' delta : cereg rho -> cereg rho' -> ckan_at l (TSigma TBool TBool) A' rho rho' delta.
Proof.
  assert (KP : forall E D, cereg E -> csigma_parts l TBool TBool E D).
  { intros E D GE; split; [| split].
    - intros A1 E1 G1; exact (ckan_at_bool_any _ _ _ _ _ GE G1).
    - intros s y A1 E1 G1; exact (ckan_at_bool_any _ _ _ _ _ (cereg_shift _ _ GE) G1).
    - intros u _ B1 E1 G1; exact (ckan_at_bool_any _ _ _ _ _ GE G1). }
  intros G G'; apply ckan_at_sigma_parts_any; [exact G | exact G' | apply KP, G |].
  intros sigma; apply KP, cereg_shift, G.
Qed.

Example ckan_at_path_bool_any l a0 a1 A' rho rho' delta : cereg rho -> cereg rho' -> ckan_at l (TPath TBool a0 a1) A' rho rho' delta.
Proof.
  assert (KP : forall E D, cereg E -> cpath_parts l TBool E D).
  { intros E D GE s y A1 E1 G1; exact (ckan_at_bool_any _ _ _ _ _ (cereg_shift _ _ GE) G1). }
  intros G G'; apply ckan_at_path_parts_any; [exact G | exact G' | apply KP, G |].
  intros sigma; apply KP, cereg_shift, G.
Qed.

Example ckan_at_glue_bool_any l a f A' rho rho' delta : cereg rho -> cereg rho' -> ckan_at l (TGlue a TBool f TBool) A' rho rho' delta.
Proof.
  intros G G'; apply ckan_at_glue_parts_any; [exact G | exact G' |].
  split; intros zeta E0 D0 A1 E1 GE0 GE1 _; exact (ckan_at_bool_any _ _ _ _ _ GE0 GE1).
Qed.

(** The code of [bool] is Kan against any decoding of it. *)
Example ckan_at_bool_el l c rho rho' delta : cereg rho -> cereg rho' -> ckan_at l TBool (TEl c) rho rho' delta.
Proof.
  intros G G'; apply ckan_at_con_any; [reflexivity | reflexivity | con_inv | | exact G | exact G'].
  intros E E' D GE GE'; exact (ckan_at_bool _ _ _ _ GE GE').
Qed.
