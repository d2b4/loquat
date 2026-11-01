(** Reflection and gluing in C4's completeness model at a left closure
    that unfolds (C4's Norm, part (n3d7b3d2a), docs/plans/c4-norm.md):
    reflection and gluing move along derivations of [teq_] between
    closures at every later stage, so a Glue type whose cofibration
    holds, and [TEl t] where [t] reads a code at the identity stage,
    have them from the closure they unfold to.

    Source: Written here, for C4. C3's statements at a type quantify
    over the closures equal to it (NbeGlue.v, CartesianCircle), so C3
    needs no such move; C4's are at a closure and a relation
    (NbeReflect.v). A derivation at [teq_glue_l] or [teq_el_l] has the
    relation of its premise at the unfolded closure, so the laws keep
    their relation; the closures are equal at every later stage by
    [teq_shift], symmetry and transitivity ([teq_stages_of]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflect, CartesianUniverses.NbePerShift,
    CartesianUniverses.NbePerSym, CartesianUniverses.NbePerTransitivity,
    CartesianUniverses.NbePerTrans, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NbePerShift NbePerSym NbePerTransitivity NbePerTrans.
From Loquat.CartesianUniverses Require Export NbeReflect.
Import ListNotations.

Section Unfold.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').

(** * Moving along a derivation *)

(** A neutral reading at a closure is one at every closure equal to
    it. *)
Lemma cneu_conv Y rhoY deltaY X rhoX deltaX R0 c sigma e : cereg rhoY -> cereg rhoX ->
  teq_ l U Y rhoY deltaY X rhoX deltaX R0 ->
  cneu l U X rhoX deltaX c sigma e -> cneu l U Y rhoY deltaY c sigma e.
Proof.
  intros GY GX D (A1 & rho1 & delta1 & R1 & G1 & D1 & H).
  exists A1, rho1, delta1, R0; split; [exact G1 | split; [| exact H]].
  exact (teq_trans l U U_creg U_per _ _ _ _ _ _ _ D (cereg_mono _ GY) (cereg_mono _ GX)
           _ _ _ _ D1 (cereg_mono _ G1)).
Qed.

(** A closure equal to itself with a relation that relates two
    computations is so at every closure equal to it, with its own
    relation. *)
Lemma teq_self_conv Y rhoY deltaY X rhoX deltaX R0 R' c c' : cereg rhoY -> cereg rhoX ->
  teq_ l U Y rhoY deltaY X rhoX deltaX R0 ->
  teq_ l U X rhoX deltaX X rhoX deltaX R' -> R' c c' ->
  teq_ l U Y rhoY deltaY Y rhoY deltaY R0 /\ R0 c c'.
Proof.
  intros GY GX D D' H.
  pose proof (cereg_mono _ GY) as MY; pose proof (cereg_mono _ GX) as MX.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D MY MX) as (Ds & _).
  split; [exact (teq_trans l U U_creg U_per _ _ _ _ _ _ _ D MY MX _ _ _ _ Ds MY) |].
  apply (proj2 (teq_irrel_x l U U_creg U_per _ _ _ _ _ _ _ _ _ _ _ MY MX MX D D' c c')), H.
Qed.

(** Closures equal at every later stage. *)
Definition teq_stages (Y : ty) (rhoY : cenv) (deltaY : stage) (X : ty) (rhoX : cenv) (deltaX : stage)
  : Prop :=
  forall sigma, exists R0, teq_ l U Y (cenv_shift sigma rhoY) (dcomp sigma deltaY)
                            X (cenv_shift sigma rhoX) (dcomp sigma deltaX) R0.

Lemma crefl_conv Y rhoY deltaY X rhoX deltaX R : cereg rhoY -> cereg rhoX ->
  teq_stages Y rhoY deltaY X rhoX deltaX ->
  crefl_at l U X rhoX deltaX R -> crefl_at l U Y rhoY deltaY R.
Proof.
  intros GY GX D H c c' Rc Rc' P; apply H; [exact Rc | exact Rc' |]; intros sigma.
  destruct (D sigma) as (R0 & Ds).
  pose proof (cereg_shift sigma _ GY) as GYs; pose proof (cereg_shift sigma _ GX) as GXs.
  pose proof (cereg_mono _ GYs) as MY; pose proof (cereg_mono _ GXs) as MX.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ Ds MY MX) as (Dr & _).
  destruct (P sigma) as [(e & N & Hc & Hc') | (R' & D' & H')].
  - left; exists e; split; [exact N | split;
      [exact (cneu_conv _ _ _ _ _ _ _ _ _ _ GXs GYs Dr Hc)
      | exact (cneu_conv _ _ _ _ _ _ _ _ _ _ GXs GYs Dr Hc')]].
  - right; exists R0; exact (teq_self_conv _ _ _ _ _ _ _ _ _ _ GXs GYs Dr D' H').
Qed.

(** The agreement of [cagree] at a closure is one at every closure
    equal to it. *)
Lemma cagree_conv Y rhoY deltaY X rhoX deltaX R0 c sigma x : cereg rhoY -> cereg rhoX ->
  teq_ l U Y rhoY deltaY X rhoX deltaX R0 ->
  cagree l U X rhoX deltaX c sigma x -> cagree l U Y rhoY deltaY c sigma x.
Proof.
  intros GY GX D [Q | (e & N & Nx)]; [left; exact Q | right; exists e].
  split; [exact (cneu_conv _ _ _ _ _ _ _ _ _ _ GY GX D N)
         | exact (cneu_conv _ _ _ _ _ _ _ _ _ _ GY GX D Nx)].
Qed.

Lemma cglue_conv Y rhoY deltaY X rhoX deltaX R : cereg rhoY -> cereg rhoX ->
  teq_stages Y rhoY deltaY X rhoX deltaX ->
  cglue_at l U X rhoX deltaX R -> cglue_at l U Y rhoY deltaY R.
Proof.
  intros GY GX D H c d Rc Rd P; apply H; [exact Rc | exact Rd |]; intros sigma.
  destruct (D sigma) as (R0 & Ds).
  pose proof (cereg_shift sigma _ GY) as GYs; pose proof (cereg_shift sigma _ GX) as GXs.
  pose proof (cereg_mono _ GYs) as MY; pose proof (cereg_mono _ GXs) as MX.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ Ds MY MX) as (Dr & _).
  destruct (P sigma) as (x & R' & D' & Px & Ax).
  exists x, R0; destruct (teq_self_conv _ _ _ _ _ _ _ _ _ _ GXs GYs Dr D' Px) as (D0 & P0).
  split; [exact D0 | split; [exact P0 | exact (cagree_conv _ _ _ _ _ _ _ _ _ _ GXs GYs Dr Ax)]].
Qed.

(** Two closures equal to one closure at every later stage, by
    derivations that shift, are equal at every later stage. *)
Lemma teq_stages_of Y rhoY deltaY X rhoX deltaX A' rho' delta' RY RX :
  cereg rhoY -> cereg rhoX -> cereg rho' ->
  teq_ l U Y rhoY deltaY A' rho' delta' RY -> teq_ l U X rhoX deltaX A' rho' delta' RX ->
  teq_stages Y rhoY deltaY X rhoX deltaX.
Proof.
  intros GY GX G' DY DX sigma.
  destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ DY GY G' sigma) as (R1 & D1 & _).
  destruct (teq_shift l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ DX GX G' sigma) as (R2 & D2 & _).
  pose proof (cereg_mono _ (cereg_shift sigma _ GY)) as MY.
  pose proof (cereg_mono _ (cereg_shift sigma _ GX)) as MX.
  pose proof (cereg_mono _ (cereg_shift sigma _ G')) as M'.
  destruct (teq_sym l U U_creg U_per _ _ _ _ _ _ _ D2 MX M') as (D2s & _).
  exists R1; exact (teq_trans l U U_creg U_per _ _ _ _ _ _ _ D1 MY M' _ _ _ _ D2s MX).
Qed.

(** * Reflection and gluing at an unfolding left closure *)

(** At [teq_glue_l]: a Glue type whose cofibration holds has
    reflection and gluing from its [T]. *)
Lemma crefl_glue_l a T f B rho delta A' rho' delta' R : cereg rho -> cereg rho' ->
  decide [] (csubst delta a) = true -> teq_ l U T rho delta A' rho' delta' R ->
  crefl_at l U T rho delta R -> crefl_at l U (TGlue a T f B) rho delta R.
Proof.
  intros Gr Gr' Ha D H; refine (crefl_conv _ _ _ _ _ _ _ Gr Gr _ H).
  exact (teq_stages_of _ _ _ _ _ _ _ _ _ _ _ Gr Gr Gr' (teq_glue_l l U _ _ _ _ _ _ _ _ _ _ Ha D) D).
Qed.

Lemma cglue_glue_l a T f B rho delta A' rho' delta' R : cereg rho -> cereg rho' ->
  decide [] (csubst delta a) = true -> teq_ l U T rho delta A' rho' delta' R ->
  cglue_at l U T rho delta R -> cglue_at l U (TGlue a T f B) rho delta R.
Proof.
  intros Gr Gr' Ha D H; refine (cglue_conv _ _ _ _ _ _ _ Gr Gr _ H).
  exact (teq_stages_of _ _ _ _ _ _ _ _ _ _ _ Gr Gr Gr' (teq_glue_l l U _ _ _ _ _ _ _ _ _ _ Ha D) D).
Qed.

(** At [teq_el_l]: [TEl t], where [t] reads a code at the identity
    stage, has reflection and gluing from the code's decoding. *)
Lemma crefl_el_l t rho delta A' rho' delta' R A1 delta1 : cereg rho -> cereg rho' ->
  teq_ l U (TEl t) rho delta A' rho' delta' R -> ccode (ceval t rho delta) dvar A1 delta1 ->
  crefl_at l U A1 (ccode_env (ceval t rho delta) dvar) delta1 R -> crefl_at l U (TEl t) rho delta R.
Proof.
  intros Gr Gr' D Hc H.
  pose proof (cereg_code _ dvar (creg_eval t _ delta Gr)) as G1.
  refine (crefl_conv _ _ _ _ _ _ _ Gr G1 _ H).
  exact (teq_stages_of _ _ _ _ _ _ _ _ _ _ _ Gr G1 Gr' D
           (teq_el_l_inv l U _ _ _ _ _ _ _ _ _ (cereg_mono _ Gr) Hc D)).
Qed.

Lemma cglue_el_l t rho delta A' rho' delta' R A1 delta1 : cereg rho -> cereg rho' ->
  teq_ l U (TEl t) rho delta A' rho' delta' R -> ccode (ceval t rho delta) dvar A1 delta1 ->
  cglue_at l U A1 (ccode_env (ceval t rho delta) dvar) delta1 R -> cglue_at l U (TEl t) rho delta R.
Proof.
  intros Gr Gr' D Hc H.
  pose proof (cereg_code _ dvar (creg_eval t _ delta Gr)) as G1.
  refine (cglue_conv _ _ _ _ _ _ _ Gr G1 _ H).
  exact (teq_stages_of _ _ _ _ _ _ _ _ _ _ _ Gr G1 Gr' D
           (teq_el_l_inv l U _ _ _ _ _ _ _ _ _ (cereg_mono _ Gr) Hc D)).
Qed.

End Unfold.

(** * Examples *)

(** [bool] is equal to itself at every later stage. *)
Example teq_stages_bool l U rho delta : teq_stages l U TBool rho delta TBool rho delta.
Proof. intros sigma; exists bool_rel; apply teq_bool, releq_refl. Qed.
