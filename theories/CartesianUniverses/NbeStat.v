(** The statements at a closure in C4's completeness model as one
    motive, for the induction on [teq_] (C4's Norm, part (n3d7b3d3a),
    docs/plans/c4-norm.md): reflection, gluing and definedness at the
    closure's relation, and readback and type readback at every
    derivation from the closure ([cstat]); readback at a right closure
    from readback at the closure at its head ([teq_rhead_rb]); and the
    motive at [bool], the circle and the universes, and at a left
    closure that unfolds, from the motive at its unfolding.

    Source: Written here, after C3's statements at a type (NbeGlue.v,
    CartesianCircle), which quantify over the closures equal to it; C4's take readback at
    every derivation from a closure, by the decision of 2026-11-01 on
    readback at a neutral's domain (docs/process/decisions.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflectBool, CartesianUniverses.NbeReflectS1,
    CartesianUniverses.NbeRbS1, CartesianUniverses.NbeReflectU,
    CartesianUniverses.NbeRbGlue, CartesianUniverses.NbeRbEl,
    CartesianUniverses.NbeReflectUnfold, CartesianUniverses.NbePerUnfold,
    CartesianUniverses.NbePerIrrel, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbePerExt, CartesianUniverses.NbeRbPi,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import NbePerUnfold NbePerIrrel NbePerSym NbePerExt NbeRbPi.
From Loquat.CartesianUniverses Require Export NbeReflectBool NbeReflectS1 NbeRbS1 NbeReflectU
  NbeRbGlue NbeRbEl NbeReflectUnfold.
Import ListNotations.

(** A closure at its head is not one that unfolds. *)
Ltac lhead_contra Hh :=
  first [unfold lhead in Hh; congruence
        | match goal with
          | Hc : forall sigma, exists A1 delta1, ccode _ sigma A1 delta1 |- _ =>
              let A1 := fresh in let d1 := fresh in let Hc0 := fresh in
              destruct (Hc dvar) as (A1 & d1 & Hc0); destruct (Hh _ _ Hc0)
          end].

Section Stat.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).
Hypothesis U_shift : forall j, j < l -> forall tau c c', U j c c' -> U j (comp_shift tau c) (comp_shift tau c').
Hypothesis U_urel : forall j, j < l -> releq (U j) (urel j (teq j)).

(** * The motive *)

(** Readback and type readback at every derivation from a closure. *)
Definition crb_every (A : ty) (rho : cenv) (delta : stage) : Prop :=
  forall Y rY dY RY, teq_ l U A rho delta Y rY dY RY -> cereg rY ->
    crb_at A rho delta Y rY dY RY /\ crbty_at A rho delta Y rY dY.

(** The statements at a closure and its relation. *)
Definition cstat (A : ty) (rho : cenv) (delta : stage) (R : crel) : Prop :=
  crefl_at l U A rho delta R /\ cglue_at l U A rho delta R /\ cdef_at R /\ crb_every A rho delta.

(** * Readback at a right closure's head *)

(** A derivation from a closure at its head to any closure gives one,
    with the same relation, to a closure at its head, at which readback
    and type readback give them at the first. *)
Lemma teq_rhead_rb A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho' -> lhead A rho delta ->
  exists A2 rho2 delta2, cereg rho2 /\ lhead A2 rho2 delta2 /\
    teq_ l U A rho delta A2 rho2 delta2 R /\
    (crb_at A rho delta A2 rho2 delta2 R -> crb_at A rho delta A' rho' delta' R) /\
    (crbty_at A rho delta A2 rho2 delta2 -> crbty_at A rho delta A' rho' delta').
Proof.
  induction 1; intros Hr' Hl.
  all: try solve [eexists; exists rho', delta'; split; [eassumption | split; [| split;
                    [econstructor; eassumption | split; intros X; exact X]]]; (exact I || assumption)].
  - unfold lhead in Hl; congruence.
  - destruct (IHteq_ Hr' Hl) as (A2 & rho2 & delta2 & M & Hh & D & Hb & Hy).
    exists A2, rho2, delta2; split; [exact M | split; [exact Hh | split; [exact D | split]]].
    + intros X; refine (crb_glue_r _ _ _ _ _ _ _ _ _ _ Hr' _ ltac:(eassumption) (Hb X)).
      intros c c' Hc; eapply (teq_creg l U U_creg); eassumption.
    + intros X; exact (crbty_glue_r _ _ _ _ _ _ _ _ _ Hr' ltac:(eassumption) (Hy X)).
  - destruct (H dvar) as (A1 & delta1 & Hc0); destruct (Hl _ _ Hc0).
  - destruct (H0 dvar) as (A1 & delta1 & Hc0).
    destruct (H2 _ _ Hc0 (cereg_code _ _ (creg_eval _ _ _ Hr')) Hl)
      as (A2 & rho2 & delta2 & M & Hh & D & Hb & Hy).
    exists A2, rho2, delta2; split; [exact M | split; [exact Hh | split; [exact D | split]]].
    + intros X c c' P; destruct (Hb X _ _ P) as (u & Hu & Hu').
      exists u; split; [exact Hu |].
      exact (crb_el _ _ _ _ _ _ _ (cereg_mono _ Hr')
               (proj1 (proj2 (teq_creg l U U_creg _ _ _ _ _ _ _ (H1 _ _ Hc0) _ _ P))) Hc0 Hu').
    + intros X; destruct (Hy X) as (T & HT & HT').
      exists T; split; [exact HT | exact (crbty_el_of _ _ _ _ _ _ Hr' Hc0 HT')].
  - exists (TEl t'), rho', delta'; split; [exact Hr' | split; [| split; [eapply teq_ne; eassumption |
      split; intros X; exact X]]].
    destruct H as (e & e' & _ & He' & _).
    apply (lhead_ne _ _ _ e' (cereg_mono _ Hr') He').
Qed.

(** A closure at its head has readback and type readback at every
    derivation from it once it has them at every derivation to a
    closure at its head. *)
Lemma crb_every_head A rho delta : lhead A rho delta ->
  (forall Y rY dY RY, teq_ l U A rho delta Y rY dY RY -> cereg rY -> lhead Y rY dY ->
     crb_at A rho delta Y rY dY RY /\ crbty_at A rho delta Y rY dY) ->
  crb_every A rho delta.
Proof.
  intros Hl H Y rY dY RY D G.
  destruct (teq_rhead_rb _ _ _ _ _ _ _ D G Hl) as (A2 & rho2 & delta2 & M & Hh & D2 & Hb & Hy).
  destruct (H _ _ _ _ D2 M Hh) as (B & T); split; [exact (Hb B) | exact (Hy T)].
Qed.

(** * The motive at [bool], the circle and the universes *)

Lemma cstat_bool rho delta R : releq R bool_rel -> cstat TBool rho delta R.
Proof.
  intros HR; split; [exact (crefl_bool l U _ _ _ HR) | split; [exact (cglue_bool l U _ _ _ HR) |
    split; [exact (cdef_bool _ HR) |]]].
  apply crb_every_head; [exact I |]; intros Y rY dY RY D G Hh.
  inversion D; subst; try lhead_contra Hh.
  split; [apply crb_bool; assumption | apply crbty_bool].
Qed.

Lemma cstat_s1 rho delta R : releq R s1_rel -> cstat TS1 rho delta R.
Proof.
  intros HR; split; [exact (crefl_s1 l U _ _ _ HR) | split; [exact (cglue_s1 l U _ _ _ HR) |
    split; [exact (cdef_s1 _ HR) |]]].
  apply crb_every_head; [exact I |]; intros Y rY dY RY D G Hh.
  inversion D; subst; try lhead_contra Hh.
  split; [apply crb_s1; assumption | apply crbty_s1].
Qed.

Lemma cstat_univ j rho delta R : j < l -> releq R (U j) -> cstat (TU j) rho delta R.
Proof.
  intros Hj HR; split; [exact (crefl_univ l U U_urel _ _ _ _ Hj HR) |
    split; [exact (cglue_univ l U U_urel _ _ _ _ Hj HR) | split; [exact (cdef_univ l U U_urel _ _ Hj HR) |]]].
  apply crb_every_head; [exact I |]; intros Y rY dY RY D G Hh.
  destruct (teq_univ_head l U _ _ _ _ _ _ _ D Hh) as (-> & _ & HRY).
  split; [exact (crb_univ l U U_urel _ _ _ _ _ _ Hj HRY) | apply crbty_univ].
Qed.

(** * The motive at a left closure that unfolds *)

(** At [teq_glue_l]: a Glue type whose cofibration holds has the
    statements of its [T]. *)
Lemma cstat_glue_l a T f B rho delta A' rho' delta' R : cereg rho -> cereg rho' ->
  decide [] (csubst delta a) = true -> teq_ l U T rho delta A' rho' delta' R ->
  cstat T rho delta R -> cstat (TGlue a T f B) rho delta R.
Proof.
  intros Gr Gr' Ha D (FT & GT & CT & BT).
  split; [exact (crefl_glue_l l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ Gr Gr' Ha D FT) |].
  split; [exact (cglue_glue_l l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ _ Gr Gr' Ha D GT) |].
  split; [exact CT |].
  intros Y rY dY RY DY G.
  pose proof (teq_glue_l_inv l U _ _ _ _ _ _ _ _ _ _ Ha DY) as DT.
  destruct (BT _ _ _ _ DT G) as (Hb & Hy); split.
  - refine (crb_glue_l _ _ _ _ _ _ _ _ _ _ Gr _ Ha Hb).
    intros c c' Hc; exact (teq_creg l U U_creg _ _ _ _ _ _ _ DT _ _ Hc).
  - exact (crbty_glue_l _ _ _ _ _ _ _ _ _ Gr Ha Hy).
Qed.

(** At [teq_el_l]: [TEl t], where [t] reads a code at the identity
    stage, has the statements of the code's decoding. *)
Lemma cstat_el_l t rho delta A' rho' delta' R A1 delta1 : cereg rho -> cereg rho' ->
  teq_ l U (TEl t) rho delta A' rho' delta' R -> ccode (ceval t rho delta) dvar A1 delta1 ->
  cstat A1 (ccode_env (ceval t rho delta) dvar) delta1 R -> cstat (TEl t) rho delta R.
Proof.
  intros Gr Gr' D Hc (FA & GA & CA & BA).
  split; [exact (crefl_el_l l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ Gr Gr' D Hc FA) |].
  split; [exact (cglue_el_l l U U_creg U_per U_ext U_shift _ _ _ _ _ _ _ _ _ Gr Gr' D Hc GA) |].
  split; [exact CA |].
  intros Y rY dY RY DY G.
  pose proof (teq_el_l_inv l U _ _ _ _ _ _ _ _ _ (cereg_mono _ Gr) Hc DY) as DA.
  destruct (BA _ _ _ _ DA G) as (Hb & Hy); split.
  - intros c c' P; destruct (Hb _ _ P) as (u & Hu & Hu').
    exists u; split; [| exact Hu'].
    exact (crb_el _ _ _ _ _ _ _ (cereg_mono _ Gr)
             (proj1 (proj1 (teq_creg l U U_creg _ _ _ _ _ _ _ DA _ _ P))) Hc Hu).
  - destruct Hy as (X & HX & HX').
    exists X; split; [exact (crbty_el_of _ _ _ _ _ _ Gr Hc HX) | exact HX'].
Qed.

End Stat.
