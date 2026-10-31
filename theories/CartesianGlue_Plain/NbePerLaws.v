(** The laws of C2-Plain's relations (NbeClaws.v states them): at a
    closure equal to another, [cper] is the other's relation and a
    partial equivalence, and [cteq] is symmetric and transitive; by
    induction on the type, from NbePerLawsGlue.v at Glue types.

    Source: Written here, following C2's NbePerLaws.v (CartesianGlue)
    for the fragment, and through it Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46): the PER laws proved simultaneously with the
    definition.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbePerLawsGlue.

    License: MIT. *)

From Loquat.CartesianGlue_Plain Require Export NbePerLawsGlue.

(** * The partial-equivalence laws *)

Theorem cteq_laws_hold A : forall rho delta A' rho' delta',
  cteq A rho delta A' rho' delta' -> cteq_laws A rho delta A' rho' delta'.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT e B IHB];
    intros rho delta A' rho' delta' H; [| | | | exact (cteq_laws_glue _ _ _ IHT IHB _ _ _ _ _ _ H)];
    apply cteq_laws_head_r; simpl in H; revert H; generalize (ty_head A' delta'); clear A';
    intros [| A' B' | A' B' | A' a0' a1' | ? ? ? ?] H; try (hnf in H; contradiction H).
  split; [split; [reflexivity | split] |
    split; [exact I | split; intros A'' rho'' delta'' H''; exact H'']].
  - intros c c' (R & R' & S & S' & Hc). split; [exact R' | split; [exact R |]].
    split; [exact S' | split; [exact S |]].
    intros sigma. destruct (Hc sigma) as (t & H1 & H2).
    exists t; split; assumption.
  - intros c c' c'' (R & _ & S & _ & H1) (_ & R'' & _ & S'' & H2).
    split; [exact R | split; [exact R'' |]]. split; [exact S | split; [exact S'' |]].
    intros sigma.
    destruct (H1 sigma) as (t & Ha & Hb), (H2 sigma) as (t' & Hb' & Hc).
    rewrite (cnf_unique _ _ _ _ Hb Hb') in Ha. exists t'; split; assumption.
Qed.

Corollary cteq_claws A rho delta A' rho' delta' :
  cteq A rho delta A' rho' delta' -> claws A rho delta A' rho' delta'.
Proof. intros H; apply (proj1 (cteq_laws_hold _ _ _ _ _ _ H)). Qed.

Corollary cteq_sym A rho delta A' rho' delta' :
  cteq A rho delta A' rho' delta' -> cteq A' rho' delta' A rho delta.
Proof. intros H; apply (proj1 (proj2 (cteq_laws_hold _ _ _ _ _ _ H))). Qed.

Corollary cteq_trans A rho delta A' rho' delta' A'' rho'' delta'' :
  cteq A rho delta A' rho' delta' -> cteq A' rho' delta' A'' rho'' delta'' ->
  cteq A rho delta A'' rho'' delta''.
Proof. intros H; apply (proj2 (proj2 (proj2 (cteq_laws_hold _ _ _ _ _ _ H)))). Qed.
