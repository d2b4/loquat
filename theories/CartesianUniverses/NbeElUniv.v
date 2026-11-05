(** A decoding moved along computations related at the universe in
    C4's completeness model (C4's Norm, part (n3d8g7c4a2b1c2b1),
    docs/plans/c4-norm.md): a derivation of [teq j] whose left side is
    a decoding [TEl t] moves, with the same relation, to [TEl u] under
    any environment and stage where [u] computes to codes related at
    the universe to [t]'s, [univ_rel (teq j)]. The two computations
    read neutral codes at the same stages, the same ones, and codes at
    the same stages, whose decodings are equal; so each premise of the
    derivation at [t]'s codes holds at [u]'s through these equalities,
    and the premises at the stages where [t] reads a neutral code by
    induction. [unat]'s clause at [TEl (var 0)] moves by this lemma
    from a computation to one glued to it stage by stage.

    Source: Written here, following C4's [teq_el_cof] (NbeElCof.v),
    whose induction on [teq_] at decodings it repeats for computations
    related at the universe in place of cofinal ones; the decodings
    move by transitivity and symmetry at the level (NbePerLaws.v), and
    the relations by [teq_irrel_x] (NbePerTrans.v). C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerShift,
    CartesianUniverses.NbePerTrans, Stdlib.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbePerShift.
From Loquat.CartesianUniverses Require Import NbePerTrans.

(** * Computations related at a universe *)

(** They read the same neutral code at a stage, and a code at the same
    stages. *)
Lemma univ_ne E c d sigma e : univ_rel E c d -> ccne c sigma e -> ccne d sigma e.
Proof.
  intros (Cc & _ & H) He.
  destruct (H (fun n => n) sigma) as [(e0 & He0 & He0') | (A & a & B & b & R & K & _)].
  - rewrite (ccne_unique _ _ _ _ (creg_mono _ Cc) He He0); exact He0'.
  - destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cc) He K).
Qed.

Lemma univ_ne_r E c d sigma e : univ_rel E c d -> ccne d sigma e -> ccne c sigma e.
Proof.
  intros (_ & Cd & H) He.
  destruct (H (fun n => n) sigma) as [(e0 & He0 & He0') | (A & a & B & b & R & _ & K & _)].
  - rewrite (ccne_unique _ _ _ _ (creg_mono _ Cd) He He0'); exact He0.
  - destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cd) He K).
Qed.

Lemma univ_code_r E c d sigma B b : univ_rel E c d -> ccode d sigma B b ->
  exists A a, ccode c sigma A a.
Proof.
  intros (_ & Cd & H) K.
  destruct (H (fun n => n) sigma) as [(e & _ & He) | (A & a & B0 & b0 & R & Ka & _ & _)];
    [destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cd) He K) | exists A, a; exact Ka].
Qed.

Lemma univ_cread_r E c d sigma : univ_rel E c d -> cread d sigma -> cread c sigma.
Proof.
  intros U [(B & b & K) | (e & He)];
    [left; exact (univ_code_r _ _ _ _ _ _ U K) | right; exists e; exact (univ_ne_r _ _ _ _ _ U He)].
Qed.

Section ElUniv.

Variable j : nat.

Let U_per : forall i, i < j -> per (uels j i) := fun i Hi => proj1 (uels_laws j i Hi).
Let U_ext : forall i, i < j -> cext (uels j i) := fun i Hi => proj2 (uels_laws j i Hi).

(** A code one computation reads at a stage is equal at [j] to the
    code the other reads there. *)
Lemma univ_code c d sigma A a : univ_rel (teq j) c d -> ccode c sigma A a ->
  (exists B b, ccode d sigma B b) /\
  forall B b, ccode d sigma B b -> exists R, teq j A (ccode_env c sigma) a B (ccode_env d sigma) b R.
Proof.
  intros (Cc & Cd & H) K.
  destruct (H (fun n => n) sigma) as [(e & He & _) | (A0 & a0 & B0 & b0 & R & Ka & Kb & D)];
    [destruct (ccne_ccode _ _ _ _ _ (creg_mono _ Cc) He K) |].
  split; [exists B0, b0; exact Kb |].
  intros B b K'.
  destruct (ccode_seq _ _ _ _ _ _ Cc Ka K) as (-> & Sa).
  destruct (ccode_seq _ _ _ _ _ _ Cd Kb K') as (-> & Sb).
  exists R.
  apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D (cereg_ren _ _ (cereg_code _ _ Cc))
                  (cereg_ren _ _ (cereg_code _ _ Cd))));
    [apply cereg_code, Cc | apply cereg_code, Cd | apply ceenv_ren_id | exact Sa
    | apply ceenv_ren_id | exact Sb].
Qed.

Lemma univ_eval_shift u E dE t rho delta tau : cereg E -> cereg rho ->
  univ_rel (teq j) (ceval u E dE) (ceval t rho delta) ->
  univ_rel (teq j) (ceval u (cenv_shift tau E) (dcomp tau dE)) (ceval t (cenv_shift tau rho) (dcomp tau delta)).
Proof.
  intros GE Gr H.
  exact (univ_rel_cext j U_ext _ _ _ _ (univ_rel_shift _ tau _ _ H)
           (comp_eq_shift_eval _ _ _ _ GE) (comp_eq_shift_eval _ _ _ _ Gr)
           (creg_eval _ _ _ (cereg_shift _ _ GE)) (creg_eval _ _ _ (cereg_shift _ _ Gr))).
Qed.

(** A derivation from [B] keeps its relation when [B] is replaced by
    a type equal to it. *)
Lemma teq_left A rA dA B rB dB R0 Z rZ dZ R : teq j A rA dA B rB dB R0 ->
  cereg rA -> cereg rB -> cereg rZ -> teq j B rB dB Z rZ dZ R -> teq j A rA dA Z rZ dZ R.
Proof.
  intros D0 GA GB GZ D.
  apply (teq_releq _ _ _ _ _ _ _ _ _
           (teq_trans_lvl _ _ _ _ _ _ _ _ D0 (cereg_mono _ GA) (cereg_mono _ GB) _ _ _ _ D (cereg_mono _ GZ))).
  exact (releq_sym _ _ (teq_irrel_x j (uels j) (fun i _ => uels_creg j i) U_per _ _ _ _ _ _ _ _ _ _ _
                          (cereg_mono _ GA) (cereg_mono _ GB) (cereg_mono _ GZ) D0 D)).
Qed.

(** A derivation into the shift of one computation's decoding at a
    stage moves into the shift of the other's. *)
Lemma univ_el_back c d sigma tau A a B b Z rZ dZ R : univ_rel (teq j) c d ->
  ccode c sigma A a -> ccode d sigma B b -> cereg rZ ->
  teq j Z rZ dZ B (cenv_shift tau (ccode_env d sigma)) (dcomp tau b) R ->
  teq j Z rZ dZ A (cenv_shift tau (ccode_env c sigma)) (dcomp tau a) R.
Proof.
  intros U K K' G D.
  pose proof (cereg_code _ sigma (proj1 U)) as Gc; pose proof (cereg_code _ sigma (proj1 (proj2 U))) as Gd.
  destruct (proj2 (univ_code _ _ _ _ _ U K) _ _ K') as (R0 & D0).
  destruct (teq_shift j (uels j) (fun i _ => uels_creg j i) U_per U_ext (fun i _ => uels_shift j i)
              _ _ _ _ _ _ _ D0 Gc Gd tau) as (R1 & D1 & _).
  pose proof (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D1 (cereg_mono _ (cereg_shift _ _ Gc))
                       (cereg_mono _ (cereg_shift _ _ Gd)))) as D2.
  exact (teq_trans_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ G) (cereg_mono _ (cereg_shift _ _ Gd)) _ _ _ _ D2
           (cereg_mono _ (cereg_shift _ _ Gc))).
Qed.

(** The Kripke premise at one computation's codes from the other's. *)
Lemma univ_kripke c d sigma sigma2 tau A1 a1 A2 a2 R : univ_rel (teq j) c d ->
  ccode c sigma A1 a1 -> ccode c sigma2 A2 a2 ->
  (forall B1 b1 B2 b2, ccode d sigma B1 b1 -> ccode d sigma2 B2 b2 ->
     teq j B2 (ccode_env d sigma2) b2 B1 (cenv_shift tau (ccode_env d sigma)) (dcomp tau b1) R) ->
  teq j A2 (ccode_env c sigma2) a2 A1 (cenv_shift tau (ccode_env c sigma)) (dcomp tau a1) R.
Proof.
  intros U K1 K2 H.
  destruct (proj1 (univ_code _ _ _ _ _ U K1)) as (B1 & b1 & K1').
  destruct (proj1 (univ_code _ _ _ _ _ U K2)) as (B2 & b2 & K2').
  destruct (proj2 (univ_code _ _ _ _ _ U K2) _ _ K2') as (R0 & D0).
  pose proof (proj1 U) as Cc; pose proof (proj1 (proj2 U)) as Cd.
  apply (teq_left _ _ _ _ _ _ _ _ _ _ _ D0 (cereg_code _ _ Cc) (cereg_code _ _ Cd)
           (cereg_shift _ _ (cereg_code _ _ Cc))).
  exact (univ_el_back _ _ _ _ _ _ _ _ _ _ _ _ U K1 K1' (cereg_code _ _ Cd) (H _ _ _ _ K1' K2')).
Qed.

Theorem teq_el_univ t rho delta X rX dX R :
  teq j (TEl t) rho delta X rX dX R -> cereg rho -> cereg rX ->
  forall u E dE, cereg E -> univ_rel (teq j) (ceval u E dE) (ceval t rho delta) ->
  cheads (ceval u E dE) -> teq j (TEl u) E dE X rX dX R.
Proof.
  intros D; unfold teq in D; remember (TEl t) as Y eqn:HY; revert t HY.
  induction D; intros t0 HY Gr Gr' u E dE GE Hu Hhu; try discriminate HY.
  - (* a Glue type on its cofibration on the right *)
    subst A; apply teq_glue_r; [| exact H0 | exact (IHD t0 eq_refl Gr Gr' u E dE GE Hu Hhu)].
    intros A1 d1 Hc; destruct (proj1 (univ_code _ _ _ _ _ Hu Hc)) as (A2 & d2 & Hc2); exact (H _ _ Hc2).
  - (* a code on the left *)
    injection HY as E0; subst t0.
    apply (teq_el_l _ _ _ _ _ _ _ _ Rn); [| | | | exact Hhu].
    + split; [destruct (proj1 H) as (A1 & d1 & K); exact (univ_code_r _ _ _ _ _ _ Hu K) |].
      intros sigma; exact (univ_cread_r _ _ _ _ Hu (proj2 H sigma)).
    + intros A1 d1 K; destruct (proj1 (univ_code _ _ _ _ _ Hu K)) as (B1 & f1 & K').
      destruct (proj2 (univ_code _ _ _ _ _ Hu K) _ _ K') as (R0 & D0).
      exact (teq_left _ _ _ _ _ _ _ _ _ _ _ D0 (cereg_code _ _ (creg_eval _ _ _ GE))
               (cereg_code _ _ (creg_eval _ _ _ Gr)) Gr' (H0 _ _ K')).
    + intros sigma A1 d1 A2 d2 K1 K2; exact (univ_kripke _ _ _ _ _ _ _ _ _ _ Hu K1 K2 (H2 sigma)).
    + intros sigma A1 d1 e K Ke; destruct (proj1 (univ_code _ _ _ _ _ Hu K)) as (B1 & f1 & K').
      apply (univ_el_back _ _ _ _ _ _ _ _ _ _ _ _ Hu K K' (cereg_shift _ _ GE)).
      exact (H5 _ _ _ _ K' (univ_ne _ _ _ _ _ Hu Ke) t eq_refl (cereg_shift _ _ Gr)
               (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr))) u _ _ (cereg_shift _ _ GE)
               (univ_eval_shift _ _ _ _ _ _ _ GE Gr Hu) (cheads_eval_shift _ _ _ _ GE Hhu)).
  - (* a code on the right, against a neutral code *)
    subst A; apply (teq_el_r _ _ _ _ _ _ _ _ Rn); [| exact H0 | | exact H3 | exact H5 | exact H7].
    + intros A1 d1 K; destruct (proj1 (univ_code _ _ _ _ _ Hu K)) as (B1 & f1 & K'); exact (H _ _ K').
    + intros A1 d1 K; exact (H2 _ _ K t0 eq_refl Gr (cereg_code _ _ (creg_eval _ _ _ Gr')) u E dE GE Hu Hhu).
  - (* neutral codes *)
    injection HY as E0; subst t0.
    apply (teq_ne _ _ _ _ _ _ _ _ Rs _ Rq Rq'); [| | | | | | exact H7 | exact H8 | | exact H12 | exact Hhu | assumption].
    + destruct H as (e & e' & He & He' & E0); exists e, e'.
      split; [exact (univ_ne_r _ _ _ _ _ Hu He) | split; [exact He' | exact E0]].
    + intros sigma; destruct (H0 sigma) as [(e & e' & He & He' & E0) | (A1 & d1 & A1' & d1' & Hc & Hc')].
      * left; exists e, e'; split; [exact (univ_ne_r _ _ _ _ _ Hu He) | split; [exact He' | exact E0]].
      * right; destruct (univ_code_r _ _ _ _ _ _ Hu Hc) as (A2 & d2 & Hc2).
        exists A2, d2, A1', d1'; split; assumption.
    + intros sigma A1 d1 A1' d1' Hc Hc'; destruct (proj1 (univ_code _ _ _ _ _ Hu Hc)) as (B1 & f1 & K').
      destruct (proj2 (univ_code _ _ _ _ _ Hu Hc) _ _ K') as (R0 & D0).
      exact (teq_left _ _ _ _ _ _ _ _ _ _ _ D0 (cereg_code _ _ (creg_eval _ _ _ GE))
               (cereg_code _ _ (creg_eval _ _ _ Gr)) (cereg_code _ _ (creg_eval _ _ _ Gr'))
               (H1 _ _ _ _ _ K' Hc')).
    + assert (N : forall sigma, (exists e, ccne (ceval t rho delta) sigma e) <->
                                (exists e, ccne (ceval u E dE) sigma e))
        by (intros sigma; split; intros (e & He); exists e;
            [exact (univ_ne_r _ _ _ _ _ Hu He) | exact (univ_ne _ _ _ _ _ Hu He)]).
      assert (C : forall sigma, (exists A1 d1, ccode (ceval t rho delta) sigma A1 d1) <->
                                (exists A1 d1, ccode (ceval u E dE) sigma A1 d1))
        by (intros sigma; split; intros (A1 & d1 & Hc);
            [exact (univ_code_r _ _ _ _ _ _ Hu Hc) | exact (proj1 (univ_code _ _ _ _ _ Hu Hc))]).
      intros c c'; rewrite (H3 c c').
      split; intros (Cc & Cc' & Hs); (split; [exact Cc | split; [exact Cc' |]]);
        intros sigma; destruct (Hs sigma) as [Hn Hcd];
        split; intros X; first [apply Hn, (N sigma), X | apply Hcd, (C sigma), X].
    + intros sigma A1 d1 Hc s0; destruct (proj1 (univ_code _ _ _ _ _ Hu Hc)) as (B1 & f1 & K').
      exact (univ_cread_r _ _ _ _ Hu (H4 _ _ _ K' s0)).
    + intros sigma s0 A1 d1 A2 d2 K1 K2; exact (univ_kripke _ _ _ _ _ _ _ _ _ _ Hu K1 K2 (H5 sigma s0)).
    + intros sigma s0 A1 d1 e K Ke; destruct (proj1 (univ_code _ _ _ _ _ Hu K)) as (B1 & f1 & K').
      apply (univ_el_back _ _ _ _ _ _ _ _ _ _ _ _ Hu K K' (cereg_shift _ _ GE)).
      exact (H11 _ _ _ _ _ K' (univ_ne _ _ _ _ _ Hu Ke) t eq_refl (cereg_shift _ _ Gr)
               (cereg_shift _ _ (cereg_code _ _ (creg_eval _ _ _ Gr))) u _ _ (cereg_shift _ _ GE)
               (univ_eval_shift _ _ _ _ _ _ _ GE Gr Hu) (cheads_eval_shift _ _ _ _ GE Hhu)).
Qed.

End ElUniv.
