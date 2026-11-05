(** Toward C4's completeness model under stages (NbePerShift.v):
    cofibrations, the codes a term reads and ungluing at later stages,
    and the naturality of the codes a term reads under a closure
    shifted by a stage. Part (n3d5c2b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's NbePerShiftGlue.v
    (CartesianCircle). Departures: the codes, which C3 does not
    have; a computation reads each stage on its own, so the code it
    reads at a stage is moved to the composite stage of a shifted
    closure, and the naturality of the codes from one stage is composed
    from the naturality at the identity stage and at the composite
    stage (the decision of 2026-10-31 on the clauses at [TEl]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeShiftLaws, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianUniverses Require Export NbeShiftLaws.
Import ListNotations.

(** * Readings at later stages *)

(** The codes a term reads under a shifted closure are those it reads
    at the composite stage. *)
Lemma ccode_shift t rho delta tau sigma B e : cereg rho ->
  ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma B e ->
  exists e', ccode (ceval t rho delta) (dcomp sigma tau) B e' /\ seq e e'.
Proof.
  intros G Hb; exact (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_eval tau t rho delta G)) Hb).
Qed.

Lemma ccode_shift_r t rho delta tau sigma B e : cereg rho ->
  ccode (ceval t rho delta) (dcomp sigma tau) B e ->
  exists e', ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma B e' /\ seq e e'.
Proof.
  intros G Hb; exact (ccode_ext _ _ sigma _ _ (comp_eq_shift_eval tau t rho delta G) Hb).
Qed.

Lemma ceenv_code_shift t rho delta tau sigma : cereg rho ->
  ceenv (ccode_env (ceval t rho delta) (dcomp sigma tau))
    (ccode_env (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma).
Proof. intros G; exact (ceenv_code _ _ sigma (comp_eq_shift_eval tau t rho delta G)). Qed.

Lemma ccne_shift t rho delta tau sigma e : cereg rho ->
  ccne (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma e <-> ccne (ceval t rho delta) (dcomp sigma tau) e.
Proof.
  intros G; pose proof (comp_eq_shift_eval tau t rho delta G) as E.
  split; intros H; [exact (ccne_ext _ _ _ _ (comp_eq_sym _ _ E) H) | exact (ccne_ext _ _ sigma _ E H)].
Qed.

Lemma decide_seq a s s' : seq s s' -> decide [] (csubst s a) = decide [] (csubst s' a).
Proof. intros S; rewrite (csubst_seq _ _ a S); reflexivity. Qed.

(** * Ungluing at later stages *)

Lemma comp_eq_unglue_comp a f rho delta sigma tau c : cereg rho ->
  comp_eq (cunglue a (cenv_shift (dcomp sigma tau) rho) (dcomp (dcomp sigma tau) delta)
             (ceval f (cenv_shift (dcomp sigma tau) rho) (dcomp (dcomp sigma tau) delta)) c)
    (cunglue a (cenv_shift sigma (cenv_shift tau rho)) (dcomp sigma (dcomp tau delta))
       (ceval f (cenv_shift sigma (cenv_shift tau rho)) (dcomp sigma (dcomp tau delta))) c).
Proof.
  intros G; apply comp_eq_unglue;
    [apply dcomp_assoc | apply comp_eq_eval; [apply ceenv_sym, ceenv_shift_comp, G | apply dcomp_assoc]
    | apply comp_eq_refl].
Qed.

Lemma comp_eq_unglue_shift a f rho delta tau c : cereg rho -> creg c ->
  comp_eq (comp_shift tau (cunglue a rho delta (ceval f rho delta) c))
    (cunglue a (cenv_shift tau rho) (dcomp tau delta) (ceval f (cenv_shift tau rho) (dcomp tau delta))
       (comp_shift tau c)).
Proof.
  intros G C; eapply comp_eq_trans; [apply comp_eq_shift_unglue; [apply creg_eval, G | exact C] |].
  apply comp_eq_unglue; [apply seq_refl | apply comp_eq_shift_eval, G | apply comp_eq_refl].
Qed.

Section Codes.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_per : forall j, j < l -> per (U j).
Hypothesis U_ext : forall j, j < l -> cext (U j).

(** * Moving a derivation *)

Lemma teq_mv A rho delta A' rho' delta' R rho1 delta1 rho1' delta1' :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' -> cereg rho1 -> cereg rho1' ->
  ceenv rho rho1 -> seq delta delta1 -> ceenv rho' rho1' -> seq delta' delta1' ->
  teq_ l U A rho1 delta1 A' rho1' delta1' R.
Proof.
  intros D G G'; exact (proj1 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ D G G') rho1 delta1 rho1' delta1').
Qed.

Lemma teq_cext A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' -> cext R.
Proof.
  intros D G G'; exact (proj2 (teq_ext l U U_creg U_ext _ _ _ _ _ _ _ D G G')).
Qed.

(** Two derivations from one left closure have one relation. *)
Lemma teq_irr A rho delta A' rho' delta' R A'' rho'' delta'' R' :
  teq_ l U A rho delta A' rho' delta' R -> teq_ l U A rho delta A'' rho'' delta'' R' ->
  cereg rho -> cereg rho'' -> releq R R'.
Proof.
  intros D D' G G''.
  apply (teq_irrel l U _ _ _ _ _ _ _ U_creg D (cereg_mono _ G) l U _ _ _ _ D' (cereg_mono _ G'')).
  intros; apply releq_refl.
Qed.

(** * Natural codes under a stage *)

(** The naturality of the codes [t] reads, from the identity stage,
    under a closure shifted by [τ]: the code at a stage [σ] is the code
    at [σ ∘ τ] of the unshifted closure, and the code at the identity
    stage the one at [τ], whose naturality, shifted by [σ], composes
    with the naturality at [σ ∘ τ]. *)
Lemma teq_nat_shift t rho delta tau (Rn : stage -> crel) A0 d0 : cereg rho ->
  ccode (ceval t rho delta) dvar A0 d0 ->
  (forall sigma A1 delta1 A2 delta2, ccode (ceval t rho delta) dvar A1 delta1 ->
     ccode (ceval t rho delta) sigma A2 delta2 ->
     teq_ l U A2 (ccode_env (ceval t rho delta) sigma) delta2
       A1 (cenv_shift sigma (ccode_env (ceval t rho delta) dvar)) (dcomp sigma delta1) (Rn sigma)) ->
  (forall sigma A1 delta1 A2 delta2 s, ccode (ceval t rho delta) dvar A1 delta1 ->
     ccode (ceval t rho delta) sigma A2 delta2 -> exists Rx,
     teq_ l U A2 (cenv_shift s (ccode_env (ceval t rho delta) sigma)) (dcomp s delta2)
       A1 (cenv_shift s (cenv_shift sigma (ccode_env (ceval t rho delta) dvar))) (dcomp s (dcomp sigma delta1)) Rx) ->
  forall sigma B1 e1 B2 e2, ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) dvar B1 e1 ->
  ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma B2 e2 ->
  teq_ l U B2 (ccode_env (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma) e2
    B1 (cenv_shift sigma (ccode_env (ceval t (cenv_shift tau rho) (dcomp tau delta)) dvar)) (dcomp sigma e1)
    (Rn (dcomp sigma tau)).
Proof.
  intros G Hc0 N IN sigma B1 e1 B2 e2 Hb1 Hb2.
  pose proof (creg_eval t rho delta G) as Ct.
  destruct (ccode_shift _ _ _ _ _ _ _ G Hb1) as (e1' & Hc1 & S1).
  destruct (ccode_shift _ _ _ _ _ _ _ G Hb2) as (e2' & Hc2 & S2).
  pose proof (N _ _ _ _ _ Hc0 Hc2) as N3.
  destruct (IN (dcomp dvar tau) _ _ _ _ sigma Hc0 Hc1) as (Rx & DX).
  pose proof (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DX ltac:(apply cereg_mono; reg)
                       ltac:(apply cereg_mono; reg))) as SX.
  assert (N3m : teq_ l U B2 (ccode_env (ceval t rho delta) (dcomp sigma tau)) e2'
                  A0 (cenv_shift sigma (cenv_shift (dcomp dvar tau) (ccode_env (ceval t rho delta) dvar)))
                  (dcomp sigma (dcomp (dcomp dvar tau) d0)) (Rn (dcomp sigma tau))).
  { apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ N3); [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl | |].
    - eapply ceenv_trans; [intros k; apply comp_eq_shift_seq; [apply (cereg_code _ _ Ct) |] |
        apply ceenv_sym, ceenv_shift_comp, (cereg_code _ _ Ct)].
      apply dcomp_seq; [apply seq_refl | apply seq_sym, dcomp_id_l].
    - eapply seq_trans; [apply dcomp_assoc |].
      apply dcomp_seq; [apply seq_refl | apply dcomp_seq; [apply seq_sym, dcomp_id_l | apply seq_refl]]. }
  pose proof (teq_trans l U U_creg U_per _ _ _ _ _ _ _ N3m ltac:(apply cereg_mono; reg) ltac:(apply cereg_mono; reg)
                _ _ _ _ SX ltac:(apply cereg_mono; reg)) as T3.
  apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ T3); [reg | reg | reg | reg | apply ceenv_code_shift, G | apply seq_sym, S2
    | apply ceenv_shift, ceenv_code_shift, G | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
Qed.

Lemma cread_shift_r t rho delta tau sigma : cereg rho ->
  cread (ceval t rho delta) (dcomp sigma tau) -> cread (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma.
Proof.
  intros G [(B & e & Hb) | (x & Hx)]; [left | right; exists x; apply (proj2 (ccne_shift _ _ _ _ _ _ G)), Hx].
  destruct (ccode_shift_r _ _ _ _ _ _ _ G Hb) as (e' & Hb' & _); exists B, e'; exact Hb'.
Qed.

(** A term that reads a code at [τ], and a code or a neutral code at
    every stage, does so under the closure shifted by [τ] from its
    identity stage on. *)
Lemma ccodes_shift t rho delta tau A d : cereg rho -> ccodes (ceval t rho delta) ->
  ccode (ceval t rho delta) tau A d -> ccodes (ceval t (cenv_shift tau rho) (dcomp tau delta)).
Proof.
  intros G [_ H] Hc; pose proof (creg_eval t rho delta G) as Ct; split.
  - destruct (ccode_stage_seq _ _ _ _ _ Ct (seq_sym _ _ (dcomp_id_l tau)) Hc) as (d1 & Hc1 & _).
    destruct (ccode_shift_r _ _ _ _ _ _ _ G Hc1) as (d2 & Hc2 & _); exists A, d2; exact Hc2.
  - intros sigma; destruct (H (dcomp sigma tau)) as [(B & e & Hb) | (x & Hx)].
    + left; destruct (ccode_shift_r _ _ _ _ _ _ _ G Hb) as (e' & Hb' & _); exists B, e'; exact Hb'.
    + right; exists x; apply (proj2 (ccne_shift _ _ _ _ _ _ G)), Hx.
Qed.

(** The last premise of [teq_el_l] under a closure shifted by [τ]: at
    a stage [σ] where the shifted closure reads a neutral code, the
    premise at [σ ∘ τ], composed with the shift by [σ] of the
    naturality at [τ]. *)
Lemma teq_ne_shift t rho delta tau (Rn : stage -> crel) A0 d0 : cereg rho ->
  ccode (ceval t rho delta) dvar A0 d0 ->
  (forall sigma A1 delta1 e, ccode (ceval t rho delta) dvar A1 delta1 -> ccne (ceval t rho delta) sigma e ->
     teq_ l U (TEl t) (cenv_shift sigma rho) (dcomp sigma delta)
       A1 (cenv_shift sigma (ccode_env (ceval t rho delta) dvar)) (dcomp sigma delta1) (Rn sigma)) ->
  (forall sigma A1 delta1 A2 delta2 s, ccode (ceval t rho delta) dvar A1 delta1 ->
     ccode (ceval t rho delta) sigma A2 delta2 -> exists Rx,
     teq_ l U A2 (cenv_shift s (ccode_env (ceval t rho delta) sigma)) (dcomp s delta2)
       A1 (cenv_shift s (cenv_shift sigma (ccode_env (ceval t rho delta) dvar))) (dcomp s (dcomp sigma delta1)) Rx) ->
  forall sigma B1 e1 x, ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) dvar B1 e1 ->
  ccne (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma x ->
  teq_ l U (TEl t) (cenv_shift sigma (cenv_shift tau rho)) (dcomp sigma (dcomp tau delta))
    B1 (cenv_shift sigma (ccode_env (ceval t (cenv_shift tau rho) (dcomp tau delta)) dvar)) (dcomp sigma e1)
    (Rn (dcomp sigma tau)).
Proof.
  intros G Hc0 Ne IN sigma B1 e1 x Hb1 Hx.
  pose proof (creg_eval t rho delta G) as Ct.
  destruct (ccode_shift _ _ _ _ _ _ _ G Hb1) as (e1' & Hc1 & S1).
  pose proof (Ne _ _ _ _ Hc0 (proj1 (ccne_shift _ _ _ _ _ _ G) Hx)) as N3.
  destruct (IN (dcomp dvar tau) _ _ _ _ sigma Hc0 Hc1) as (Rx & DX).
  pose proof (proj1 (teq_sym l U U_creg U_per _ _ _ _ _ _ _ DX ltac:(apply cereg_mono; reg)
                       ltac:(apply cereg_mono; reg))) as SX.
  assert (N3m : teq_ l U (TEl t) (cenv_shift sigma (cenv_shift tau rho)) (dcomp sigma (dcomp tau delta))
                  A0 (cenv_shift sigma (cenv_shift (dcomp dvar tau) (ccode_env (ceval t rho delta) dvar)))
                  (dcomp sigma (dcomp (dcomp dvar tau) d0)) (Rn (dcomp sigma tau))).
  { apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ N3); [reg | reg | reg | reg | apply ceenv_sym, ceenv_shift_comp, G
      | apply dcomp_assoc | |].
    - eapply ceenv_trans; [intros k; apply comp_eq_shift_seq; [apply (cereg_code _ _ Ct) |] |
        apply ceenv_sym, ceenv_shift_comp, (cereg_code _ _ Ct)].
      apply dcomp_seq; [apply seq_refl | apply seq_sym, dcomp_id_l].
    - eapply seq_trans; [apply dcomp_assoc |].
      apply dcomp_seq; [apply seq_refl | apply dcomp_seq; [apply seq_sym, dcomp_id_l | apply seq_refl]]. }
  pose proof (teq_trans l U U_creg U_per _ _ _ _ _ _ _ N3m ltac:(apply cereg_mono; reg) ltac:(apply cereg_mono; reg)
                _ _ _ _ SX ltac:(apply cereg_mono; reg)) as T3.
  apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ T3); [reg | reg | reg | reg | apply ceenv_refl | apply seq_refl
    | apply ceenv_shift, ceenv_code_shift, G | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
Qed.

(** Codes that are natural from every stage where they are read, under
    a closure shifted by [τ]. *)
Lemma ne_nat_shift t rho delta tau (Rq : stage -> stage -> crel) : cereg rho ->
  (forall sigma A1 delta1, ccode (ceval t rho delta) sigma A1 delta1 -> forall s,
     cread (ceval t rho delta) (dcomp s sigma)) ->
  (forall sigma s A1 delta1 A2 delta2, ccode (ceval t rho delta) sigma A1 delta1 ->
     ccode (ceval t rho delta) (dcomp s sigma) A2 delta2 ->
     teq_ l U A2 (ccode_env (ceval t rho delta) (dcomp s sigma)) delta2
       A1 (cenv_shift s (ccode_env (ceval t rho delta) sigma)) (dcomp s delta1) (Rq sigma s)) ->
  (forall sigma s A1 delta1 e, ccode (ceval t rho delta) sigma A1 delta1 ->
     ccne (ceval t rho delta) (dcomp s sigma) e ->
     teq_ l U (TEl t) (cenv_shift (dcomp s sigma) rho) (dcomp (dcomp s sigma) delta)
       A1 (cenv_shift s (ccode_env (ceval t rho delta) sigma)) (dcomp s delta1) (Rq sigma s)) ->
  (forall sigma A1 delta1, ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma A1 delta1 -> forall s,
     cread (ceval t (cenv_shift tau rho) (dcomp tau delta)) (dcomp s sigma)) /\
  (forall sigma s A1 delta1 A2 delta2, ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma A1 delta1 ->
     ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) (dcomp s sigma) A2 delta2 ->
     teq_ l U A2 (ccode_env (ceval t (cenv_shift tau rho) (dcomp tau delta)) (dcomp s sigma)) delta2
       A1 (cenv_shift s (ccode_env (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma)) (dcomp s delta1)
       (Rq (dcomp sigma tau) s)) /\
  (forall sigma s A1 delta1 e, ccode (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma A1 delta1 ->
     ccne (ceval t (cenv_shift tau rho) (dcomp tau delta)) (dcomp s sigma) e ->
     teq_ l U (TEl t) (cenv_shift (dcomp s sigma) (cenv_shift tau rho)) (dcomp (dcomp s sigma) (dcomp tau delta))
       A1 (cenv_shift s (ccode_env (ceval t (cenv_shift tau rho) (dcomp tau delta)) sigma)) (dcomp s delta1)
       (Rq (dcomp sigma tau) s)).
Proof.
  intros G P N Q; pose proof (creg_eval t rho delta G) as Ct.
  assert (SA : forall s sigma, seq (dcomp s (dcomp sigma tau)) (dcomp (dcomp s sigma) tau))
    by (intros; apply seq_sym, dcomp_assoc).
  split; [| split].
  - intros sigma B1 e1 Hb s; destruct (ccode_shift _ _ _ _ _ _ _ G Hb) as (e1' & Hb' & _).
    exact (cread_shift_r _ _ _ _ _ G (cread_seq _ _ _ Ct (SA s sigma) (P _ _ _ Hb' s))).
  - intros sigma s B1 e1 B2 e2 Hb1 Hb2.
    destruct (ccode_shift _ _ _ _ _ _ _ G Hb1) as (e1' & Hc1 & S1).
    destruct (ccode_shift _ _ _ _ _ _ _ G Hb2) as (e2' & Hc2 & S2).
    destruct (ccode_stage_seq _ _ _ _ _ Ct (seq_sym _ _ (SA s sigma)) Hc2) as (e2'' & Hc3 & S3).
    apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (N _ _ _ _ _ _ Hc1 Hc3)); [reg | reg | reg | reg | | | |].
    + eapply ceenv_trans; [apply ceenv_code_seq; [exact Ct | apply SA] | apply ceenv_code_shift, G].
    + eapply seq_trans; [apply seq_sym, S3 | apply seq_sym, S2].
    + apply ceenv_shift, ceenv_code_shift, G.
    + apply dcomp_seq; [apply seq_refl | apply seq_sym, S1].
  - intros sigma s B1 e1 x Hb1 Hx.
    destruct (ccode_shift _ _ _ _ _ _ _ G Hb1) as (e1' & Hc1 & S1).
    pose proof (ccne_seq _ _ _ _ Ct (seq_sym _ _ (SA s sigma)) (proj1 (ccne_shift _ _ _ _ _ _ G) Hx)) as Hx'.
    apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (Q _ _ _ _ _ Hc1 Hx')); [reg | reg | reg | reg | | | |].
    + eapply ceenv_trans; [intros k; apply comp_eq_shift_seq; [apply G | apply SA] |].
      apply ceenv_sym, ceenv_shift_comp, G.
    + eapply seq_trans; [apply dcomp_seq; [apply SA | apply seq_refl] |].
      apply dcomp_assoc.
    + apply ceenv_shift, ceenv_code_shift, G.
    + apply dcomp_seq; [apply seq_refl | apply seq_sym, S1].
Qed.

(** Codes that are natural from every stage give the premises of
    [teq_el_l] but the last where a code is read at the identity
    stage. *)
Lemma el_of_ne c (Rq : stage -> stage -> crel) A1 d1 : creg c -> ccode c dvar A1 d1 ->
  (forall sigma A1 delta1, ccode c sigma A1 delta1 -> forall s, cread c (dcomp s sigma)) ->
  (forall sigma s A1 delta1 A2 delta2, ccode c sigma A1 delta1 -> ccode c (dcomp s sigma) A2 delta2 ->
     teq_ l U A2 (ccode_env c (dcomp s sigma)) delta2
       A1 (cenv_shift s (ccode_env c sigma)) (dcomp s delta1) (Rq sigma s)) ->
  ccodes c /\
  (forall sigma B1 e1 B2 e2, ccode c dvar B1 e1 -> ccode c sigma B2 e2 ->
     teq_ l U B2 (ccode_env c sigma) e2 B1 (cenv_shift sigma (ccode_env c dvar)) (dcomp sigma e1) (Rq dvar sigma)).
Proof.
  intros Ct Hc P N; split.
  - split; [exists A1, d1; exact Hc |].
    intros sigma; exact (cread_seq _ _ _ Ct (dcomp_id_r sigma) (P _ _ _ Hc sigma)).
  - intros sigma B1 e1 B2 e2 Hb1 Hb2.
    destruct (ccode_stage_seq _ _ _ _ _ Ct (seq_sym _ _ (dcomp_id_r sigma)) Hb2) as (e3 & Hb3 & S3).
    apply (teq_mv _ _ _ _ _ _ _ _ _ _ _ (N _ _ _ _ _ _ Hb1 Hb3)); [reg | reg | reg | reg | | apply seq_sym, S3
      | apply ceenv_refl | apply seq_refl].
    apply ceenv_code_seq; [exact Ct | apply dcomp_id_r].
Qed.

(** The last premise of [teq_el_l], from the like premise of [teq_ne]
    at the identity stage. *)
Lemma el_ne_of_ne t rho delta (Rq : stage -> stage -> crel) : cereg rho ->
  (forall sigma s A1 delta1 e, ccode (ceval t rho delta) sigma A1 delta1 ->
     ccne (ceval t rho delta) (dcomp s sigma) e ->
     teq_ l U (TEl t) (cenv_shift (dcomp s sigma) rho) (dcomp (dcomp s sigma) delta)
       A1 (cenv_shift s (ccode_env (ceval t rho delta) sigma)) (dcomp s delta1) (Rq sigma s)) ->
  forall sigma A1 delta1 e, ccode (ceval t rho delta) dvar A1 delta1 -> ccne (ceval t rho delta) sigma e ->
  teq_ l U (TEl t) (cenv_shift sigma rho) (dcomp sigma delta)
    A1 (cenv_shift sigma (ccode_env (ceval t rho delta) dvar)) (dcomp sigma delta1) (Rq dvar sigma).
Proof.
  intros G Q sigma A1 d1 e Hc He; pose proof (creg_eval t rho delta G) as Ct.
  apply (teq_mv _ _ _ _ _ _ _ _ _ _ _
           (Q _ _ _ _ _ Hc (ccne_seq _ _ _ _ Ct (seq_sym _ _ (dcomp_id_r sigma)) He)));
    [reg | reg | reg | reg | intros k; apply comp_eq_shift_seq; [apply G | apply dcomp_id_r]
    | apply dcomp_seq; [apply dcomp_id_r | apply seq_refl] | apply ceenv_refl | apply seq_refl].
Qed.

End Codes.
