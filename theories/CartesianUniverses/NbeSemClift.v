(** The lift at a universe in C4's completeness model (C4's Norm, part
    (n3d8e6b2e), docs/plans/c4-norm.md): codes equal at the universe
    [TU l] have lifts equal at [TU (S l)] (Typing.v's [E_clift];
    NbeSemJudg.v states the judgments).

    Source: Written here. C3 (CartesianCircle) has no universes. The
    relation at a universe, [urel] (NbePer.v), asks three things of the
    lifts. Their codes' decodings are related by [univ_rel] and are
    natural ([unat]): a lifted code reads the lifts of the codes it
    lifts, at cofinal environments (NbeLiftReadings.v), and the lift of
    a decoding is equal to it with the same relation ([teq_lift_lr],
    NbePerLift.v), which holds at the level above ([teq_cumu]). And they
    read back alike at [S l]: a lifted code reads back there to the
    [nflift] of the code's readback at [l] (LiftReadback.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemElLift,
    CartesianUniverses.NbePerLevels, CartesianUniverses.LiftReadback,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Export NbeSemElLift.
From Loquat.CartesianUniverses Require Import NbePerLevels LiftReadback.
Import ListNotations.

(** * The readback of a lift *)

(** The environment of a regular computation grows with the fuel. *)
Lemma env_lle_cat rho m m' : cereg rho -> m <= m' -> env_lle (cat rho m) (cat rho m').
Proof. intros G H k s; apply rle_rlle, (cereg_mono _ G k _ _ H). Qed.

(** A code that reads back at [TU l] to [x] has a lift that reads back
    at [TU (S l)] to [nflift x]. *)
Lemma urb_clift l t rho delta xi sigma x : cereg rho ->
  urb l (cren xi (comp_shift sigma (ceval t rho delta))) x ->
  urb (S l) (cren xi (comp_shift sigma (ceval (clift t) rho delta))) (nflift x).
Proof.
  intros G (m & E); exists (S (2 * m)).
  set (v' := fun s => rd_ren xi (eval (2 * m) t (cat rho (S (2 * m))) delta (dcomp s sigma))).
  rewrite (readback_ext _ (TU (S l)) (fun _ => vbot) (fun _ => vbot) dvar dvar
             (cren xi (comp_shift sigma (ceval (clift t) rho delta)) (S (2 * m)))
             (fun s => rlift (v' s)));
    [| intros k s; apply req_refl | apply seq_refl |].
  - apply (readback_u_lift m (S (2 * m)) l (fun _ => vbot) (fun _ => vbot) dvar dvar
             (cren xi (comp_shift sigma (ceval t rho delta)) m) v');
      [lia | apply env_lle_refl | apply seq_refl | | exact E].
    intros s; unfold cren, comp_shift, vren, vshift, ceval, v'; apply rlle_ren.
    exact (eval_lle m (2 * m) t _ _ delta delta ltac:(lia) (env_lle_cat rho m (S (2 * m)) G ltac:(lia))
             (seq_refl _) (dcomp s sigma)).
  - intros s; unfold v'.
    change (req (rd_ren xi (rlift (eval (2 * m) t (cat rho (S (2 * m))) delta (dcomp s sigma))))
                (rlift (rd_ren xi (eval (2 * m) t (cat rho (S (2 * m))) delta (dcomp s sigma))))).
    rewrite rd_ren_lift; apply req_refl.
Qed.

(** * The relation at a universe *)

Lemma univ_rel_clift l t rho delta t' rho' delta' : cereg rho -> cereg rho' ->
  univ_rel (teq l) (ceval t rho delta) (ceval t' rho' delta') ->
  univ_rel (teq (S l)) (ceval (clift t) rho delta) (ceval (clift t') rho' delta').
Proof.
  intros G G' (C & C' & H).
  split; [apply creg_eval, G | split; [apply creg_eval, G' |]]; intros xi sigma.
  destruct (H xi sigma) as [(e & K & K') | (A & d & A' & d' & R & K & K' & D)].
  - left; exists (clift e); split; apply ccne_lift; assumption.
  - right.
    destruct (ccode_lift_r t rho delta G _ _ _ K) as (d1 & K1 & S1).
    destruct (ccode_lift_r t' rho' delta' G' _ _ _ K') as (d1' & K1' & S1').
    exists (ty_lift A), d1, (ty_lift A'), d1', R; split; [exact K1 | split; [exact K1' |]].
    apply (teq_cumu l); [lia |].
    apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ (teq_lift_lr _ _ _ _ _ _ _ _ D ltac:(reg) ltac:(reg)));
      [reg | reg | reg | reg | | exact S1 | | exact S1'];
      apply cenv_cof_ren, cenv_cof_sym, cenv_cof_lift; assumption.
Qed.

Lemma unat_clift l t rho delta : cereg rho -> unat (teq l) (ceval t rho delta) ->
  unat (teq (S l)) (ceval (clift t) rho delta).
Proof.
  intros G (P & N & _); split; [| split].
  - intros sigma A1 d1 K s.
    destruct (ccode_lift_l t rho delta G _ _ _ K) as (A & d & -> & K0 & _).
    destruct (P _ _ _ K0 s) as (A2 & d2 & K2).
    destruct (ccode_lift_r t rho delta G _ _ _ K2) as (d3 & K3 & _); exists (ty_lift A2), d3; exact K3.
  - intros xi sigma s A1 d1 A2 d2 K1 K2.
    destruct (ccode_lift_l t rho delta G _ _ _ K1) as (B1 & e1 & -> & K1' & S1).
    destruct (ccode_lift_l t rho delta G _ _ _ K2) as (B2 & e2 & -> & K2' & S2).
    destruct (N xi sigma s _ _ _ _ K1' K2') as (R & D); exists R.
    apply (teq_cumu l); [lia |].
    apply (teq_cmv _ _ _ _ _ _ _ _ _ _ _ _ (teq_lift_lr _ _ _ _ _ _ _ _ D ltac:(reg) ltac:(reg)));
      [reg | reg | reg | reg | | apply seq_sym, S2
      | | apply dcomp_seq; [apply seq_refl | apply seq_sym, S1]].
    + apply cenv_cof_ren, cenv_cof_sym, cenv_cof_lift, G.
    + apply cenv_cof_ren, cenv_cof_shift, cenv_cof_sym, cenv_cof_lift, G.
  - intros xi sigma s A1 d1 x K Kx.
    destruct (ccode_lift_l t rho delta G _ _ _ K) as (A & d & -> & K0 & _).
    destruct (P _ _ _ K0 s) as (A2 & d2 & K2).
    destruct (ccode_lift_r t rho delta G _ _ _ K2) as (d3 & K3 & _).
    destruct (ccne_ccode _ _ _ _ _ (cmono_eval _ _ _ (cereg_mono _ G)) Kx K3).
Qed.

(** Codes related at [TU l] have lifts related at [TU (S l)]. *)
Theorem urel_clift l t rho delta t' rho' delta' : cereg rho -> cereg rho' ->
  urel l (teq l) (ceval t rho delta) (ceval t' rho' delta') ->
  urel (S l) (teq (S l)) (ceval (clift t) rho delta) (ceval (clift t') rho' delta').
Proof.
  intros G G' (U & B & N & N').
  split; [exact (univ_rel_clift _ _ _ _ _ _ _ G G' U) |].
  split; [| split; [exact (unat_clift _ _ _ _ G N) | exact (unat_clift _ _ _ _ G' N')]].
  intros xi sigma; destruct (B xi sigma) as (x & H & H').
  exists (nflift x); split; [exact (urb_clift _ _ _ _ _ _ _ G H) | exact (urb_clift _ _ _ _ _ _ _ G' H')].
Qed.

(** * The rule *)

(** The rule [E_clift]. *)
Lemma csem_clift phi Gamma l a a' : csem_tm_eq phi Gamma a a' (TU l) ->
  csem_tm_eq phi Gamma (clift a) (clift a') (TU (S l)).
Proof.
  intros H; split; [apply csem_univ, (proj1 (proj1 H)) |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [ty_subst tm_subst].
  apply (proj2 (cper_univ_iff _ _ _ _ _)), urel_clift; [exact G | exact G' |].
  exact (proj1 (cper_univ_iff _ _ _ _ _) (proj2 H _ _ _ _ _ Hs G G' E)).
Qed.

(** * Examples *)

(** The lift of a variable of type [TU 0] has the type [TU 1]. *)
Example csem_clift_var : csem_has_ty [] [TU 0] (clift (var 0)) (TU 1).
Proof.
  assert (HG : csem_ctx [] [TU 0]) by (apply csem_ctx_cons; [exact I | apply csem_univ; exact I]).
  apply (csem_clift _ _ 0), csem_var; [exact HG |].
  exact (in_here [] (TU 0)).
Qed.
