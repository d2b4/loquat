(** The decoding in C4's completeness model: codes related at a
    universe, whose codes persist and are natural in the stage, decode
    to equal types, and so do computations related by [urel], which
    asks it of both sides. Parts (n3d8e1) and (n3d8e2) of C4's Norm
    (docs/plans/c4-norm.md), toward the rule of [TEl] (Typing.v's
    [W_El]).

    Source: Written here. C3 (CartesianCircle) has no universes; the
    proof builds the clauses of [teq_] at [TEl] (NbePer.v): [teq_ne]
    where both sides read a neutral code at the identity stage, and
    [teq_el_l] with [teq_el_r_any] (NbePerUnfold.v) where both read
    codes. [univ_rel] relates the codes read at each stage, but not the
    codes one side reads at two stages, which [teq_el_l] and [teq_ne]
    ask; [unat] (NbePer.v) asks it, under every renaming as [univ_rel] does (the
    decision of 2026-11-01 on the split of (n3d8e)).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeShiftCodes, CartesianUniverses.NbePerUnfold,
    CartesianUniverses.NbePerLeft.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeShiftCodes.
From Loquat.CartesianUniverses Require Import NbePerUnfold NbePerLeft.

(** * Natural codes *)

(** The relation of the decodings [c] reads at [σ] and at [s ∘ σ]. *)
Definition cnat_rel (j : nat) (c : comp) (sigma s : stage) : crel := fun x x' =>
  exists A1 delta1 A2 delta2 R, ccode c sigma A1 delta1 /\ ccode c (dcomp s sigma) A2 delta2 /\
    teq j A2 (ccode_env c (dcomp s sigma)) delta2
      A1 (cenv_shift s (ccode_env c sigma)) (dcomp s delta1) R /\ R x x'.

(** The relation of the decodings [c] and [c'] read at [σ]. *)
Definition ccode_rel (j : nat) (c c' : comp) (sigma : stage) : crel := fun x x' =>
  exists A1 delta1 A1' delta1' R, ccode c sigma A1 delta1 /\ ccode c' sigma A1' delta1' /\
    teq j A1 (ccode_env c sigma) delta1 A1' (ccode_env c' sigma) delta1' R /\ R x x'.

(** A derivation between the decodings of codes read at the identity
    renaming, moved to the decodings' environments. *)
Lemma teq_ren_id j A rho delta A' rho' delta' R : cereg rho -> cereg rho' ->
  teq j A (cenv_ren (fun n => n) rho) delta A' (cenv_ren (fun n => n) rho') delta' R ->
  teq j A rho delta A' rho' delta' R.
Proof.
  intros G G' D.
  apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D (cereg_ren _ _ G) (cereg_ren _ _ G')));
    [exact G | exact G' | apply ceenv_ren_id | apply seq_refl | apply ceenv_ren_id | apply seq_refl].
Qed.

Lemma unat_teq j c : creg c -> unat (teq j) c ->
  forall sigma s A1 delta1 A2 delta2, ccode c sigma A1 delta1 -> ccode c (dcomp s sigma) A2 delta2 ->
  teq j A2 (ccode_env c (dcomp s sigma)) delta2 A1 (cenv_shift s (ccode_env c sigma)) (dcomp s delta1)
    (cnat_rel j c sigma s).
Proof.
  intros C (_ & N & _) sigma s A1 d1 A2 d2 H1 H2.
  destruct (N (fun n => n) sigma s A1 d1 A2 d2 H1 H2) as (R & D).
  apply teq_ren_id in D; [| apply cereg_code, C | apply cereg_shift, cereg_code, C].
  apply (teq_releq _ _ _ _ _ _ _ _ _ D); intros x x'; split.
  - intros (B1 & e1 & B2 & e2 & R' & K1 & K2 & D2 & Hx).
    destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ C) H1 K1) as (<- & S1).
    destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ C) H2 K2) as (<- & S2).
    apply (teq_irrel_lvl j j _ _ _ _ _ _ _ _ _ _ _
             (cenv_mono_code _ _ (creg_mono _ C)) (cenv_mono_shift _ _ (cenv_mono_code _ _ (creg_mono _ C)))
             D2 (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D (cereg_code _ _ C) (cereg_shift _ _ (cereg_code _ _ C)))
                   _ _ _ _ (cereg_code _ _ C) (cereg_shift _ _ (cereg_code _ _ C))
                   (ceenv_refl _) S2 (ceenv_refl _) (dcomp_seq _ _ _ _ (seq_refl _) S1))).
    exact Hx.
  - intros Hx; exists A1, d1, A2, d2, R; repeat split; assumption.
Qed.

(** The decodings that two computations related at a universe read at
    one stage are equal, at the relation [ccode_rel]. *)
Lemma univ_teq j c c' : univ_rel (teq j) c c' ->
  forall sigma A1 delta1 A1' delta1', ccode c sigma A1 delta1 -> ccode c' sigma A1' delta1' ->
  teq j A1 (ccode_env c sigma) delta1 A1' (ccode_env c' sigma) delta1' (ccode_rel j c c' sigma).
Proof.
  intros (C & C' & H) sigma A1 d1 A1' d1' H1 H1'.
  destruct (H (fun n => n) sigma) as [(e & He & _) | (A & d & A' & d' & R & K & K' & D)];
    [destruct (ccne_ccode _ _ _ _ _ (creg_mono _ C) He H1) |].
  apply teq_ren_id in D; [| apply cereg_code, C | apply cereg_code, C'].
  destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ C) K H1) as (<- & S).
  destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ C') K' H1') as (<- & S').
  pose proof (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D (cereg_code _ _ C) (cereg_code _ _ C'))
    _ _ _ _ (cereg_code _ _ C) (cereg_code _ _ C') (ceenv_refl _) S (ceenv_refl _) S') as D1.
  apply (teq_releq _ _ _ _ _ _ _ _ _ D1); intros x x'; split.
  - intros (B1 & e1 & B1' & e1' & R' & K1 & K1' & D2 & Hx).
    destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ C) H1 K1) as (<- & S1).
    apply (teq_irrel_lvl j j _ _ _ _ _ _ _ _ _ _ _
             (cenv_mono_code _ _ (creg_mono _ C)) (cenv_mono_code _ _ (creg_mono _ C')) D2
             (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D1 (cereg_code _ _ C) (cereg_code _ _ C'))
                _ _ _ _ (cereg_code _ _ C) (cereg_code _ _ C') (ceenv_refl _) S1 (ceenv_refl _)
                (seq_refl _))).
    exact Hx.
  - intros Hx; exists A, d1, A', d1', R; repeat split; assumption.
Qed.

(** * The decoding *)

(** Two computations related at the universe [TU j], whose codes
    persist and are natural, decode to equal types at the level [j]:
    by [teq_ne] where they read a neutral code at the identity stage,
    and by [teq_el_l] where they read codes. *)
Theorem teq_decode j t rho delta t' rho' delta' : cereg rho -> cereg rho' ->
  univ_rel (teq j) (ceval t rho delta) (ceval t' rho' delta') ->
  unat (teq j) (ceval t rho delta) -> unat (teq j) (ceval t' rho' delta') ->
  cteq j (TEl t) rho delta (TEl t') rho' delta'.
Proof.
  intros G G' H Nc Nc'.
  pose proof (creg_eval t _ delta G) as C; pose proof (creg_eval t' _ delta' G') as C'.
  set (c := ceval t rho delta) in *; set (c' := ceval t' rho' delta') in *.
  destruct (proj2 (proj2 H) (fun n => n) dvar) as [(e & He & He') | (A & d & A' & d' & R & K & K' & D)].
  - eexists; apply (teq_ne _ _ _ _ _ _ _ _ (ccode_rel j c c') _ (cnat_rel j c) (cnat_rel j c')).
    + exists e, e; split; [exact He | split; [exact He' | reflexivity]].
    + intros sigma; destruct (proj2 (proj2 H) (fun n => n) sigma)
        as [(e1 & H1 & H1') | (A1 & d1 & A1' & d1' & R1 & K1 & K1' & _)].
      * left; exists e1, e1; split; [exact H1 | split; [exact H1' | reflexivity]].
      * right; exists A1, d1, A1', d1'; split; assumption.
    + exact (univ_teq j c c' H).
    + apply releq_refl.
    + exact (cread_persist _ (proj1 Nc)).
    + exact (unat_teq j c C Nc).
    + exact (cread_persist _ (proj1 Nc')).
    + exact (unat_teq j c' C' Nc').
    + intros sigma s A1 d1 x K1 Kx; destruct (proj1 Nc _ _ _ K1 s) as (A2 & d2 & K2).
      destruct (ccne_ccode _ _ _ _ _ (creg_mono _ C) Kx K2).
    + intros sigma s A1 d1 x K1 Kx; destruct (proj1 Nc' _ _ _ K1 s) as (A2 & d2 & K2).
      destruct (ccne_ccode _ _ _ _ _ (creg_mono _ C') Kx K2).
  - destruct (el_of_ne j (uels j) (fun i _ => uels_creg j i) (fun i Hi => proj2 (uels_laws j i Hi))
                c (cnat_rel j c) A d C K (cread_persist _ (proj1 Nc)) (unat_teq j c C Nc)) as (P & N).
    destruct (el_of_ne j (uels j) (fun i _ => uels_creg j i) (fun i Hi => proj2 (uels_laws j i Hi))
                c' (cnat_rel j c') A' d' C' K' (cread_persist _ (proj1 Nc')) (unat_teq j c' C' Nc')) as (P' & N').
    pose proof (univ_teq j c c' H _ _ _ _ _ K K') as D0.
    exists (ccode_rel j c c' dvar).
    apply (teq_el_l _ _ _ _ _ _ _ _ (fun sigma => cnat_rel j c dvar sigma)); [exact P | | exact N |];
      [| intros sigma ? ? x K1 Hx; destruct (proj1 Nc _ _ _ K1 sigma) as (B & b & Hb);
         destruct (ccne_ccode _ _ _ _ _ (creg_mono _ C) (ccne_seq _ _ _ _ C (seq_sym _ _ (dcomp_id_r sigma)) Hx) Hb)].
    intros A1 d1 K1.
    destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ C) K K1) as (<- & S).
    apply (teq_el_r_any _ _ _ _ _ _ _ _ _
             (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D0 (cereg_code _ _ C) (cereg_code _ _ C'))
                _ _ _ _ (cereg_code _ _ C) (cereg_code _ _ C') (ceenv_refl _) S (ceenv_refl _)
                (seq_refl _))
             (cenv_mono_code _ _ (creg_mono _ C)) _ _ _ (fun sigma => cnat_rel j c' dvar sigma));
      [exact P' | | exact N' | intros sigma ? ? x K2 Hx; destruct (proj1 Nc' _ _ _ K2 sigma) as (B & b & Hb);
         destruct (ccne_ccode _ _ _ _ _ (creg_mono _ C') (ccne_seq _ _ _ _ C' (seq_sym _ _ (dcomp_id_r sigma)) Hx) Hb)].
    intros A1' d1' K1'.
    destruct (ccode_unique _ _ _ _ _ _ (creg_mono _ C') K' K1') as (<- & S').
    exact (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D0 (cereg_code _ _ C) (cereg_code _ _ C'))
             _ _ _ _ (cereg_code _ _ C) (cereg_code _ _ C') (ceenv_refl _) S (ceenv_refl _) S').
Qed.

(** Computations related at the universe [TU j] decode to equal types
    at the level [j]. *)
Corollary teq_decode_urel j t rho delta t' rho' delta' : cereg rho -> cereg rho' ->
  urel j (teq j) (ceval t rho delta) (ceval t' rho' delta') ->
  cteq j (TEl t) rho delta (TEl t') rho' delta'.
Proof. intros G G' (H & _ & N & N'); exact (teq_decode _ _ _ _ _ _ _ G G' H N N'). Qed.

(** * Examples *)

(** The code of [bool] reads at every stage a code that decodes to
    [bool], so its codes persist and are natural. *)
Example unat_cbool j l rho delta : unat (teq j) (ceval (cbool l) rho delta).
Proof.
  split; [| split].
  - intros sigma A1 d1 _ s; exists TBool, (dcomp (dcomp s sigma) delta), 1; eexists; reflexivity.
  - intros xi sigma s A1 d1 A2 d2 (n & r & E) (n' & r' & E').
    destruct n, n'; cbn in E, E'; try discriminate.
    injection E as <- _; injection E' as <- _; exists bool_rel; apply teq_bool_any.
  - intros xi sigma s A1 d1 e _ (n & E); destruct n; discriminate.
Qed.

(** Two computations that read only the neutral code [e], at every
    stage, decode to equal types. *)
Example teq_decode_ne j t rho delta t' rho' delta' e : cereg rho -> cereg rho' ->
  (forall m sigma, ceval t rho delta (S m) sigma = RNf e) ->
  (forall m sigma, ceval t' rho' delta' (S m) sigma = RNf e) ->
  cteq j (TEl t) rho delta (TEl t') rho' delta'.
Proof.
  intros G G' E E'.
  assert (N : forall c, creg c -> (forall m sigma, c (S m) sigma = RNf e) ->
            forall sigma A1 d1, ~ ccode c sigma A1 d1)
    by (intros c C Ec sigma A1 d1;
        apply (ccne_ccode _ _ e _ _ (creg_mono _ C)); exists 1; apply Ec).
  assert (U : forall c, creg c -> (forall m sigma, c (S m) sigma = RNf e) -> unat (teq j) c)
    by (intros c C Ec; split; [| split]; intros * K; destruct (N c C Ec _ _ _ K)).
  apply teq_decode; [exact G | exact G' | | apply U, E; apply creg_eval, G | apply U, E'; apply creg_eval, G'].
  split; [apply creg_eval, G | split; [apply creg_eval, G' |]]; intros xi sigma.
  left; exists e; split; exists 1; [apply E | apply E'].
Qed.
