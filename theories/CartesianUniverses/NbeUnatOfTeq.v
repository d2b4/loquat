(** The naturality of the codes a decoding reads, from its equality in C4's completeness model
    (NbePer.v): where [TEl u] under [ρ] and [δ] is equal to some closure at every renaming and
    stage of [ρ], the code [u] reads is natural in [unat]'s sense ([unat_of_teq]). At a stage [σ]
    where it reads a code, the decoding under the renamed shift of [ρ] reads that code at the
    identity stage, so the coherence premises of [teq_el_l] there (NbeElPoints.v's
    [teq_el_l_coh]) relate the code's decodings at [σ] and at [s ∘ σ] under the renaming, and the
    decoding to the code's decoding where it turns neutral; [unat] asks exactly these, with the
    persistence of the readings and the codes' heads. Part (n4e7e6a) of C4's Norm
    (docs/plans/c4-norm.md), for the codes the decoding lines of the Kan predicate's induction
    read (GluingKanMotiveLeaves.v).

    Source: Written here, following C4's NbeElAbsRen.v, whose [teq_el_ren_point] goes the other
    way, from [unat] to the derivations under a renaming. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianUniverses Require Import NbeElAbsRen NbeKanGlueAny NbeRenLaws NbeRegularRead NbeCofLevels
  NbeSigmaRen.

(** * Stages and environments *)

(** A stage composed with pointwise equal stages. *)
Lemma seq_dcomp_r s a b : seq a b -> seq (dcomp s a) (dcomp s b).
Proof. intros S n; unfold dcomp; rewrite S; reflexivity. Qed.

(** A shift and a renaming of an environment commute. *)
Lemma ceenv_shift_ren s xi R : ceenv (cenv_shift s (cenv_ren xi R)) (cenv_ren xi (cenv_shift s R)).
Proof. intros k; unfold cenv_shift, cenv_ren; rewrite cren_shift_comm; apply comp_eq_refl. Qed.

(** * A decoding under the renamed shifts of its environment *)

Section Decoding.

Variables (l : nat) (u : tm) (rho : cenv) (delta : stage).
Hypothesis (G : cereg rho).

(** The code, and the decoding's environment and code under a renaming [ξ] and a stage [σ]. *)
Let c := ceval u rho delta.
Let E xi sigma := cenv_ren xi (cenv_shift sigma rho).
Let cE xi sigma := ceval u (E xi sigma) (dcomp sigma delta).

(** The code under the renamed shift is the renamed shift of the code. *)
Lemma el_eval_eq xi sigma : comp_eq (cren xi (comp_shift sigma c)) (cE xi sigma).
Proof.
  exact (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_eval sigma u rho delta G)) (comp_eq_ren_eval xi u _ _)).
Qed.

(** The code read at [s ∘ σ] is the one read under the renamed shift at [s], and back. *)
Lemma el_code_at xi sigma s A d : ccode c (dcomp s sigma) A d -> exists d', ccode (cE xi sigma) s A d' /\ seq d d'.
Proof.
  intros K; destruct (ccode_shift_r u rho delta sigma s A d G K) as (e1 & K1 & S1).
  destruct (ccode_ext _ _ _ _ _ (comp_eq_ren_eval xi u _ _) (proj2 (ccode_ren xi _ s A e1) K1)) as (e2 & K2 & S2).
  exists e2; exact (conj K2 (seq_trans _ _ _ S1 S2)).
Qed.

Lemma el_code_at_r xi sigma s A d : ccode (cE xi sigma) s A d -> exists d', ccode c (dcomp s sigma) A d' /\ seq d d'.
Proof.
  intros K.
  destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ (comp_eq_ren_eval xi u _ _)) K) as (e1 & K1 & S1).
  destruct (ccode_shift u rho delta sigma s A e1 G (proj1 (ccode_ren xi _ s A e1) K1)) as (e2 & K2 & S2).
  exists e2; exact (conj K2 (seq_trans _ _ _ S1 S2)).
Qed.

(** So is a neutral code, up to its renaming. *)
Lemma el_ne_at xi sigma s e : ccne c (dcomp s sigma) e -> exists e', ccne (cE xi sigma) s e'.
Proof.
  intros K; exists (tm_ren xi e).
  exact (ccne_ext _ _ _ _ (comp_eq_ren_eval xi u _ _) (ccne_ren xi _ s e (proj2 (ccne_shift u rho delta sigma s e G) K))).
Qed.

Lemma el_ne_at_r xi sigma s e : ccne (cE xi sigma) s e -> exists e', ccne c (dcomp s sigma) e'.
Proof.
  intros K; destruct (ccne_ren_inv xi _ s e (ccne_ext _ _ _ _ (comp_eq_sym _ _ (comp_eq_ren_eval xi u _ _)) K))
    as (e0 & K0 & _).
  exists e0; exact (proj1 (ccne_shift u rho delta sigma s e0 G) K0).
Qed.

(** The environments of the codes read so. *)
Lemma el_env_at xi sigma s : ceenv (ccode_env (cE xi sigma) s) (cenv_ren xi (ccode_env c (dcomp s sigma))).
Proof.
  refine (ceenv_trans _ _ _ (ceenv_code _ _ s (comp_eq_sym _ _ (comp_eq_ren_eval xi u _ _))) _).
  refine (ceenv_trans _ _ _ (ceenv_code_ren xi _ s) _).
  exact (ceenv_ren xi _ _ (ceenv_sym _ _ (ceenv_code_shift u rho delta sigma s G))).
Qed.

Lemma el_env_shift xi sigma s : ceenv (cenv_shift s (ccode_env (cE xi sigma) dvar))
  (cenv_ren xi (cenv_shift s (ccode_env c sigma))).
Proof.
  refine (ceenv_trans _ _ _ (ceenv_shift s _ _ (el_env_at xi sigma dvar)) _).
  refine (ceenv_trans _ _ _ (ceenv_shift_ren s xi _) _).
  exact (ceenv_ren xi _ _ (ceenv_shift s _ _ (ceenv_code_seq c _ _ (creg_eval _ _ _ G) (dcomp_id_l sigma)))).
Qed.

(** The code read at [σ] is the one read under the renamed shift at the identity stage. *)
Lemma el_code_id xi sigma A1 d1 : ccode c sigma A1 d1 -> exists d1', ccode (cE xi sigma) dvar A1 d1' /\ seq d1 d1'.
Proof.
  intros K.
  destruct (ccode_stage_seq c sigma (dcomp dvar sigma) A1 d1 (creg_eval _ _ _ G) (seq_sym _ _ (dcomp_id_l sigma)) K)
    as (d0 & K0 & S0).
  destruct (el_code_at xi sigma dvar A1 d0 K0) as (d1' & K1 & S1).
  exists d1'; exact (conj K1 (seq_trans _ _ _ S0 S1)).
Qed.

(** * The naturality *)

(** A decoding equal to some closure at every renaming and stage of its environment reads natural
    codes. *)
Theorem unat_of_teq :
  (forall xi sigma, exists Y rY dY R, cereg rY /\ teq l (TEl u) (E xi sigma) (dcomp sigma delta) Y rY dY R) ->
  unat (teq l) c.
Proof.
  intros HY.
  assert (Gc : creg c) by exact (creg_eval _ _ _ G).
  assert (GE : forall xi sigma, cereg (E xi sigma)) by (intros; unfold E; reg).
  assert (Coh : forall xi sigma A1 d1, ccode c sigma A1 d1 -> exists d1', seq d1 d1' /\
    ccode (cE xi sigma) dvar A1 d1' /\ ccodes (cE xi sigma) /\ cheads (cE xi sigma) /\
    (forall s A2 d2, ccode (cE xi sigma) s A2 d2 -> exists R', teq l A2 (ccode_env (cE xi sigma) s) d2
       A1 (cenv_shift s (ccode_env (cE xi sigma) dvar)) (dcomp s d1') R') /\
    (forall s e, ccne (cE xi sigma) s e -> exists R', teq l (TEl u) (cenv_shift s (E xi sigma))
       (dcomp s (dcomp sigma delta)) A1 (cenv_shift s (ccode_env (cE xi sigma) dvar)) (dcomp s d1') R')).
  { intros xi sigma A1 d1 K.
    destruct (el_code_id xi sigma A1 d1 K) as (d1' & K1 & S1).
    destruct (HY xi sigma) as (Y & rY & dY & R & GY & D).
    destruct (teq_el_l_coh l (uels l) _ _ _ _ _ _ _ _ _ (cereg_mono _ (GE xi sigma)) K1 D) as (CC & N2 & N3).
    exists d1'; split; [exact S1 | split; [exact K1 | split; [exact CC | split; [| split; [exact N2 | exact N3]]]]].
    exact (teq_el_cheads _ _ _ _ _ _ _ _ _ _ D K1). }
  split; [| split; [| split]].
  - intros sigma A1 d1 K s.
    destruct (Coh (fun n => n) sigma A1 d1 K) as (_ & _ & _ & (_ & CR) & _).
    destruct (CR s) as [(A2 & d2 & K2) | (e & K2)].
    + left; destruct (el_code_at_r _ _ _ _ _ K2) as (d3 & K3 & _); exists A2, d3; exact K3.
    + right; exact (el_ne_at_r _ _ _ _ K2).
  - intros xi sigma s A1 d1 A2 d2 K1 K2.
    destruct (Coh xi sigma A1 d1 K1) as (d1' & S1 & _ & _ & _ & N2 & _).
    destruct (el_code_at xi sigma s A2 d2 K2) as (d2' & K2' & S2).
    destruct (N2 s A2 d2' K2') as (R' & D').
    exists R'; apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D' ltac:(reg) ltac:(reg)));
      [reg | reg | exact (el_env_at xi sigma s) | exact (seq_sym _ _ S2) | exact (el_env_shift xi sigma s)
      | exact (seq_dcomp_r _ _ _ (seq_sym _ _ S1))].
  - intros xi sigma s A1 d1 e K1 Ke.
    destruct (Coh xi sigma A1 d1 K1) as (d1' & S1 & _ & _ & _ & _ & N3).
    destruct (el_ne_at xi sigma s e Ke) as (e' & Ke').
    destruct (N3 s e' Ke') as (R' & D').
    assert (D2 : teq l (TEl u) (cenv_shift s (E xi sigma)) (dcomp s (dcomp sigma delta))
                   A1 (cenv_ren xi (cenv_shift s (ccode_env c sigma))) (dcomp s d1) R').
    { apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D' ltac:(reg) ltac:(reg)));
        [reg | reg | apply ceenv_refl | apply seq_refl | exact (el_env_shift xi sigma s)
        | exact (seq_dcomp_r _ _ _ (seq_sym _ _ S1))]. }
    assert (GF : cereg (fun _ : nat => cren xi (comp_shift (dcomp s sigma) c)))
      by exact (fun _ => creg_ren _ _ (creg_shift _ _ Gc)).
    exists R'.
    refine (teq_el_cof l (uels l) (fun i _ => uels_creg l i) (fun i Hi => proj2 (uels_laws l i Hi))
      (fun i Hi => uels_cof l i Hi) _ _ _ _ _ _ _ D2 ltac:(reg) ltac:(reg) (var 0) _ dvar GF _).
    refine (ccof_trans _ _ _ (ccof_var 0 _ dvar GF) (ccof_comp_eq _ _ _)).
    exact (comp_eq_trans _ _ _ (el_eval_eq xi (dcomp s sigma))
      (comp_eq_eval u _ _ _ _ (ceenv_ren_shift xi s sigma rho G) (dcomp_assoc s sigma delta))).
  - intros sigma A1 d1 K.
    destruct (Coh (fun n => n) sigma A1 d1 K) as (d1' & S1 & K1 & _ & CH & _).
    exact (chead_seq _ _ _ (seq_sym _ _ S1) (CH dvar A1 d1' K1)).
Qed.

End Decoding.
