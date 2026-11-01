(** The semantic rules of splits in C4's completeness model (C4's
    Norm, part (n3d8d5b), docs/plans/c4-norm.md): the typing rule of a
    split, its readings where either cofibration is entailed, its η
    rule and its congruence (NbeSemJudg.v states the judgments,
    NbeSemForm.v the rules of absurd and split hypotheses).

    Source: Written here, following C3's NbeSemSplit.v
    (CartesianCircle), its rules named above. C3's file follows C2's
    and C1c's, after Abel, Normalization by Evaluation: Dependent Types
    and Impredicativity, habilitation thesis, LMU München, end of §4.4
    (p. 47), where semantic typing justifies the typing and equality
    rules; the rules are C1b's NbeSemCof.v's. C3's departures stay: a
    split is related by gluing (NbeSplit.v), and the rule of the
    split's reading where its second cofibration is entailed, and its
    congruence, take the branches' equation where both cofibrations
    hold, with the cover and the second branch's typing, as premises.
    Departures: C4's relation at a closure needs no equality of the
    closure with itself, so the case of the second cofibration
    ([csem_split_side]) takes no premise on the type; a relation at the
    right side's closure moves to the left's along the level that
    NbeSemJudg.v's [csem_wf_lr] chooses; and C3's related substitutions
    at a shifted stage are NbeSemDsubst.v's [csem_shift].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.Decision, CartesianInterval.Stability,
    CartesianInterval.Entailment, CartesianUniverses.NbeSplit,
    CartesianUniverses.NbeShiftLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Entailment.
From Loquat.CartesianInterval Require Import Decision InstanceLaws Stability.
From Loquat.CartesianUniverses Require Export NbeSplit.
From Loquat.CartesianUniverses Require Import NbeShiftLaws.
Import ListNotations.

(** * The split's typing *)

(** Where the second cofibration holds, a split is related to its
    second branch at the closure of either side. *)
Lemma csem_split_side phi Gamma A a t b u delta tau rho :
  csem_has_ty (b :: phi) Gamma u A -> csem_tm_eq (b :: a :: phi) Gamma t u A ->
  Instances.sat delta (b :: phi) -> cereg rho -> csub_per Gamma delta tau rho tau rho ->
  cper (ty_subst tau A) rho delta
    (ceval (tsplit a (tm_subst tau t) b (tm_subst tau u)) rho delta) (ceval (tm_subst tau u) rho delta).
Proof.
  intros Hu Htu Hs G E; pose proof (sat_tl _ _ _ Hs) as Hs0.
  pose proof (proj2 Hu _ _ _ _ _ Hs G G E) as P.
  apply cper_split; [exact G | exact G | exact P | |].
  - intros sigma Ha.
    assert (Hs1 : Instances.sat (dcomp sigma delta) (b :: a :: phi)).
    { intros c [<- | [<- | Hc]];
        [exact (Instances.sat_comp _ sigma _ Hs b (or_introl eq_refl)) | exact Ha
                                 | exact (Instances.sat_comp _ sigma _ Hs0 c Hc)]. }
    assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
    pose proof (proj2 Htu _ _ _ _ _ Hs1 Gs Gs
                  (csem_shift _ _ _ _ _ _ _ sigma (proj1 (proj1 Hu)) Hs G G E)) as Q.
    exact (cper_ext _ _ _ _ _ _ _ Gs
      (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G)) (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))
      (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G)) Q).
  - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G P).
Qed.

Theorem csem_split phi Gamma A a t b u :
  entails phi (cor a b) -> csem_wf_ty phi Gamma A ->
  csem_has_ty (a :: phi) Gamma t A -> csem_has_ty (b :: phi) Gamma u A ->
  csem_tm_eq (b :: a :: phi) Gamma t u A ->
  csem_has_ty phi Gamma (tsplit a t b u) A.
Proof.
  intros Hab HA Ht Hu Htu; split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  cbn [tm_subst].
  destruct (split_stage _ _ _ _ Hs Hab) as [[Ea Hs1] | [_ Hs1]].
  - pose proof (decide_sound _ _ Ea) as Ha.
    exact (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
      (ccof_sym _ _ (ccof_split_l _ _ b (tm_subst tau u) _ _ G Ha))
      (ccof_sym _ _ (ccof_split_l _ _ b (tm_subst tau' u) _ _ G' Ha))
      (proj2 Ht _ _ _ _ _ Hs1 G G' E)).
  - pose proof (csem_ctx_csctx _ _ _ (proj1 HA) Hs) as C.
    pose proof (csem_split_side _ _ _ _ _ _ _ _ _ _ Hu Htu Hs1 G
      (csub_per_refl_l _ _ _ _ _ _ C G G' E)) as L.
    pose proof (csem_split_side _ _ _ _ _ _ _ _ _ _ Hu Htu Hs1 G'
      (csub_per_refl_r _ _ _ _ _ _ C G G' E)) as R.
    destruct (csem_wf_lr _ _ _ _ _ _ _ _ HA Hs G G' E) as (l & T).
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G' G T)) in R.
    exact (cper_trans _ _ _ _ _ _ G L (cper_trans _ _ _ _ _ _ G
      (proj2 Hu _ _ _ _ _ Hs1 G G' E) (cper_sym _ _ _ _ _ G R))).
Qed.

(** * The reading where the first cofibration is entailed, and η *)

Theorem csem_split_l phi Gamma A a t b u :
  csem_has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
  csem_tm_eq phi Gamma (tsplit a t b u) t A.
Proof.
  intros (HA & H) Ha; split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  pose proof (H _ _ _ _ _ Hs G G' E) as P; cbn [tm_subst] in P |- *.
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
    (ccof_split_l _ _ _ _ _ _ G' (Instances.sat_entails _ _ _ Hs Ha)) P).
Qed.

Theorem csem_split_eta phi Gamma A a t b :
  csem_has_ty phi Gamma t A ->
  csem_tm_eq phi Gamma t (tsplit a t b t) A.
Proof.
  intros (HA & H); split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  cbn [tm_subst].
  pose proof (csub_per_refl_r _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 HA) Hs) G G' E) as Er.
  pose proof (H _ _ _ _ _ Hs G' G' Er) as Q.
  assert (R : cper (ty_subst tau' A) rho' delta
    (ceval (tsplit a (tm_subst tau' t) b (tm_subst tau' t)) rho' delta)
    (ceval (tm_subst tau' t) rho' delta)).
  { apply cper_split; [exact G' | exact G' | exact Q | |];
      intros sigma _; exact (cper_shift _ _ _ _ _ sigma G' Q). }
  destruct (csem_wf_lr _ _ _ _ _ _ _ _ HA Hs G G' E) as (l & T).
  apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G' G T)) in R.
  exact (cper_trans _ _ _ _ _ _ G (H _ _ _ _ _ Hs G G' E) (cper_sym _ _ _ _ _ G R)).
Qed.

(** * The reading where the second cofibration is entailed, and congruence *)

(** These rules read the branches where both cofibrations hold, so
    they take the premises of the split's typing rule that say how the
    branches agree there, as C1b's take [split_coh]. *)
Theorem csem_split_r phi Gamma A a t b u :
  csem_has_ty phi Gamma (tsplit a t b u) A -> csem_has_ty (b :: phi) Gamma u A ->
  csem_tm_eq (b :: a :: phi) Gamma t u A -> entails phi b ->
  csem_tm_eq phi Gamma (tsplit a t b u) u A.
Proof.
  intros (HA & _) Hu Htu Hb; split; [exact HA |]; intros delta tau rho tau' rho' Hs G G' E.
  cbn [tm_subst].
  pose proof (Instances.sat_cons _ _ _ Hs (Instances.sat_entails _ _ _ Hs Hb)) as Hs1.
  pose proof (csem_split_side _ _ _ _ _ _ _ _ _ _ Hu Htu Hs1 G
    (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 HA) Hs) G G' E)) as L.
  exact (cper_trans _ _ _ _ _ _ G L (proj2 Hu _ _ _ _ _ Hs1 G G' E)).
Qed.

Theorem csem_split_cong phi Gamma A a a' t t' b b' u u' :
  csem_has_ty phi Gamma (tsplit a t b u) A -> entails phi (cor a b) ->
  csem_has_ty (b :: phi) Gamma u A -> csem_tm_eq (b :: a :: phi) Gamma t u A ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  entails (b :: phi) b' -> entails (b' :: phi) b ->
  csem_tm_eq (a :: phi) Gamma t t' A -> csem_tm_eq (b :: phi) Gamma u u' A ->
  csem_tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A.
Proof.
  intros (HA & _) Hab Hu Htu Ha Ha' Hb Hb' Htt Huu; split; [exact HA |].
  intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst].
  destruct (split_stage _ _ _ _ Hs Hab) as [[Ea Hs1] | [_ Hs1]].
  - (* [a] holds at the stage, and so does [a']. *)
    exact (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
      (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ G (decide_sound _ _ Ea)))
      (ccof_sym _ _ (ccof_split_l _ _ _ _ _ _ G' (Instances.sat_entails _ _ _ Hs1 Ha)))
      (proj2 Htt _ _ _ _ _ Hs1 G G' E)).
  - (* [b] holds, and so does [b']: each split is related to its second branch. *)
    pose proof (Instances.sat_cons _ _ _ Hs (Instances.sat_entails _ _ _ Hs1 Hb)) as Hs1'.
    pose proof (csem_tm_le _ _ _ _ _ _ (cof_le_swap _ _ _ Hb')
      (csem_tm_trans _ _ _ _ _ _ (csem_tm_sym _ _ _ _ _ Huu) Huu)) as Hu'.
    assert (Hle : cof_le (b' :: a' :: phi) (b :: a :: phi)).
    { intros c [<- | [<- | Hc]].
      - apply (entails_weaken _ _ Hb'); intros x [<- | Hx]; [left | right; right]; auto.
      - apply (entails_weaken _ _ Ha'); intros x [<- | Hx]; [right; left | right; right]; auto.
      - apply Entailment.E_hyp; right; right; exact Hc. }
    pose proof (csem_tm_le _ _ _ _ _ _ Hle (csem_tm_trans _ _ _ _ _ _
      (csem_tm_trans _ _ _ _ _ _ (csem_tm_le _ _ _ _ _ _ (cof_le_tl _ _) (csem_tm_sym _ _ _ _ _ Htt)) Htu)
      (csem_tm_le _ _ _ _ _ _ (cof_le_mid _ _ _) Huu))) as Htu'.
    pose proof (csem_ctx_csctx _ _ _ (proj1 HA) Hs) as C.
    pose proof (csem_split_side _ _ _ _ _ _ _ _ _ _ Hu Htu Hs1 G
      (csub_per_refl_l _ _ _ _ _ _ C G G' E)) as L.
    pose proof (csem_split_side _ _ _ _ _ _ _ _ _ _ Hu' Htu' Hs1' G'
      (csub_per_refl_r _ _ _ _ _ _ C G G' E)) as R.
    destruct (csem_wf_lr _ _ _ _ _ _ _ _ HA Hs G G' E) as (l & T).
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G' G T)) in R.
    exact (cper_trans _ _ _ _ _ _ G L (cper_trans _ _ _ _ _ _ G
      (proj2 Huu _ _ _ _ _ Hs1 G G' E) (cper_sym _ _ _ _ _ G R))).
Qed.

(** * Examples *)

(** A split by [⊤] and [⊥] of [true] and itself is a boolean. *)
Example csem_split_true : csem_has_ty nil nil (tsplit ctop ttrue cbot ttrue) TBool.
Proof.
  apply csem_split; [apply decide_sound; reflexivity | apply csem_bool, csem_ctx_nil
    | apply csem_true | apply csem_true | apply csem_true]; exact I.
Qed.
