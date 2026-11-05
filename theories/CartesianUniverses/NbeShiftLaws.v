(** Toward the laws of C4's completeness model under stages (NbePer.v):
    readings at pointwise equal stages, evaluation, ungluing,
    projections, path application and environments under a stage, and
    the relations at [bool], the circle and the universes, which hold
    of the shifts of related computations. Part (n3d5c1) of C4's Norm
    (docs/plans/c4-norm.md).
    Part (n3d8e2) adds [unat] under stages ([unat_shift]), with the
    codes read at pointwise equal stages ([ccode_stage_seq]), and part
    (n3d8g7c5b2b2a) the Kan clause of NbeKanClause.v ([ukan_shift]),
    and part (n3d8h1b) the clause at the decodings ([ukel_shift]).

    Source: Written here, following C3's NbePerShift.v
    (CartesianCircle), whose [cper_shift] proves these cases of C3's
    [cper] and uses its laws of evaluation under stages. Departures:
    C4's relation at a universe reads the shifted computation at the
    composite stage, so it holds of shifts whatever the equality of the
    decodings; and the identity renaming of environments, which the
    clause at Σ meets at the stage alone, is stated here.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbePerLaws, CartesianUniverses.EvalStage,
    CartesianUniverses.EvalStageExt, CartesianUniverses.ReadingLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Import EvalStage EvalStageExt ReadingLaws.
From Loquat.CartesianUniverses Require Export NbePerLaws.
Import ListNotations.

(** * Readings at pointwise equal stages *)

Lemma cnf_seq c sigma sigma' t : creg c -> seq sigma sigma' -> cnf c sigma t -> cnf c sigma' t.
Proof.
  intros (_ & H) Hs (m & E); exists m; intros m' Hm.
  rewrite <- (rnfo_rrel _ _ (H m' _ _ Hs)); apply E, Hm.
Qed.

(** * Computations under a stage *)

Lemma comp_eq_shift_eval tau t rho delta : cereg rho ->
  comp_eq (comp_shift tau (ceval t rho delta)) (ceval t (cenv_shift tau rho) (dcomp tau delta)).
Proof.
  intros H m sigma; apply rrel_req.
  exact (eval_nat m t (cat rho m) delta tau (fun k => proj2 (H k) m) sigma sigma (seq_refl sigma)).
Qed.

Lemma comp_eq_shift_unglue tau a rho delta wf c : creg wf -> creg c ->
  comp_eq (comp_shift tau (cunglue a rho delta wf c))
    (cunglue a (cenv_shift tau rho) (dcomp tau delta) (comp_shift tau wf) (comp_shift tau c)).
Proof.
  intros (_ & Hw) (_ & Hc) [| m] sigma; [apply req_refl |].
  unfold comp_shift, cunglue, vshift at 1; cbn [vunglue_at].
  rewrite <- (csubst_seq _ _ a (dcomp_assoc sigma tau delta)).
  destruct (decide [] (csubst (dcomp (dcomp sigma tau) delta) a)); apply rrel_req.
  - destruct (eval_vrel m) as (_ & _ & _ & Hap & _ & _ & _ & _ & Hfs & _).
    apply Hap; [apply Hfs, Hw, seq_refl |].
    intros s s' Hs; unfold vshift; apply Hc, seq_dcomp_assoc; [exact Hs | apply seq_refl].
  - destruct (eval_vrel m) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hug & _).
    apply Hug, Hc, seq_refl.
Qed.

Lemma comp_eq_shift_fst tau c : comp_eq (comp_shift tau (cfst c)) (cfst (comp_shift tau c)).
Proof. intros m sigma; apply req_refl. Qed.

Lemma comp_eq_shift_papp tau c r :
  comp_eq (comp_shift tau (cpapp c r)) (cpapp (comp_shift tau c) (dsubst tau r)).
Proof. intros m sigma; unfold comp_shift, cpapp, vshift; rewrite dsubst_comp; apply req_refl. Qed.

(** * Environments under a stage *)

Lemma ceenv_shift_ccons tau x rho :
  ceenv (cenv_shift tau (ccons x rho)) (ccons (comp_shift tau x) (cenv_shift tau rho)).
Proof. intros [| k]; apply comp_eq_refl. Qed.

Lemma ceenv_ren_id rho : ceenv (cenv_ren (fun n => n) rho) rho.
Proof. intros k m sigma; apply rd_ren_id. Qed.

Lemma ceenv_trans r1 r2 r3 : ceenv r1 r2 -> ceenv r2 r3 -> ceenv r1 r3.
Proof. intros E E' k; exact (comp_eq_trans _ _ _ (E k) (E' k)). Qed.

(** A regular computation reads the same code at pointwise equal
    stages. *)
Lemma ccode_stage_seq c sigma sigma' A d : creg c -> seq sigma sigma' -> ccode c sigma A d ->
  exists d', ccode c sigma' A d' /\ seq d d'.
Proof.
  intros (_ & H) S (m & r & E); pose proof (H m _ _ S) as Q; rewrite E in Q.
  destruct (c m sigma') as [| | | | | | | A' r' d' |] eqn:E'; try contradiction.
  destruct Q as (<- & Sd & _); exists d'; split; [exists m, r'; exact E' | exact Sd].
Qed.

(** A regular computation reads the same neutral code at pointwise
    equal stages. *)
Lemma ccne_seq c sigma sigma' e : creg c -> seq sigma sigma' -> ccne c sigma e -> ccne c sigma' e.
Proof.
  intros (_ & H) S (m & E); exists m; pose proof (H m _ _ S) as Q; rewrite E in Q.
  destruct (c m sigma'); try contradiction; simpl in Q; subst; try reflexivity; tauto.
Qed.

Lemma cread_seq c sigma sigma' : creg c -> seq sigma sigma' -> cread c sigma -> cread c sigma'.
Proof.
  intros C S [(B & b & Hb) | (x & Hx)]; [left | right; exists x; exact (ccne_seq _ _ _ _ C S Hx)].
  destruct (ccode_stage_seq _ _ _ _ _ C S Hb) as (b' & Hb' & _); exists B, b'; exact Hb'.
Qed.

Lemma ceenv_code_seq c sigma sigma' : creg c -> seq sigma sigma' ->
  ceenv (ccode_env c sigma) (ccode_env c sigma').
Proof. intros (_ & H) S k m s; apply rrel_req, rd_cenv_rrel; [apply H, S | apply seq_refl]. Qed.

(** * The relations at [bool], the circle and the universes *)

Lemma bool_rel_shift tau c c' : bool_rel c c' -> bool_rel (comp_shift tau c) (comp_shift tau c').
Proof.
  intros (Cc & Cc' & (Nc & Sc) & (Nc' & Sc') & H).
  assert (S : forall d, creg d -> cstable d -> cstable (comp_shift tau d)).
  { intros d Cd Sd sigma s t Ht E; apply (cnf_seq d (dcomp s (dcomp sigma tau)));
      [exact Cd | apply seq_dcomp_assoc; apply seq_refl | exact (Sd _ s t Ht E)]. }
  split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' |]].
  split; [split; [intros m sigma; apply Nc | apply S; assumption] |].
  split; [split; [intros m sigma; apply Nc' | apply S; assumption] |].
  intros sigma; exact (H (dcomp sigma tau)).
Qed.

Lemma s1_rel_shift tau c c' : s1_rel c c' -> s1_rel (comp_shift tau c) (comp_shift tau c').
Proof.
  intros (Cc & Cc' & H); split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' |]].
  intros sigma; apply (s1per_ext _ _ (H (dcomp sigma tau)));
    apply comp_eq_sym, comp_eq_shift_comp; assumption.
Qed.

Lemma univ_rel_shift E tau c c' : univ_rel E c c' -> univ_rel E (comp_shift tau c) (comp_shift tau c').
Proof.
  intros (Cc & Cc' & H); split; [apply creg_shift, Cc | split; [apply creg_shift, Cc' |]].
  intros xi sigma; exact (H xi (dcomp sigma tau)).
Qed.

Lemma urb_rel_shift j tau c c' : creg c -> creg c' ->
  urb_rel j c c' -> urb_rel j (comp_shift tau c) (comp_shift tau c').
Proof.
  intros Cc Cc' B xi sigma; destruct (B xi (dcomp sigma tau)) as (t & Ht & Ht'); exists t; split.
  - refine (urb_eq _ _ _ _ (cmono_at xi sigma _ (creg_shift tau _ Cc)) _ Ht).
    apply comp_eq_ren, comp_eq_sym, comp_eq_shift_comp, Cc.
  - refine (urb_eq _ _ _ _ (cmono_at xi sigma _ (creg_shift tau _ Cc')) _ Ht').
    apply comp_eq_ren, comp_eq_sym, comp_eq_shift_comp, Cc'.
Qed.

(** The codes of a shifted computation are those it reads at the
    composite stages, which persist and are natural there. *)
Lemma unat_shift l tau c : creg c -> unat (teq l) c -> unat (teq l) (comp_shift tau c).
Proof.
  intros C (P & N & Q); split; [| split].
  - intros sigma A1 d1 K s; exact (cread_seq _ _ _ C (seq_sym _ _ (dcomp_assoc s sigma tau)) (P _ _ _ K s)).
  - intros xi sigma s A1 d1 A2 d2 K1 K2.
    destruct (ccode_stage_seq _ _ _ _ _ C (dcomp_assoc s sigma tau) K2) as (d3 & K3 & S).
    destruct (N xi _ _ _ _ _ _ K1 K3) as (R & D); exists R.
    apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D ltac:(apply cereg_ren, cereg_code, C)
                    ltac:(apply cereg_ren, cereg_shift, cereg_code, C)));
      [apply cereg_ren, cereg_code, creg_shift, C | apply cereg_ren, cereg_shift, cereg_code, creg_shift, C
      | exact (ceenv_ren _ _ _ (ceenv_code_seq c _ _ C (seq_sym _ _ (dcomp_assoc _ _ _))))
      | apply seq_sym, S | apply ceenv_refl | apply seq_refl].
  - intros xi sigma s A1 d1 e K1 Ke.
    destruct (Q xi _ _ _ _ _ K1 (ccne_seq _ _ _ _ C (dcomp_assoc s sigma tau) Ke)) as (R & D); exists R.
    apply (proj1 (teq_ext_lvl _ _ _ _ _ _ _ _ D
                    (fun _ => creg_ren _ _ (creg_shift _ _ C)) ltac:(apply cereg_ren, cereg_shift, cereg_code, C)));
      [exact (fun _ => creg_ren _ _ (creg_shift _ _ (creg_shift _ _ C)))
      | apply cereg_ren, cereg_shift, cereg_code, creg_shift, C
      | | apply seq_refl | apply ceenv_refl | apply seq_refl].
    intros k; apply comp_eq_ren; eapply comp_eq_trans;
      [apply comp_eq_shift_seq; [exact C | apply seq_sym, dcomp_assoc] | apply comp_eq_sym, comp_eq_shift_comp, C].
Qed.

(** The Kan clause of a computation holds at its shift, whose renamings
    at every later stage are its own at the composite stage. *)
Lemma ukan_shift E tau c : creg c -> ukan E c -> ukan E (comp_shift tau c).
Proof.
  intros C K xi s t rho delta G H; apply (K xi (dcomp s tau) t rho delta G).
  refine (csame_trans _ _ _ H (csame_eq _ _ _)).
  apply comp_eq_ren, comp_eq_shift_comp, C.
Qed.

Lemma ukel_shift E tau c : creg c -> ukel E c -> ukel E (comp_shift tau c).
Proof.
  intros C K xi s; apply (ucl_ext _ _ _ (creg_ren _ _ (creg_shift _ _ C))
    (creg_ren _ _ (creg_shift _ _ (creg_shift _ _ C)))
    (comp_eq_ren _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ C))) (K xi (dcomp s tau))).
Qed.

(** The relations at the universes hold of the shifts of related
    computations, at every level. *)
Corollary uels_shift l j tau c c' : uels l j c c' -> uels l j (comp_shift tau c) (comp_shift tau c').
Proof.
  intros H; destruct (Nat.lt_ge_cases j l) as [Hj | Hj]; [| destruct (uels_ge _ _ _ _ Hj H)].
  apply (uels_lt _ _ Hj) in H; destruct H as (H & B & Nc & Nc' & K); apply (uels_lt _ _ Hj); split;
    [apply univ_rel_shift, H | split; [apply urb_rel_shift; [apply (proj1 H) | apply (proj1 (proj2 H)) | exact B] |]].
  split; [| split; [| intros S; split; apply ukan_shift; first [exact (proj1 H) | exact (proj1 (proj2 H))
                                                          | exact (proj1 (K S)) | exact (proj2 (K S))]]];
    apply unat_shift; first [exact (proj1 H) | exact (proj1 (proj2 H)) | assumption].
Qed.

(** * Examples *)

(** The relation at [bool] holds of related computations shifted by
    two stages in turn. *)
Example bool_rel_shift_twice sigma tau c c' :
  bool_rel c c' -> bool_rel (comp_shift sigma (comp_shift tau c)) (comp_shift sigma (comp_shift tau c')).
Proof. intros H; apply bool_rel_shift, bool_rel_shift, H. Qed.
