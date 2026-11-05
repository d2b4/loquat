(** Lowering the level of the derivations from a closure in C4's
    completeness model (C4's Norm, part (n3d8h2c1b1),
    docs/plans/c4-norm.md): every derivation from a closure at a level
    [l] is one at [j] ([lowr]) where the closure is equal to itself at
    [j]; at Π, Σ and path types, where their parts' derivations are,
    under every renaming and shift ([klowr]). NbeEquivLower.v takes the
    types of equivalences by them.

    Source: Written here. The lowering at Π, Σ and path types inverts a
    derivation of the closure from itself and lowers its premises by
    NbePerLower.v's [teq_lower]; the layer under every renaming and
    shift follows NbeAbsKripke.v's [kmov]. C3 (CartesianCircle) has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeAbsKripke, CartesianUniverses.NbePerLower,
    CartesianUniverses.NbePerSelf, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeGlueCodes.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeAbsKripke.
From Loquat.CartesianUniverses Require Import NbePerLower NbePerSelf NbeSubstWk NbeGlueCodes.

(** * Lowering a closure's derivations *)

(** [lowr l j X F d]: every derivation from [X] under [F] at [l] is one
    at [j]. *)
Definition lowr (l j : nat) (X : ty) (F : cenv) (d : stage) : Prop :=
  forall Y rY dY R, cereg rY -> teq l X F d Y rY dY R -> teq j X F d Y rY dY R.

Lemma lowr_self l j X F d : cereg F -> tself j X F d -> lowr l j X F d.
Proof. intros GF K Y rY dY R GY D; exact (teq_lower l j _ _ _ _ _ _ _ D GF GY (or_introl K)). Qed.

(** Along a move to another closure at [l] and one back at [j]. *)
Lemma lowr_amov l j X F dX B G d :
  amov l B G d X F dX -> amov j X F dX B G d -> lowr l j B G d -> lowr l j X F dX.
Proof. intros H1 H2 K Y rY dY R GY D; exact (H2 _ _ _ _ GY (K _ _ _ _ GY (H1 _ _ _ _ GY D))). Qed.

Lemma amov_id l X F d : amov l X F d X F d.
Proof. intros Y rY dY R _ D; exact D. Qed.

Lemma lowr_ext l j X F d F1 d1 : cereg F -> cereg F1 -> ceenv F F1 -> seq d d1 ->
  lowr l j X F d -> lowr l j X F1 d1.
Proof.
  intros GF GF1 C S; apply lowr_amov.
  - exact (amov_ext l _ _ _ _ _ _ _ _ _ _ GF1 GF GF1 GF1 (ceenv_sym _ _ C) (seq_sym _ _ S) (ceenv_refl _)
             (seq_refl _) (amov_id l X F1 d1)).
  - exact (amov_ext j _ _ _ _ _ _ _ _ _ _ GF GF1 GF GF C S (ceenv_refl _) (seq_refl _) (amov_id j X F d)).
Qed.

Lemma lowr_ren l j X F d xi : cereg F ->
  lowr l j X (fun k => F (xi k)) d -> lowr l j (ty_ren xi X) F d.
Proof.
  intros GF; assert (GF' : cereg (fun k => F (xi k))) by (intros k; apply GF).
  apply lowr_amov.
  - exact (amov_sim l false _ _ _ _ _ _ GF' GF (cclo_sim_ren_r X xi F d)).
  - exact (amov_sim j true _ _ _ _ _ _ GF GF' (cclo_sim_ren_r X xi F d)).
Qed.

Lemma lowr_dshift l j X F d r : cereg F -> lowr l j X F d -> lowr l j (ty_dshift X) F (dscons r d).
Proof.
  intros GF; apply lowr_amov.
  - exact (amov_sim l false _ _ _ _ _ _ GF GF (cclo_sim_dshift X F d r)).
  - exact (amov_sim j true _ _ _ _ _ _ GF GF (cclo_sim_dshift X F d r)).
Qed.

(** * The formers *)

(** A derivation from a former is lowered through one of the closure
    from itself, whose premises are lowered. *)
Lemma lowr_pi l j A B F d : cereg F ->
  (forall xi sigma, lowr l j A (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d)) ->
  (forall xi sigma a, creg a -> lowr l j B (ccons a (cenv_ren xi (cenv_shift sigma F))) (dcomp sigma d)) ->
  lowr l j (TPi A B) F d.
Proof.
  intros GF HA HB Y rY dY R GY D.
  apply (teq_lower l j _ _ _ _ _ _ _ D GF GY); left.
  destruct (tself_l _ _ _ _ _ _ _ _ GF GY D) as (R0 & K).
  exists R0; unfold teq in K; inversion K; subst; dismiss GF.
  apply (teq_pi _ _ _ _ _ _ _ _ _ _ RA RB); [intros xi sigma; apply HA; [reg | apply H5] | | assumption].
  intros xi sigma a a' Ha; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ (H5 xi sigma) Ha) as (Ca & Ca').
  apply HB; [exact Ca | reg | apply H9, Ha].
Qed.

Lemma lowr_sigma l j A B F d : cereg F ->
  lowr l j A F d -> (forall a, creg a -> lowr l j B (ccons a F) d) ->
  (forall xi sigma, lowr l j A (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d)) ->
  (forall xi sigma a, creg a -> lowr l j B (ccons a (cenv_ren xi (cenv_shift sigma F))) (dcomp sigma d)) ->
  lowr l j (TSigma A B) F d.
Proof.
  intros GF HA0 HB0 HA HB Y rY dY R GY D.
  apply (teq_lower l j _ _ _ _ _ _ _ D GF GY); left.
  destruct (tself_l _ _ _ _ _ _ _ _ GF GY D) as (R0 & K).
  exists R0; unfold teq in K; inversion K; subst; dismiss GF.
  apply (teq_sigma _ _ _ _ _ _ _ _ _ _ RA0 RB0 RA RB);
    [apply HA0; [reg | exact H3] | | intros xi sigma; apply HA; [reg | apply H5] | | assumption | assumption].
  - intros a a' Ha; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ H3 Ha) as (Ca & Ca').
    apply HB0; [exact Ca | reg | apply H4, Ha].
  - intros xi sigma a a' Ha; destruct (teq_creg_lvl _ _ _ _ _ _ _ _ _ _ (H5 xi sigma) Ha) as (Ca & Ca').
    apply HB; [exact Ca | reg | apply H8, Ha].
Qed.

Lemma lowr_path l j A a0 a1 F d : cereg F ->
  (forall sigma r, lowr l j A (cenv_shift sigma F) (dscons r (dcomp sigma d))) ->
  lowr l j A F (dscons d0 d) -> lowr l j A F (dscons d1 d) ->
  lowr l j (TPath A a0 a1) F d.
Proof.
  intros GF HA H0 H1 Y rY dY R GY D.
  apply (teq_lower l j _ _ _ _ _ _ _ D GF GY); left.
  destruct (tself_l _ _ _ _ _ _ _ _ GF GY D) as (R0 & K).
  exists R0; unfold teq in K; inversion K; subst; dismiss GF.
  apply (teq_path _ _ _ _ _ _ _ _ _ _ _ _ RA RA0 RA1);
    [intros sigma r; apply HA; [reg | apply H7] | apply H0; [exact GF | exact H10]
    | apply H1; [exact GF | exact H14] | assumption | assumption | assumption].
Qed.

(** * Under every renaming and shift *)

Definition klowr (l j : nat) (X : ty) (F : cenv) (d : stage) : Prop :=
  lowr l j X F d /\ forall xi sigma, lowr l j X (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d).

Definition klfam (l j : nat) (X : ty) (F : cenv) (d : stage) : Prop :=
  (forall a, creg a -> klowr l j X (ccons a F) d) /\
  forall xi sigma a, creg a -> klowr l j X (ccons a (cenv_ren xi (cenv_shift sigma F))) (dcomp sigma d).

Lemma klowr_self l j X F d : cereg F -> tself j X F d ->
  (forall xi sigma, tself j X (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d)) -> klowr l j X F d.
Proof.
  intros GF K Ks; split; [apply lowr_self; [exact GF | exact K] |].
  intros xi sigma; apply lowr_self; [reg | apply Ks].
Qed.

Lemma klowr_kripke l j X F d xi sigma : cereg F -> klowr l j X F d ->
  klowr l j X (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d).
Proof.
  intros GF [_ H]; split; [exact (H xi sigma) |]; intros xi' sigma'.
  refine (lowr_ext l j _ _ _ _ _ _ _ _ _ (H (fun n => xi' (xi n)) (dcomp sigma' sigma))); try reg.
  - exact (ceenv_sym _ _ (ceenv_kripke2 xi sigma xi' sigma' F GF)).
  - exact (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
Qed.

Lemma klowr_shift l j X F d sigma : cereg F -> klowr l j X F d ->
  lowr l j X (cenv_shift sigma F) (dcomp sigma d).
Proof.
  intros GF [_ H].
  refine (lowr_ext l j _ _ _ _ _ _ _ _ _ (H (fun n => n) sigma)); try reg.
  - exact (fun k => comp_eq_ren_id _).
  - apply seq_refl.
Qed.

Lemma klowr_ren l j X F d xi : cereg F ->
  klowr l j X (fun k => F (xi k)) d -> klowr l j (ty_ren xi X) F d.
Proof.
  intros GF [H0 H]; split; [apply lowr_ren; assumption |].
  intros xi' sigma; apply lowr_ren; [reg | exact (H xi' sigma)].
Qed.

(** A type weakened by a variable, as a family. *)
Lemma klfam_wk l j X F d : cereg F -> klowr l j X F d -> klfam l j (ty_ren S X) F d.
Proof.
  intros GF H; split; [intros a Ha | intros xi sigma a Ha].
  - apply klowr_ren; [regd | exact H].
  - apply klowr_ren; [regd | exact (klowr_kripke l j _ _ _ xi sigma GF H)].
Qed.

Lemma klowr_ext l j X F d F1 d1 : cereg F -> cereg F1 -> ceenv F F1 -> seq d d1 ->
  klowr l j X F d -> klowr l j X F1 d1.
Proof.
  intros GF GF1 C S [H0 H]; split; [exact (lowr_ext l j _ _ _ _ _ GF GF1 C S H0) |].
  intros xi sigma; refine (lowr_ext l j _ _ _ _ _ _ _ _ _ (H xi sigma)); try reg.
  - apply ceenv_kripke, C.
  - apply dcomp_seq; [apply seq_refl | exact S].
Qed.

Lemma klfam_kripke l j X F d xi sigma : cereg F -> klfam l j X F d ->
  klfam l j X (cenv_ren xi (cenv_shift sigma F)) (dcomp sigma d).
Proof.
  intros GF [_ H]; split; [exact (H xi sigma) |]; intros xi' sigma' a Ha.
  refine (klowr_ext l j _ _ _ _ _ _ _ _ _ (H (fun n => xi' (xi n)) (dcomp sigma' sigma) a Ha)); try reg.
  - exact (ceenv_ccons a a _ _ (comp_eq_refl _) (ceenv_sym _ _ (ceenv_kripke2 xi sigma xi' sigma' F GF))).
  - exact (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
Qed.

Lemma klowr_pi l j X1 X2 F d : cereg F -> klowr l j X1 F d -> klfam l j X2 F d ->
  klowr l j (TPi X1 X2) F d.
Proof.
  assert (P : forall F d, cereg F -> klowr l j X1 F d -> klfam l j X2 F d -> lowr l j (TPi X1 X2) F d).
  { intros F0 d0 GF H1 H2; apply lowr_pi; [exact GF | apply H1 |].
    intros xi sigma a Ha; apply (proj2 H2 xi sigma a Ha). }
  intros GF H1 H2; split; [apply P; assumption |].
  intros xi sigma; apply P; [regd | apply klowr_kripke; assumption | apply klfam_kripke; assumption].
Qed.

Lemma klowr_sigma l j X1 X2 F d : cereg F -> klowr l j X1 F d -> klfam l j X2 F d ->
  klowr l j (TSigma X1 X2) F d.
Proof.
  assert (P : forall F d, cereg F -> klowr l j X1 F d -> klfam l j X2 F d -> lowr l j (TSigma X1 X2) F d).
  { intros F0 d0 GF H1 H2; apply lowr_sigma; [exact GF | apply H1 | | apply H1 |].
    - intros a Ha; apply (proj1 H2 a Ha).
    - intros xi sigma a Ha; apply (proj2 H2 xi sigma a Ha). }
  intros GF H1 H2; split; [apply P; assumption |].
  intros xi sigma; apply P; [regd | apply klowr_kripke; assumption | apply klfam_kripke; assumption].
Qed.

(** Path types whose line is a type weakened by a dimension, at any
    endpoints. *)
Lemma klowr_path l j Y e0 e1 F d : cereg F -> klowr l j Y F d ->
  klowr l j (TPath (ty_dshift Y) e0 e1) F d.
Proof.
  assert (P : forall F d, cereg F -> klowr l j Y F d -> lowr l j (TPath (ty_dshift Y) e0 e1) F d).
  { intros F0 d0 GF H; apply lowr_path; [exact GF | | |].
    - intros sigma r; apply lowr_dshift; [regd | apply klowr_shift; assumption].
    - apply lowr_dshift; [exact GF | apply H].
    - apply lowr_dshift; [exact GF | apply H]. }
  intros GF H; split; [apply P; assumption |].
  intros xi sigma; apply P; [regd | apply klowr_kripke; assumption].
Qed.
