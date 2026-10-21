(** A type of C1b glued from a type under [a] and one under [b]: when
    both are equal to one type under their cofibration, and [a ∨ b]
    holds, the glued type is well formed and equal to it.

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.4 (systems, p. 440), whose system of types
    [[a ↦ A, b ↦ B]] this construction stands for in C1b, whose types
    have no systems. Two path types are glued line by line, and their
    endpoints by the system of terms [tsplit]; types with different
    heads can both be equal to one type only when one side is
    inconsistent, and the other is taken.

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.Inversion, CartesianPaths.Normalization,
    CartesianInterval.Decision, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianPaths Require Export Inversion.
From Loquat.CartesianPaths Require Import Normalization.
Import ListNotations.

(** * The glued type *)

Fixpoint ty_split (phi : list cof) (a : cof) (A : ty) (b : cof) (B : ty) : ty :=
  match A, B with
  | TBool, TBool => TBool
  | TPath A a0 a1, TPath B b0 b1 =>
      TPath (ty_split (cshift_ctx phi) (cshift a) A (cshift b) B)
        (tsplit a a0 b b0) (tsplit a a1 b b1)
  | _, _ => if decide (a :: phi) cbot then B else A
  end.

(** * Cofibrations *)

Lemma cof_le_cut phi a : entails phi a -> cof_le phi (a :: phi).
Proof. intros Ha c [<- | Hc]; [exact Ha | now apply E_hyp]. Qed.

Lemma cof_le_tl phi a : cof_le (a :: phi) phi.
Proof. apply cof_le_incl, incl_tl, incl_refl. Qed.

(** Of [a ∨ b], if one side is inconsistent the other holds. *)
Lemma entails_or_r phi a b :
  entails phi (cor a b) -> entails (a :: phi) cbot -> entails phi b.
Proof.
  intros Hab Ha; apply (E_or_elim _ a b); [| now apply E_hyp; left | exact Hab].
  now apply Entailment.E_absurd.
Qed.

Lemma entails_or_l phi a b :
  entails phi (cor a b) -> entails (b :: phi) cbot -> entails phi a.
Proof.
  intros Hab Hb; apply (E_or_elim _ a b); [now apply E_hyp; left | | exact Hab].
  now apply Entailment.E_absurd.
Qed.

(** A side whose cofibration holds is a type of the context. *)
Lemma side_cut phi Gamma a A C :
  entails phi a -> wf_ty (a :: phi) Gamma A -> ty_eq (a :: phi) Gamma A C ->
  wf_ty phi Gamma A /\ ty_eq phi Gamma A C.
Proof.
  intros Ha HA HAC; split.
  - exact (proj1 (proj2 judg_cof_le) _ _ _ HA _ (cof_le_cut _ _ Ha)).
  - exact (ty_eq_cof_le _ _ _ _ _ HAC (cof_le_cut _ _ Ha)).
Qed.

(** * Endpoints *)

Lemma tsplit_endpoint phi Gamma a b X Y Z p q c :
  entails phi (cor a b) -> wf_ty phi Gamma Z -> has_ty phi Gamma c Z ->
  has_ty (a :: phi) Gamma p X -> has_ty (b :: phi) Gamma q Y ->
  ty_eq (a :: phi) Gamma X Z -> ty_eq (b :: phi) Gamma Y Z ->
  tm_eq (a :: phi) Gamma p c X -> tm_eq (b :: phi) Gamma q c Y ->
  has_ty phi Gamma (tsplit a p b q) Z /\ tm_eq phi Gamma (tsplit a p b q) c Z.
Proof.
  intros Hab HZ Hc Hp Hq HXZ HYZ Hpc Hqc.
  assert (Hpc' : tm_eq (a :: phi) Gamma p c Z) by exact (E_conv _ _ _ _ _ _ Hpc HXZ).
  assert (Hqc' : tm_eq (b :: phi) Gamma q c Z) by exact (E_conv _ _ _ _ _ _ Hqc HYZ).
  assert (Hs : has_ty phi Gamma (tsplit a p b q) Z).
  { apply T_split; [exact Hab | exact HZ | exact (T_conv _ _ _ _ _ Hp HXZ)
      | exact (T_conv _ _ _ _ _ Hq HYZ) |].
    apply (E_trans _ _ _ c).
    - exact (tm_eq_cof_le _ _ _ _ _ _ Hpc' (cof_le_tl _ _)).
    - apply E_sym; exact (tm_eq_cof_le _ _ _ _ _ _ Hqc'
        (cof_le_cons _ _ _ (cof_le_tl _ _))). }
  split; [exact Hs |].
  apply (tm_eq_or _ _ a b); auto.
  - apply (E_trans _ _ _ p); [| exact Hpc'].
    apply E_split_l; [now apply has_ty_cof_weaken | now apply E_hyp; left].
  - apply (E_trans _ _ _ q); [| exact Hqc'].
    apply E_split_r; [now apply has_ty_cof_weaken | now apply E_hyp; left].
Qed.

(** * Correctness *)

Definition split_ok (A : ty) : Prop :=
  forall phi Gamma a b B C, entails phi (cor a b) -> wf_ty phi Gamma C ->
  wf_ty (a :: phi) Gamma A -> wf_ty (b :: phi) Gamma B ->
  ty_eq (a :: phi) Gamma A C -> ty_eq (b :: phi) Gamma B C ->
  wf_ty phi Gamma (ty_split phi a A b B) /\ ty_eq phi Gamma (ty_split phi a A b B) C.

(** Sides with different heads: one is inconsistent. *)
Lemma split_mismatch phi Gamma a b A B C :
  (forall psi psi' X, head_eq psi Gamma A X -> head_eq psi' Gamma B X -> False) ->
  entails phi (cor a b) ->
  wf_ty (a :: phi) Gamma A -> wf_ty (b :: phi) Gamma B ->
  ty_eq (a :: phi) Gamma A C -> ty_eq (b :: phi) Gamma B C ->
  wf_ty phi Gamma (if decide (a :: phi) cbot then B else A) /\
  ty_eq phi Gamma (if decide (a :: phi) cbot then B else A) C.
Proof.
  intros Hd Hab HA HB HAC HBC; destruct (decide (a :: phi) cbot) eqn:E.
  - apply decide_sound in E; exact (side_cut _ _ _ _ _ (entails_or_r _ _ _ Hab E) HB HBC).
  - assert (Ha : ~ entails (a :: phi) cbot)
      by (intros H; apply decide_complete in H; congruence).
    destruct (ty_eq_inv _ _ _ _ HAC) as [Hbot | HhA]; [contradiction |].
    destruct (ty_eq_inv _ _ _ _ HBC) as [Hbot | HhB]; [| exfalso; exact (Hd _ _ _ HhA HhB)].
    exact (side_cut _ _ _ _ _ (entails_or_l _ _ _ Hab Hbot) HA HAC).
Qed.

Lemma path_eq_of phi Gamma A a0 a1 C c0 c1 :
  wf_ty phi Gamma (TPath A a0 a1) -> wf_ty phi Gamma (TPath C c0 c1) ->
  ty_eq phi Gamma (TPath A a0 a1) (TPath C c0 c1) -> path_eq phi Gamma A a0 a1 C c0 c1.
Proof.
  intros HA HC H; destruct (ty_eq_inv _ _ _ _ H) as [Hbot | Hh];
    [exact (path_eq_absurd _ _ _ _ _ _ _ _ Hbot HA HC) | exact Hh].
Qed.

(** Two path types: lines glued by induction, endpoints by systems. *)
Lemma split_path A1 p0 p1 B1 q0 q1 :
  split_ok A1 ->
  forall phi Gamma a b C0 c0 c1, entails phi (cor a b) ->
  wf_ty phi Gamma (TPath C0 c0 c1) ->
  wf_ty (a :: phi) Gamma (TPath A1 p0 p1) -> wf_ty (b :: phi) Gamma (TPath B1 q0 q1) ->
  path_eq (a :: phi) Gamma A1 p0 p1 C0 c0 c1 -> path_eq (b :: phi) Gamma B1 q0 q1 C0 c0 c1 ->
  wf_ty phi Gamma (ty_split phi a (TPath A1 p0 p1) b (TPath B1 q0 q1)) /\
  ty_eq phi Gamma (ty_split phi a (TPath A1 p0 p1) b (TPath B1 q0 q1)) (TPath C0 c0 c1).
Proof.
  intros IH phi Gamma a b C0 c0 c1 Hab HC HA HB (HAC & Hp0 & Hp1) (HBC & Hq0 & Hq1).
  apply wf_path_inv in HC as (HC0 & Hc0 & Hc1).
  apply wf_path_inv in HA as (HA1 & Hp0w & Hp1w).
  apply wf_path_inv in HB as (HB1 & Hq0w & Hq1w).
  simpl; destruct (IH (cshift_ctx phi) (dshift_ctx Gamma) (cshift a) (cshift b) B1 C0)
    as [HM HMC]; [exact (entails_shift _ _ Hab) | exact HC0 | exact HA1 | exact HB1
    | exact HAC | exact HBC |].
  set (M := ty_split (cshift_ctx phi) (cshift a) A1 (cshift b) B1) in *.
  assert (HAM : ty_eq (cshift_ctx (a :: phi)) (dshift_ctx Gamma) A1 M)
    by (apply (TE_trans _ _ _ C0); [exact HAC | apply TE_sym;
        exact (ty_eq_cof_le _ _ _ _ _ HMC (cof_le_tl _ _))]).
  assert (HBM : ty_eq (cshift_ctx (b :: phi)) (dshift_ctx Gamma) B1 M)
    by (apply (TE_trans _ _ _ C0); [exact HBC | apply TE_sym;
        exact (ty_eq_cof_le _ _ _ _ _ HMC (cof_le_tl _ _))]).
  destruct (tsplit_endpoint phi Gamma a b (ty_dsubst1 d0 A1) (ty_dsubst1 d0 B1)
    (ty_dsubst1 d0 M) p0 q0 c0) as [He0 He0c];
    [exact Hab | exact (wf_ty_dsubst1 _ _ _ _ HM)
    | exact (T_conv _ _ _ _ _ Hc0 (ty_eq_dsubst1 _ _ _ _ _ (TE_sym _ _ _ _ HMC)))
    | exact Hp0w | exact Hq0w | exact (ty_eq_dsubst1 _ _ _ _ _ HAM)
    | exact (ty_eq_dsubst1 _ _ _ _ _ HBM) | exact Hp0 | exact Hq0 |].
  destruct (tsplit_endpoint phi Gamma a b (ty_dsubst1 d1 A1) (ty_dsubst1 d1 B1)
    (ty_dsubst1 d1 M) p1 q1 c1) as [He1 He1c];
    [exact Hab | exact (wf_ty_dsubst1 _ _ _ _ HM)
    | exact (T_conv _ _ _ _ _ Hc1 (ty_eq_dsubst1 _ _ _ _ _ (TE_sym _ _ _ _ HMC)))
    | exact Hp1w | exact Hq1w | exact (ty_eq_dsubst1 _ _ _ _ _ HAM)
    | exact (ty_eq_dsubst1 _ _ _ _ _ HBM) | exact Hp1 | exact Hq1 |].
  split; [apply W_path; [exact HM | exact He0 | exact He1]
    | apply TE_path; [exact HMC | exact He0c | exact He1c]].
Qed.

Theorem ty_split_correct A : split_ok A.
Proof.
  induction A as [| A1 IH p0 p1]; intros phi Gamma a b B C Hab HC HA HB HAC HBC;
    destruct B as [| B1 q0 q1].
  - split; [apply W_bool, (proj1 (proj2 judg_wf_ctx) _ _ _ HC) |].
    apply (TE_split _ _ _ _ a b); [exact Hab | apply W_bool, (proj1 (proj2 judg_wf_ctx) _ _ _ HC)
      | exact HC | exact HAC | exact HBC].
  - simpl; apply (split_mismatch _ _ a b); auto; intros psi psi' [| X x0 x1]; simpl; tauto.
  - simpl; apply (split_mismatch _ _ a b); auto; intros psi psi' [| X x0 x1]; simpl; tauto.
  - destruct C as [| C0 c0 c1].
    + assert (Hbota : entails (a :: phi) cbot)
        by (destruct (ty_eq_inv _ _ _ _ HAC) as [H | H]; [exact H | destruct H]).
      assert (Hbotb : entails (b :: phi) cbot)
        by (destruct (ty_eq_inv _ _ _ _ HBC) as [H | H]; [exact H | destruct H]).
      assert (Hbot : entails phi cbot) by exact (E_or_elim _ a b cbot Hbota Hbotb Hab).
      destruct (side_cut _ _ _ _ _ (Entailment.E_absurd _ a Hbot) HA (TE_refl _ _ _ HA))
        as [HA' _].
      destruct (split_path A1 p0 p1 B1 q0 q1 IH phi Gamma a b A1 p0 p1 Hab HA' HA HB
        (path_eq_refl _ _ _ _ _ HA)
        (path_eq_absurd _ _ _ _ _ _ _ _ Hbotb HB (wf_ty_cof_cons _ _ _ _ HA'))) as [Hw _].
      split; [exact Hw | apply TE_absurd; [exact Hbot | exact Hw | exact HC]].
    + apply split_path; auto.
      * apply path_eq_of; [exact HA | now apply wf_ty_cof_cons | exact HAC].
      * apply path_eq_of; [exact HB | now apply wf_ty_cof_cons | exact HBC].
Qed.
