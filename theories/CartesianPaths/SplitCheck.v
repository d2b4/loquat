(** A test on two types of C1b, one under [a] and one under [b], that
    makes their glue [ty_split] well formed and equal to each, and
    that passes whenever both are equal to one type.

    Source: Written here, for the checker of [Checker.v], which infers
    a type for a system [[a ↦ t, b ↦ u]] (Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.4, p. 440) by gluing the types of
    its sides. The glued type is not a subterm of the system, so a
    checker by structural recursion cannot check it as a type; this
    test reads only the two sides: their endpoints must be equal under
    [a ∧ b], and where their heads differ one side must be
    inconsistent.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.TypeSplit, CartesianPaths.FaceDecision,
    CartesianPaths.Normalization, CartesianInterval.Decision,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Decision Stability.
From Loquat.CartesianPaths Require Export TypeSplit FaceDecision.
From Loquat.CartesianPaths Require Import Normalization.
Import ListNotations.

(** * The test *)

Fixpoint split_ok_b (phi : list cof) (Gamma : list ty) (a : cof) (A : ty) (b : cof) (B : ty)
  : bool :=
  match A, B with
  | TBool, TBool => true
  | TPath A a0 a1, TPath B b0 b1 =>
      split_ok_b (cshift_ctx phi) (dshift_ctx Gamma) (cshift a) A (cshift b) B &&
      conv_tm (b :: a :: phi) Gamma (ty_dsubst1 d0 A) a0 b0 &&
      conv_tm (b :: a :: phi) Gamma (ty_dsubst1 d1 A) a1 b1
  | _, _ => decide (a :: phi) cbot || decide (b :: phi) cbot
  end.

(** * Soundness *)

Lemma cof_le_mid phi a b : cof_le (b :: a :: phi) (b :: phi).
Proof. apply cof_le_incl; intros c [<- | Hc]; [now left | now right; right]. Qed.

(** The consistent side [d] of [c ∨ d] is the glue. *)
Lemma pick_side phi Gamma c d X Y :
  entails phi d -> entails (c :: phi) cbot ->
  wf_ty (c :: phi) Gamma X -> wf_ty (d :: phi) Gamma Y ->
  wf_ty phi Gamma Y /\ ty_eq (c :: phi) Gamma Y X /\ ty_eq (d :: phi) Gamma Y Y.
Proof.
  intros Hd Hc HX HY.
  destruct (side_cut _ _ _ _ _ Hd HY (TE_refl _ _ _ HY)) as [HY' _].
  repeat split; [exact HY' | | exact (TE_refl _ _ _ HY)].
  apply TE_absurd; [exact Hc | now apply wf_ty_cof_cons | exact HX].
Qed.

(** One endpoint of two path types whose lines glue to [M]. *)
Lemma split_endpoint phi Gamma a b A B M p q r :
  entails phi (cor a b) -> wf_ty (cshift_ctx phi) (dshift_ctx Gamma) M ->
  ty_eq (cshift_ctx (a :: phi)) (dshift_ctx Gamma) M A ->
  ty_eq (cshift_ctx (b :: phi)) (dshift_ctx Gamma) M B ->
  wf_ty (cshift_ctx (a :: phi)) (dshift_ctx Gamma) A ->
  has_ty (a :: phi) Gamma p (ty_dsubst1 r A) -> has_ty (b :: phi) Gamma q (ty_dsubst1 r B) ->
  conv_tm (b :: a :: phi) Gamma (ty_dsubst1 r A) p q = true ->
  has_ty phi Gamma (tsplit a p b q) (ty_dsubst1 r M) /\
  tm_eq (a :: phi) Gamma (tsplit a p b q) p (ty_dsubst1 r M) /\
  tm_eq (b :: phi) Gamma (tsplit a p b q) q (ty_dsubst1 r M).
Proof.
  intros Hab HM HMA HMB HA Hp Hq Hc.
  assert (HAM : ty_eq (a :: phi) Gamma (ty_dsubst1 r A) (ty_dsubst1 r M))
    by exact (ty_eq_dsubst1 _ _ _ _ r (TE_sym _ _ _ _ HMA)).
  assert (HBM : ty_eq (b :: phi) Gamma (ty_dsubst1 r B) (ty_dsubst1 r M))
    by exact (ty_eq_dsubst1 _ _ _ _ r (TE_sym _ _ _ _ HMB)).
  assert (HBA : ty_eq (b :: a :: phi) Gamma (ty_dsubst1 r B) (ty_dsubst1 r A)).
  { apply (TE_trans _ _ _ (ty_dsubst1 r M));
      [exact (ty_eq_cof_le _ _ _ _ _ HBM (cof_le_mid _ _ _)) |].
    apply TE_sym; exact (ty_eq_cof_le _ _ _ _ _ HAM (cof_le_tl _ _)). }
  assert (Hpq : tm_eq (b :: a :: phi) Gamma p q (ty_dsubst1 r A)).
  { apply conv_tm_spec; [now apply wf_ty_cof_cons, wf_ty_dsubst1 | now apply has_ty_cof_weaken
      | | exact Hc].
    exact (T_conv _ _ _ _ _ (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hq _ (cof_le_mid _ _ _))
      HBA). }
  assert (Hs : has_ty phi Gamma (tsplit a p b q) (ty_dsubst1 r M)).
  { apply T_split; [exact Hab | exact (wf_ty_dsubst1 _ _ _ r HM) | exact (T_conv _ _ _ _ _ Hp HAM)
      | exact (T_conv _ _ _ _ _ Hq HBM) |].
    apply (E_conv _ _ _ _ _ _ Hpq); exact (ty_eq_cof_le _ _ _ _ _ HAM (cof_le_tl _ _)). }
  split; [exact Hs | split].
  - apply E_split_l; [now apply has_ty_cof_weaken | now apply E_hyp; left].
  - apply E_split_r; [now apply has_ty_cof_weaken | now apply E_hyp; left].
Qed.

Theorem split_check_sound A :
  forall phi Gamma a b B, entails phi (cor a b) -> wf_ctx phi Gamma ->
  wf_ty (a :: phi) Gamma A -> wf_ty (b :: phi) Gamma B ->
  split_ok_b phi Gamma a A b B = true ->
  wf_ty phi Gamma (ty_split phi a A b B) /\
  ty_eq (a :: phi) Gamma (ty_split phi a A b B) A /\
  ty_eq (b :: phi) Gamma (ty_split phi a A b B) B.
Proof.
  induction A as [| A1 IH p0 p1]; intros phi Gamma a b B Hab HG HA HB Hok;
    destruct B as [| B1 q0 q1].
  - repeat split; [apply W_bool, HG | apply TE_refl, HA | apply TE_refl, HB].
  - simpl in Hok |- *; destruct (decide (a :: phi) cbot) eqn:E.
    + apply decide_sound in E; exact (pick_side _ _ _ _ _ _ (entails_or_r _ _ _ Hab E) E HA HB).
    + apply decide_sound in Hok.
      destruct (pick_side _ _ _ _ _ _ (entails_or_l _ _ _ Hab Hok) Hok HB HA) as (H1 & H2 & H3).
      tauto.
  - simpl in Hok |- *; destruct (decide (a :: phi) cbot) eqn:E.
    + apply decide_sound in E; exact (pick_side _ _ _ _ _ _ (entails_or_r _ _ _ Hab E) E HA HB).
    + apply decide_sound in Hok.
      destruct (pick_side _ _ _ _ _ _ (entails_or_l _ _ _ Hab Hok) Hok HB HA) as (H1 & H2 & H3).
      tauto.
  - simpl in Hok; apply andb_prop in Hok as [Hok Hc1]; apply andb_prop in Hok as [Hok Hc0].
    apply wf_path_inv in HA as (HA1 & Hp0 & Hp1); apply wf_path_inv in HB as (HB1 & Hq0 & Hq1).
    destruct (IH (cshift_ctx phi) (dshift_ctx Gamma) (cshift a) (cshift b) B1
      (entails_shift _ _ Hab) (wf_ctx_dshift _ _ HG) HA1 HB1 Hok) as (HM & HMA & HMB).
    simpl; set (M := ty_split (cshift_ctx phi) (cshift a) A1 (cshift b) B1) in *.
    destruct (split_endpoint phi Gamma a b A1 B1 M p0 q0 d0 Hab HM HMA HMB HA1 Hp0 Hq0 Hc0)
      as (He0 & Ha0 & Hb0).
    destruct (split_endpoint phi Gamma a b A1 B1 M p1 q1 d1 Hab HM HMA HMB HA1 Hp1 Hq1 Hc1)
      as (He1 & Ha1 & Hb1).
    repeat split; [apply W_path | apply TE_path | apply TE_path]; assumption.
Qed.

(** * Completeness *)

(** One endpoint of two path types equal to one path type. *)
Lemma conv_endpoint phi Gamma a b A B C r p q c :
  wf_ty (cshift_ctx (a :: phi)) (dshift_ctx Gamma) A ->
  ty_eq (cshift_ctx (a :: phi)) (dshift_ctx Gamma) A C ->
  ty_eq (cshift_ctx (b :: phi)) (dshift_ctx Gamma) B C ->
  has_ty (a :: phi) Gamma p (ty_dsubst1 r A) -> has_ty (b :: phi) Gamma q (ty_dsubst1 r B) ->
  tm_eq (a :: phi) Gamma p c (ty_dsubst1 r A) -> tm_eq (b :: phi) Gamma q c (ty_dsubst1 r B) ->
  conv_tm (b :: a :: phi) Gamma (ty_dsubst1 r A) p q = true.
Proof.
  intros HA HAC HBC Hp Hq Hpc Hqc.
  assert (HBA : ty_eq (b :: a :: phi) Gamma (ty_dsubst1 r B) (ty_dsubst1 r A)).
  { apply (ty_eq_dsubst1 (b :: a :: phi)), (TE_trans _ _ _ C).
    - exact (ty_eq_cof_le _ _ _ _ _ HBC (cof_le_shift _ _ (cof_le_mid _ _ _))).
    - apply TE_sym; exact (ty_eq_cof_le _ _ _ _ _ HAC (cof_le_shift _ _ (cof_le_tl _ _))). }
  apply conv_tm_spec.
  - apply wf_ty_cof_cons, wf_ty_dsubst1, HA.
  - now apply has_ty_cof_weaken.
  - exact (T_conv _ _ _ _ _ (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hq _ (cof_le_mid _ _ _))
      HBA).
  - apply (E_trans _ _ _ c); [exact (tm_eq_cof_le _ _ _ _ _ _ Hpc (cof_le_tl _ _)) |].
    apply E_sym, (E_conv _ _ _ _ _ _ (tm_eq_cof_le _ _ _ _ _ _ Hqc (cof_le_mid _ _ _)) HBA).
Qed.

Theorem split_check_complete A :
  forall phi Gamma a b B C, entails phi (cor a b) -> wf_ty phi Gamma C ->
  wf_ty (a :: phi) Gamma A -> wf_ty (b :: phi) Gamma B ->
  ty_eq (a :: phi) Gamma A C -> ty_eq (b :: phi) Gamma B C ->
  split_ok_b phi Gamma a A b B = true.
Proof.
  induction A as [| A1 IH p0 p1]; intros phi Gamma a b B C Hab HC HA HB HAC HBC;
    destruct B as [| B1 q0 q1].
  - reflexivity.
  - simpl; apply orb_true_intro.
    destruct (ty_eq_inv _ _ _ _ HAC) as [Ha | Ha]; [left; now apply decide_complete |].
    destruct (ty_eq_inv _ _ _ _ HBC) as [Hb | Hb]; [right; now apply decide_complete |].
    exfalso; destruct C; simpl in Ha, Hb; tauto.
  - simpl; apply orb_true_intro.
    destruct (ty_eq_inv _ _ _ _ HAC) as [Ha | Ha]; [left; now apply decide_complete |].
    destruct (ty_eq_inv _ _ _ _ HBC) as [Hb | Hb]; [right; now apply decide_complete |].
    exfalso; destruct C; simpl in Ha, Hb; tauto.
  - assert (Hpath : forall C0 c0 c1, wf_ty phi Gamma (TPath C0 c0 c1) ->
      path_eq (a :: phi) Gamma A1 p0 p1 C0 c0 c1 -> path_eq (b :: phi) Gamma B1 q0 q1 C0 c0 c1 ->
      split_ok_b phi Gamma a (TPath A1 p0 p1) b (TPath B1 q0 q1) = true).
    { intros C0 c0 c1 HC' (HAC0 & Hp0c & Hp1c) (HBC0 & Hq0c & Hq1c).
      apply wf_path_inv in HC' as (HC0 & _ & _).
      apply wf_path_inv in HA as (HA1 & Hp0 & Hp1); apply wf_path_inv in HB as (HB1 & Hq0 & Hq1).
      cbn [split_ok_b]; rewrite (IH (cshift_ctx phi) (dshift_ctx Gamma) (cshift a) (cshift b) B1 C0
        (entails_shift _ _ Hab) HC0 HA1 HB1 HAC0 HBC0).
      rewrite (conv_endpoint _ _ _ _ _ _ _ _ _ _ _ HA1 HAC0 HBC0 Hp0 Hq0 Hp0c Hq0c).
      now rewrite (conv_endpoint _ _ _ _ _ _ _ _ _ _ _ HA1 HAC0 HBC0 Hp1 Hq1 Hp1c Hq1c). }
    destruct C as [| C0 c0 c1].
    + assert (Hbota : entails (a :: phi) cbot)
        by (destruct (ty_eq_inv _ _ _ _ HAC) as [H | H]; [exact H | destruct H]).
      assert (Hbotb : entails (b :: phi) cbot)
        by (destruct (ty_eq_inv _ _ _ _ HBC) as [H | H]; [exact H | destruct H]).
      assert (Hbot : entails phi cbot) by exact (E_or_elim _ a b cbot Hbota Hbotb Hab).
      destruct (side_cut _ _ _ _ _ (Entailment.E_absurd _ a Hbot) HA (TE_refl _ _ _ HA))
        as [HA' _].
      exact (Hpath A1 p0 p1 HA' (path_eq_refl _ _ _ _ _ HA)
        (path_eq_absurd _ _ _ _ _ _ _ _ Hbotb HB (wf_ty_cof_cons _ _ _ _ HA'))).
    + apply (Hpath C0 c0 c1 HC).
      * apply path_eq_of; [exact HA | now apply wf_ty_cof_cons | exact HAC].
      * apply path_eq_of; [exact HB | now apply wf_ty_cof_cons | exact HBC].
Qed.
