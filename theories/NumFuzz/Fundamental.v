(** The fundamental lemma of NumFuzz's error soundness: a well-typed
    term, closed by two related substitutions, runs ideally and with
    rounding to results at most the sensitivity-weighted sum of their
    distances apart.

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2): the
    assumptions of Definition 4.11, p. 17, that rounding moves a number
    at most [eps] and that each operation is non-expansive from its
    argument type to numbers. The paper interprets each typing
    derivation as a non-expansive map (§4.3, pp. 16-20); here the
    relation of `NumFuzz/Relation.v` and `NumFuzz/RelatedTerms.v` is
    shown to hold of each, by induction on the typing derivation, as
    Fuzz's metric preservation in `Fuzz/Bound.v` (Reed and Pierce, ICFP
    2010). Where two values of a sum take different sides, the
    branches are related at infinity through the normalization of
    `NumFuzz/Normalization.v`. The operations are assumed
    non-expansive for that relation, which for arguments of
    first-order type, as in the paper's examples (Fig. 5, p. 22), is
    the paper's assumption.

    System: NumFuzz. Layer: semantic metatheory.
    Dependencies: NumFuzz.Syntax, NumFuzz.Typing, NumFuzz.Reducibility,
    NumFuzz.Relation, NumFuzz.RelatedTerms,
    Fuzz.Grade, Fuzz.Metric, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Fuzz Require Import Grade Metric.
From Loquat.NumFuzz Require Import
  Syntax Typing Reducibility Relation RelatedTerms.
Import ListNotations.

Section Fundamental.

Context {R Ops : Type} (op_ty : Ops -> ty) (eps : grade).
Context (op_fun : Ops -> tm R Ops -> R) (rho : R -> R) (M : metric R).
Local Notation tm := (tm R Ops).
Local Notation has_type := (@has_type R Ops op_ty eps).
Local Notation stepsI := (@steps R Ops op_fun (fun k => k)).
Local Notation stepsF := (@steps R Ops op_fun rho).
Local Notation VI := (V op_fun (fun k => k)).
Local Notation VF := (V op_fun rho).
Local Notation Vd := (Vd op_fun rho M).
Local Notation Ed := (Ed op_fun rho M).
Local Notation GVd := (GVd op_fun rho M).

(** Rounding moves a number at most [eps], and each operation is
    non-expansive from its argument type to numbers. *)
Hypothesis rho_near : forall k, near M k (rho k) eps.
Hypothesis op_near : forall o r (v1 v2 : tm),
  Vd (op_ty o) r v1 v2 -> near M (op_fun o v1) (op_fun o v2) r.

(** * The fundamental lemma *)

Theorem metric_preservation G g (e : tm) A : has_type G g e A ->
  forall ds sigma1 sigma2, GVd G ds sigma1 sigma2 ->
  Ed A (dot (length G) g ds) (subst sigma1 e) (subst sigma2 e) /\
  (value e -> Vd A (dot (length G) g ds) (subst sigma1 e) (subst sigma2 e)).
Proof.
  intros Ht. induction Ht; intros ds sigma1 sigma2 Hs; cbn [subst].
  - (* T_var *)
    assert (HV : Vd A (dot (length G) g ds) (sigma1 x) (sigma2 x)).
    { eapply Vd_mono; [exact (proj2 (proj2 Hs) x A H) |].
      apply dot_var1; [apply nth_error_Some; congruence | exact H0]. }
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_unit *)
    assert (HV : Vd TUnit (dot (length G) g ds) unit unit) by easy.
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_const *)
    assert (HV : Vd TNum (dot (length G) g ds) (const k) (const k))
      by (apply Vd_const; eapply near_mono; [apply near_refl | apply le_zero]).
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_lam *)
    assert (HV : Vd (TArr A B) (dot (length G) g ds)
                   (lam A (subst (up sigma1) e)) (lam A (subst (up sigma2) e))).
    { assert (Hl : has_type G g (lam A e) (TArr A B))
        by (constructor; exact Ht).
      destruct (proj2 (unary op_ty eps op_fun rho M Hl Hs) (v_lam _ _))
        as [U1 U2].
      split; [exact U1 | split; [exact U2 |]].
      exists (subst (up sigma1) e), (subst (up sigma2) e).
      split; [reflexivity | split; [reflexivity |]]. intros r' w1 w2 Hw.
      rewrite !subst1_scons.
      destruct (proj1 (IHHt _ _ _ (GVd_cons Hs Hw)))
        as (u1 & u2 & Hu1 & Hr1 & Hu2 & Hr2 & HB).
      exists u1, u2. do 4 (split; [assumption |]).
      change (length (A :: G)) with (S (length G)) in HB.
      rewrite dot_cons, mul_one_l, add_comm in HB. exact HB. }
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_app *)
    destruct (proj2 (IHHt1 _ _ _ Hs) H) as (_ & _ & e1 & e2 & E1 & E2 & Hf).
    rewrite E1, E2. split; [| intros Hv; inversion Hv].
    destruct (Hf _ _ _ (proj2 (IHHt2 _ _ _ Hs) H0))
      as (u1 & u2 & Hu1 & Hr1 & Hu2 & Hr2 & HB).
    eapply Ed_step; [apply S_beta | apply S_beta |].
    exists u1, u2. do 4 (split; [assumption |]). rewrite dot_add. exact HB.
  - (* T_wpair *)
    assert (HV : Vd (TWith A B) (dot (length G) g ds)
                   (wpair (subst sigma1 v) (subst sigma1 w))
                   (wpair (subst sigma2 v) (subst sigma2 w)))
      by (apply Vd_wpair; [apply (IHHt1 _ _ _ Hs) | apply (IHHt2 _ _ _ Hs)];
          assumption).
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_fst *)
    destruct (proj2 (IHHt _ _ _ Hs) H)
      as (_ & _ & a1 & b1 & a2 & b2 & E1 & E2 & Ha & _).
    rewrite E1, E2. split; [| intros Hv; inversion Hv].
    eapply Ed_step; [apply S_fst | apply S_fst | apply Vd_Ed, Ha].
  - (* T_snd *)
    destruct (proj2 (IHHt _ _ _ Hs) H)
      as (_ & _ & a1 & b1 & a2 & b2 & E1 & E2 & _ & Hb).
    rewrite E1, E2. split; [| intros Hv; inversion Hv].
    eapply Ed_step; [apply S_snd | apply S_snd | apply Vd_Ed, Hb].
  - (* T_tpair *)
    assert (HV : Vd (TTensor A B) (dot (length G) (vadd g d) ds)
                   (tpair (subst sigma1 v) (subst sigma1 w))
                   (tpair (subst sigma2 v) (subst sigma2 w))).
    { eapply Vd_tpair;
        [apply (IHHt1 _ _ _ Hs), H | apply (IHHt2 _ _ _ Hs), H0 |].
      rewrite dot_add. apply le_refl. }
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_letpair *)
    destruct (proj2 (IHHt1 _ _ _ Hs) H)
      as (_ & _ & a1 & b1 & a2 & b2 & r1 & r2 & E1 & E2 & Hr & Ha & Hb).
    rewrite E1, E2. split; [| intros Hv; inversion Hv].
    eapply Ed_step; [apply S_letpair | apply S_letpair |].
    rewrite !subst2_scons.
    eapply Ed_mono; [apply (IHHt2 _ _ _ (GVd_cons (GVd_cons Hs Ha) Hb)) |].
    change (length (B :: A :: G)) with (S (S (length G))).
    rewrite !dot_cons, dot_add, dot_scale, add_assoc, <- mul_add_l.
    apply add_mono; [| apply le_refl]. apply mul_mono; [apply le_refl |].
    rewrite add_comm. exact Hr.
  - (* T_inl *)
    assert (HV : Vd (TSum A B) (dot (length G) g ds)
                   (inl (subst sigma1 v)) (inl (subst sigma2 v)))
      by (apply Vd_inl, (IHHt _ _ _ Hs), H).
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_inr *)
    assert (HV : Vd (TSum A B) (dot (length G) g ds)
                   (inr (subst sigma1 v)) (inr (subst sigma2 v)))
      by (apply Vd_inr, (IHHt _ _ _ Hs), H).
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_case *)
    split; [| intros Hv; inversion Hv].
    change (length (A :: G)) with (S (length G)) in IHHt2.
    change (length (B :: G)) with (S (length G)) in IHHt3.
    destruct (proj2 (IHHt1 _ _ _ Hs) H) as (_ & _ & [(a1 & a2 & E1 & E2 & Ha)
      | [(b1 & b2 & E1 & E2 & Hb) | Einf]]).
    + rewrite E1, E2. eapply Ed_step; [apply S_case_inl | apply S_case_inl |].
      rewrite !subst1_scons.
      eapply Ed_mono; [apply (IHHt2 _ _ _ (GVd_cons Hs Ha)) |].
      rewrite dot_cons, dot_add, dot_scale. apply le_refl.
    + rewrite E1, E2. eapply Ed_step; [apply S_case_inr | apply S_case_inr |].
      rewrite !subst1_scons.
      eapply Ed_mono; [apply (IHHt3 _ _ _ (GVd_cons Hs Hb)) |].
      rewrite dot_cons, dot_add, dot_scale. apply le_refl.
    + assert (Hc : has_type G (vadd (vscale s g) d) (case v e f) C)
        by (econstructor; eassumption).
      destruct (proj1 (unary op_ty eps op_fun rho M Hc Hs)) as [U1 U2].
      eapply Ed_mono; [apply (Ed_inf _ _ _ _ _ _ U1 U2) |].
      rewrite dot_add, dot_scale, Einf, (mul_inf _ H0). apply le_refl.
  - (* T_box *)
    assert (HV : Vd (TBang s A) (dot (length G) (vscale s g) ds)
                   (box s (subst sigma1 v)) (box s (subst sigma2 v))).
    { eapply Vd_box; [apply (IHHt _ _ _ Hs), H |].
      rewrite dot_scale. apply le_refl. }
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_letbox *)
    destruct (proj2 (IHHt1 _ _ _ Hs) H)
      as (_ & _ & a1 & a2 & r' & E1 & E2 & Hr & Ha).
    rewrite E1, E2. split; [| intros Hv; inversion Hv].
    eapply Ed_step; [apply S_letbox | apply S_letbox |].
    rewrite !subst1_scons.
    eapply Ed_mono; [apply (IHHt2 _ _ _ (GVd_cons Hs Ha)) |].
    change (length (A :: G)) with (S (length G)).
    rewrite dot_cons, dot_add, dot_scale, <- mul_assoc.
    apply add_mono; [| apply le_refl].
    apply mul_mono; [apply le_refl | exact Hr].
  - (* T_let *)
    split; [| intros Hv; inversion Hv].
    destruct (proj1 (IHHt1 _ _ _ Hs))
      as (u1 & u2 & Hu1 & Hr1 & Hu2 & Hr2 & HA).
    eapply Ed_back; [apply steps_let, Hu1 | apply steps_let, Hu2 |].
    eapply Ed_step; [apply S_let_result, Hr1 | apply S_let_result, Hr2 |].
    rewrite !subst1_scons.
    eapply Ed_mono; [apply (IHHt2 _ _ _ (GVd_cons Hs HA)) |].
    change (length (A :: G)) with (S (length G)).
    rewrite dot_cons, dot_add, dot_scale. apply le_refl.
  - (* T_sub *)
    destruct (IHHt _ _ _ Hs) as [HE HV].
    assert (Hle : gle (gadd (dot (length G) g ds) q)
                      (gadd (dot (length G) g ds) r))
      by (apply add_mono; [apply le_refl | exact H]).
    split; [eapply Ed_mon_le; eassumption |].
    intros Hv. eapply Vd_mon_le; [exact (HV Hv) | exact Hle].
  - (* T_ret *)
    pose proof (proj2 (IHHt _ _ _ Hs) H) as HA.
    destruct (Vd_value _ _ _ _ _ _ _ HA) as [Hv1 Hv2].
    assert (HV : Vd (TMon gzero A) (dot (length G) g ds)
                   (ret (subst sigma1 v)) (ret (subst sigma2 v))).
    { eapply Vd_mon; [constructor; exact Hv1 | constructor; exact Hv2
                     | constructor | constructor |].
      rewrite add_comm, add_zero_l. exact HA. }
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_rnd *)
    destruct (proj2 (IHHt _ _ _ Hs) H) as (_ & _ & a & b & E1 & E2 & Hn).
    rewrite E1, E2.
    assert (HV : Vd (TMon eps TNum) (dot (length G) g ds)
                   (rnd (const a)) (rnd (const b))).
    { apply (Vd_mon _ _ _ _ _ _ _ _ (const a) (const (rho b)));
        [repeat constructor | repeat constructor
        | econstructor; [apply S_rnd | constructor]
        | econstructor; [apply S_rnd | constructor] |].
      apply Vd_const. eapply near_trans; [exact Hn | apply rho_near]. }
    split; [apply Vd_Ed, HV | intros _; exact HV].
  - (* T_bind *)
    change (length (A :: G)) with (S (length G)) in IHHt2.
    pose proof (proj1 (IHHt1 _ _ _ Hs)) as HE1.
    apply Ed_mon in HE1 as (w1 & w2 & Hw1 & Hw2 & HA).
    assert (HE : Ed (TMon (gadd (gmul s r) q) B)
                   (dot (length G) (vadd (vscale s g) d) ds)
                   (letbind (subst sigma1 e) (subst (up sigma1) f))
                   (letbind (subst sigma2 e) (subst (up sigma2) f))).
    { eapply Ed_back; [apply steps_bind, Hw1 | apply steps_bind, Hw2 |].
      eapply Ed_step; [apply S_bind_ret | apply S_bind_ret |].
      rewrite !subst1_scons.
      eapply Ed_mon_le;
        [apply (IHHt2 _ _ _ (GVd_cons Hs HA)) |].
      rewrite dot_cons, dot_add, dot_scale, mul_add_l, add_shuffle.
      apply le_refl. }
    split; [exact HE | intros Hv].
    apply Ed_mon in HE as (z1 & z2 & Hz1 & Hz2 & HB).
    eapply Vd_mon; [| | exact Hz1 | exact Hz2 | exact HB];
      apply (value_subst _ (letbind e f)); try exact Hv; apply Hs.
  - (* T_op *)
    pose proof (proj2 (IHHt _ _ _ Hs) H) as HA.
    split; [| intros Hv; inversion Hv].
    eapply Ed_step; [apply S_op | apply S_op |].
    apply Vd_Ed, Vd_const, op_near, HA.
  - (* T_weak *)
    destruct (IHHt _ _ _ Hs) as [HE HV].
    split; [eapply Ed_mono; [exact HE | apply dot_mono, H] |].
    intros Hv. eapply Vd_mono; [exact (HV Hv) | apply dot_mono, H].
Qed.

End Fundamental.
