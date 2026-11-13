(** The abstraction of a decoding related to it in C5's completeness
    model: the abstraction of a type is related to the type by
    NbeAbsMove.v's [cabs] wherever each of its slots, applied to the
    variables bound above its part, computes cofinally with the part
    ([cabs_ty_abs]), by induction on the type with NbeSlotCof.v's laws
    of [slot_cof] at its binders; and the slots of the composition at a
    code's decoding (Evaluation.v's [vcom_el], NbeComEl.v's
    [rcof_com_el_code]), each the path of a part's value along the line,
    compute so at every point of the line ([cabs_com_el]). A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeAbsSlots.v
    (CartesianUniverses), whose header gives the sources. Departure:
    [cabs_ty_abs] has cases at C5's sums and identity types, whose slots
    move under every renaming and stage.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianTarget Require Export NbeAbsMove.
From Loquat.CartesianTarget Require Import NbeSlotCof NbeSemPath.
Import ListNotations.

(** * The abstraction related to its type *)

(** The parts of [A] under [Δ] whose slots from [j] on compute as
    them. *)
Definition slots_cof (ctx : list bool) (j : nat) (A : ty) (E rho : cenv) (delta : stage) : Prop :=
  forall k t, nth_error (ty_parts ctx A) k = Some (close_ctx ctx t) -> slot_cof ctx E rho delta (j + k) t.

Lemma slots_cof_kripke ctx j A E rho delta xi sigma : cereg E -> cereg rho ->
  slots_cof ctx j A E rho delta ->
  slots_cof ctx j A (cenv_ren xi (cenv_shift sigma E)) (cenv_ren xi (cenv_shift sigma rho))
    (dcomp sigma delta).
Proof. intros GE Gr H k t Hk; apply slot_cof_kripke; [exact GE | exact Gr | exact (H k t Hk)]. Qed.

Lemma slots_cof_shift ctx j A E rho delta sigma : cereg E -> cereg rho ->
  slots_cof ctx j A E rho delta ->
  slots_cof ctx j A (cenv_shift sigma E) (cenv_shift sigma rho) (dcomp sigma delta).
Proof. intros GE Gr H k t Hk; apply slot_cof_shift; [exact GE | exact Gr | exact (H k t Hk)]. Qed.

Lemma slots_cof_lam ctx j A E rho delta a : cereg E -> cereg rho -> creg a ->
  (forall k t, nth_error (ty_parts (true :: ctx) A) k = Some (close_ctx (true :: ctx) t) ->
     slot_cof ctx E rho delta (j + k) (lam t)) ->
  slots_cof (true :: ctx) j A (ccons a E) (ccons a rho) delta.
Proof. intros GE Gr Ra H k t Hk; apply slot_cof_lam; [exact GE | exact Gr | exact Ra | exact (H k t Hk)]. Qed.

Lemma slots_cof_plam ctx j A E rho delta r : cereg E -> cereg rho ->
  (forall k t, nth_error (ty_parts (false :: ctx) A) k = Some (close_ctx (false :: ctx) t) ->
     slot_cof ctx E rho delta (j + k) (plam t)) ->
  slots_cof (false :: ctx) j A E rho (dscons r delta).
Proof. intros GE Gr H k t Hk; apply slot_cof_plam; [exact GE | exact Gr | exact (H k t Hk)]. Qed.

(** The parts of a type former's components, read off its own. *)
Lemma slots_nth_l (P Q : list tm) k u : nth_error P k = Some u -> nth_error (P ++ Q) k = Some u.
Proof. intros H; rewrite nth_error_app1; [exact H | apply nth_error_Some; rewrite H; discriminate]. Qed.

Lemma slots_nth_r (P Q : list tm) k : nth_error (P ++ Q) (length P + k) = nth_error Q k.
Proof. rewrite nth_error_app2 by apply Nat.le_add_r; f_equal; rewrite Nat.add_comm; apply Nat.add_sub. Qed.

Theorem cabs_ty_abs A : forall ctx j E rho delta, cereg E -> cereg rho ->
  slots_cof ctx j A E rho delta -> cabs (ty_abs ctx j A) A E rho delta.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | l | t | | | | A IHA B IHB | A IHA a0 a1];
    intros ctx j E rho delta GE Gr H; cbn [ty_abs cabs]; try exact I.
  - (* Π *)
    split.
    + intros xi sigma; apply IHA; [reg | reg |].
      apply slots_cof_kripke; [exact GE | exact Gr |].
      intros k t Hk; apply H; cbn [ty_parts]; apply slots_nth_l, Hk.
    + intros xi sigma a Ra; apply IHB; [reg | reg |].
      apply slots_cof_lam; [reg | reg | exact Ra |]; intros k t Hk.
      rewrite <- Nat.add_assoc; apply slot_cof_kripke; [exact GE | exact Gr |].
      apply H; cbn [ty_parts]; rewrite slots_nth_r; exact Hk.
  - (* Σ *)
    assert (HA : slots_cof ctx j A E rho delta).
    { intros k t Hk; apply H; cbn [ty_parts]; apply slots_nth_l, Hk. }
    assert (HB : forall k t, nth_error (ty_parts (true :: ctx) B) k = Some (close_ctx (true :: ctx) t) ->
              slot_cof ctx E rho delta (j + length (ty_parts ctx A) + k) (lam t)).
    { intros k t Hk; rewrite <- Nat.add_assoc; apply H; cbn [ty_parts]; rewrite slots_nth_r; exact Hk. }
    split; [| split; [| split]].
    + apply IHA; assumption.
    + intros a Ra; apply IHB; [reg | reg |]; apply slots_cof_lam; assumption.
    + intros xi sigma; apply IHA; [reg | reg |]; apply slots_cof_kripke; assumption.
    + intros xi sigma a Ra; apply IHB; [reg | reg |]; apply slots_cof_lam; [reg | reg | exact Ra |].
      intros k t Hk; apply slot_cof_kripke; [exact GE | exact Gr | exact (HB k t Hk)].
  - (* path types *)
    set (n := length (ty_parts (false :: ctx) A)).
    assert (HA : forall k t, nth_error (ty_parts (false :: ctx) A) k = Some (close_ctx (false :: ctx) t) ->
              slot_cof ctx E rho delta (j + k) (plam t)).
    { intros k t Hk; apply H; cbn [ty_parts]; apply slots_nth_l, Hk. }
    assert (H0 : slot_cof ctx E rho delta (j + n) a0).
    { apply H; cbn [ty_parts]; rewrite <- (Nat.add_0_r n); unfold n; rewrite slots_nth_r; reflexivity. }
    assert (H1 : slot_cof ctx E rho delta (S (j + n)) a1).
    { rewrite <- Nat.add_succ_r; apply H; cbn [ty_parts].
      replace (S n) with (n + 1) by apply Nat.add_1_r; unfold n; rewrite slots_nth_r; reflexivity. }
    split; [| split; [| split; [| split]]].
    + intros sigma r; apply IHA; [reg | reg |]; apply slots_cof_plam; [reg | reg |].
      intros k t Hk; apply slot_cof_shift; [exact GE | exact Gr | exact (HA k t Hk)].
    + apply IHA; [exact GE | exact Gr |]; apply slots_cof_plam; assumption.
    + apply IHA; [exact GE | exact Gr |]; apply slots_cof_plam; assumption.
    + exact H0.
    + exact H1.
  - (* Glue types *)
    set (n := length (ty_parts ctx T)).
    assert (HT : slots_cof ctx j T E rho delta).
    { intros k t Hk; apply H; cbn [ty_parts]; apply slots_nth_l, Hk. }
    assert (Hf : slot_cof ctx E rho delta (j + n) f).
    { apply H; cbn [ty_parts]; rewrite <- (Nat.add_0_r n); unfold n; rewrite slots_nth_r; reflexivity. }
    assert (HB : slots_cof ctx (S (j + n)) B E rho delta).
    { intros k t Hk; replace (S (j + n) + k) with (j + (n + S k)) by lia; apply H; cbn [ty_parts].
      unfold n; rewrite slots_nth_r; exact Hk. }
    split; [reflexivity | split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]].
    + apply IHT; assumption.
    + apply IHB; assumption.
    + intros sigma; apply IHT; [reg | reg |]; apply slots_cof_shift; assumption.
    + intros sigma s; apply IHT; [reg | reg |]; apply slots_cof_shift; [reg | reg |].
      apply slots_cof_shift; assumption.
    + intros sigma; apply IHB; [reg | reg |]; apply slots_cof_shift; assumption.
    + exact Hf.
    + intros sigma; apply slot_cof_shift; assumption.
    + intros sigma xi s; apply IHT; [reg | reg |]; apply slots_cof_kripke; [reg | reg |].
      apply slots_cof_shift; assumption.
    + intros sigma xi s; apply IHB; [reg | reg |]; apply slots_cof_kripke; [reg | reg |].
      apply slots_cof_shift; assumption.
  - (* the universes *)
    reflexivity.
  - (* decodings *)
    rewrite <- (Nat.add_0_r j); apply H; reflexivity.
  - (* sums *)
    assert (HA : slots_cof ctx j A E rho delta).
    { intros k t Hk; apply H; cbn [ty_parts]; apply slots_nth_l, Hk. }
    assert (HB : slots_cof ctx (j + length (ty_parts ctx A)) B E rho delta).
    { intros k t Hk; rewrite <- Nat.add_assoc; apply H; cbn [ty_parts]; rewrite slots_nth_r; exact Hk. }
    split; intros xi sigma; [apply IHA | apply IHB]; try reg; apply slots_cof_kripke; assumption.
  - (* identity types *)
    set (n := length (ty_parts ctx A)).
    assert (HA : slots_cof ctx j A E rho delta).
    { intros k t Hk; apply H; cbn [ty_parts]; apply slots_nth_l, Hk. }
    assert (H0 : slot_cof ctx E rho delta (j + n) a0).
    { apply H; cbn [ty_parts]; rewrite <- (Nat.add_0_r n); unfold n; rewrite slots_nth_r; reflexivity. }
    assert (H1 : slot_cof ctx E rho delta (S (j + n)) a1).
    { rewrite <- Nat.add_succ_r; apply H; cbn [ty_parts].
      replace (S n) with (n + 1) by apply Nat.add_1_r; unfold n; rewrite slots_nth_r; reflexivity. }
    split; [| split; [| split]].
    + intros xi sigma; apply IHA; [reg | reg |]; apply slots_cof_kripke; assumption.
    + intros xi sigma s; apply IHA; [reg | reg |]; apply slots_cof_shift; [reg | reg |].
      apply slots_cof_kripke; assumption.
    + intros xi sigma; exact (slot_cof_kripke _ _ _ _ _ _ xi sigma GE Gr H0).
    + intros xi sigma; exact (slot_cof_kripke _ _ _ _ _ _ xi sigma GE Gr H1).
Qed.

Section ComEl.

Variables (A : ty) (R : cenv) (b T : comp).

Hypotheses (GR : cereg R) (Rb : creg b) (RT : creg T).

(** The environment of the composition at the abstraction of [A], whose
    slots [A]'s parts value. *)
Let Ecl := abs_env b T (ty_parts [] A) R.

(** At every point of the line, the slots under the composition's
    environment compute as the parts of [A] under [R]. *)
Lemma slots_com_el sigma x :
  slots_cof [] 2 A (cenv_shift sigma Ecl) (cenv_shift (dscons x sigma) R) (dscons x sigma).
Proof.
  pose proof (cereg_abs_env b T (ty_parts [] A) R Rb RT GR) as GE.
  intros k t Hk; cbn [close_ctx] in Hk.
  unfold slot_cof, tslot; cbn [open_ctx].
  apply (ccof_trans _ _ _ (ccof_eval_papp _ _ (cenv_shift sigma Ecl) _ ltac:(reg))); cbn [dsubst dscons].
  apply (ccof_trans _ (cpapp (comp_shift sigma (Ecl (2 + k))) x)).
  { apply ccof_papp; [reg | apply creg_shift, GE | apply ccof_var; reg]. }
  unfold Ecl, abs_env; cbn [ccons Nat.add]; rewrite (nth_error_nth _ _ abort Hk).
  apply (ccof_trans _ _ _ (ccof_papp_vtube _ _ _ (creg_eval _ _ _ GR))).
  apply ccof_comp_eq, comp_eq_shift_eval, GR.
Qed.

(** So, at every point of the line, the abstraction of [A] under the
    composition's environment is related to [A] under [R]. *)
Theorem cabs_com_el sigma x :
  cabs (ty_abs [] 2 A) A (cenv_shift sigma Ecl) (cenv_shift (dscons x sigma) R) (dscons x sigma).
Proof.
  pose proof (cereg_abs_env b T (ty_parts [] A) R Rb RT GR) as GE.
  apply cabs_ty_abs; [reg | reg | apply slots_com_el].
Qed.

End ComEl.
