(** Slots computing as parts in C4's completeness model (C4's Norm,
    part (n3d8g6c3), docs/plans/c4-norm.md): a slot of an abstraction
    (Abstraction.v's [tslot]) is a variable applied to variables and
    dimensions, whose evaluation commutes with weakening exactly, so
    that the slot computing cofinally with a term ([slot_cof]) moves
    under renamings and shifts of the environments and under the
    binders of a family and a path type, the term then an abstraction
    or a path abstraction applied; and the path of a computation along
    a line (NbeComEl.v's [cvtube]), applied at a point, is the
    computation there. NbeAbsSlots.v relates an abstraction to its
    type through these.

    Source: Written here, for C4's abstraction (Abstraction.v); C3
    (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeComEl, CartesianUniverses.NbePerExt,
    CartesianUniverses.NbeBeta, CartesianUniverses.NbePlam,
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeSubst, CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeS1Agree, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeComEl.
From Loquat.CartesianUniverses Require Import NbePerExt NbeBeta NbePlam NbeSemPath NbeSubstWk NbeSubst
  NbeShiftLaws NbeS1Agree.
Import ListNotations.

(** * Spines *)

(** A variable applied to variables and dimensions. *)
Inductive spine : tm -> Prop :=
| sp_var k : spine (var k)
| sp_app s k : spine s -> spine (app s (var k))
| sp_papp s q : spine s -> spine (papp s q).

Lemma spine_ren xi s : spine s -> spine (tm_ren xi s).
Proof. induction 1; simpl; constructor; assumption. Qed.

Lemma spine_dshift s : spine s -> spine (tm_dshift s).
Proof. unfold tm_dshift; induction 1; simpl; constructor; assumption. Qed.

Lemma spine_open ctx f : spine f -> spine (open_ctx ctx f).
Proof.
  intros H; induction ctx as [| [|] ctx IH]; simpl;
    [exact H | apply sp_app, spine_ren, IH | apply sp_papp, spine_dshift, IH].
Qed.

Lemma spine_tslot ctx j : spine (tslot ctx j).
Proof. apply spine_open, sp_papp, sp_var. Qed.

(** A spine reads a renamed environment as its renaming, and a
    dimension shifted under one more as itself. *)
Lemma eval_ren_spine n xi s rho delta : spine s ->
  eval n (tm_ren xi s) rho delta = eval n s (fun k => rho (xi k)) delta.
Proof.
  intros H; revert n; induction H; intros [| n]; simpl; try reflexivity;
    rewrite IHspine; [destruct n |]; reflexivity.
Qed.

Lemma eval_dshift_spine n s rho r delta : spine s ->
  eval n (tm_dshift s) rho (dscons r delta) = eval n s rho delta.
Proof.
  unfold tm_dshift; intros H; revert n; induction H; intros [| n]; simpl; try reflexivity;
    rewrite IHspine; [destruct n | destruct q]; reflexivity.
Qed.

Lemma comp_eq_ren_S_spine s a E delta : spine s ->
  comp_eq (ceval (tm_ren S s) (ccons a E) delta) (ceval s E delta).
Proof. intros H m sigma; unfold ceval; rewrite eval_ren_spine by exact H; apply req_refl. Qed.

Lemma comp_eq_dshift_spine s E r delta : spine s ->
  comp_eq (ceval (tm_dshift s) E (dscons r delta)) (ceval s E delta).
Proof. intros H m sigma; unfold ceval; rewrite eval_dshift_spine by exact H; apply req_refl. Qed.

(** * Slots computing as their parts *)

(** The slot [j] under [Δ], at [E], computes cofinally with [t] at
    [ρ]. *)
Definition slot_cof (ctx : list bool) (E rho : cenv) (delta : stage) (j : nat) (t : tm) : Prop :=
  ccof (ceval (tslot ctx j) E delta) (ceval t rho delta).

Lemma slot_cof_kripke ctx E rho delta j t xi sigma : cereg E -> cereg rho ->
  slot_cof ctx E rho delta j t ->
  slot_cof ctx (cenv_ren xi (cenv_shift sigma E)) (cenv_ren xi (cenv_shift sigma rho))
    (dcomp sigma delta) j t.
Proof.
  unfold slot_cof; intros GE Gr H.
  apply (ccof_trans _ _ _ (ccof_sym _ _ (ccof_comp_eq _ _ (comp_eq_eval_kripke _ _ _ _ _ GE)))).
  refine (ccof_trans _ _ _ _ (ccof_comp_eq _ _ (comp_eq_eval_kripke _ _ _ _ _ Gr))).
  apply ccof_ren, ccof_shift, H.
Qed.

Lemma slot_cof_shift ctx E rho delta j t sigma : cereg E -> cereg rho ->
  slot_cof ctx E rho delta j t ->
  slot_cof ctx (cenv_shift sigma E) (cenv_shift sigma rho) (dcomp sigma delta) j t.
Proof.
  unfold slot_cof; intros GE Gr H.
  apply (ccof_trans _ _ _ (ccof_sym _ _ (ccof_comp_eq _ _ (comp_eq_shift_eval _ _ _ _ GE)))).
  refine (ccof_trans _ _ _ _ (ccof_comp_eq _ _ (comp_eq_shift_eval _ _ _ _ Gr))).
  apply ccof_shift, H.
Qed.

(** Under the binder of a family: the slot applied to the argument
    computes as the part, an abstraction, applied to it. *)
Lemma slot_cof_lam ctx E rho delta j t a : cereg E -> cereg rho -> creg a ->
  slot_cof ctx E rho delta j (lam t) -> slot_cof (true :: ctx) (ccons a E) (ccons a rho) delta j t.
Proof.
  unfold slot_cof, tslot; cbn [open_ctx]; fold (tslot ctx j); intros GE Gr Ra H.
  assert (GaE : cereg (ccons a E)) by (apply cereg_ccons; assumption).
  assert (Gar : cereg (ccons a rho)) by (apply cereg_ccons; assumption).
  apply (ccof_trans _ _ _ (ccof_eval_app _ _ _ _ GaE)).
  apply (ccof_trans _ (capp (ceval (tslot ctx j) E delta) a)).
  { apply ccof_app; [reg | reg | reg | exact Ra | | apply ccof_var, GaE].
    apply ccof_comp_eq, comp_eq_ren_S_spine, spine_tslot. }
  apply (ccof_trans _ (capp (ceval (lam t) rho delta) a)); [| apply ccof_app_lam; assumption].
  apply ccof_app; [reg | reg | exact Ra | exact Ra | exact H | apply ccof_refl].
Qed.

(** Under the binder of a path type: the slot applied to the
    dimension computes as the part, a path abstraction, applied to
    it. *)
Lemma slot_cof_plam ctx E rho delta j t r : cereg E -> cereg rho ->
  slot_cof ctx E rho delta j (plam t) -> slot_cof (false :: ctx) E rho (dscons r delta) j t.
Proof.
  unfold slot_cof, tslot; cbn [open_ctx]; fold (tslot ctx j); intros GE Gr H.
  apply (ccof_trans _ _ _ (ccof_eval_papp _ _ _ _ GE)); cbn [dsubst dscons].
  apply (ccof_trans _ (cpapp (ceval (tslot ctx j) E delta) r)).
  { apply ccof_papp; [reg | reg |]; apply ccof_comp_eq, comp_eq_dshift_spine, spine_tslot. }
  apply (ccof_trans _ (cpapp (ceval (plam t) rho delta) r)); [| apply ccof_papp_plam, Gr].
  apply ccof_papp; [reg | reg | exact H].
Qed.

(** * Paths along the line *)

(** The path of a computation along the line is regular. *)
Lemma creg_cvtube c : creg c -> creg (cvtube c).
Proof.
  intros [M V]; split; [intros m m' Hm; apply vle_vtube, M, Hm | intros m; apply vrel_tube, V].
Qed.

(** The path of a computation along the line, shifted and applied at a
    dimension, is the computation at the extended stage. *)
Lemma ccof_papp_vtube c sigma x : creg c ->
  ccof (cpapp (comp_shift sigma (cvtube c)) x) (comp_shift (dscons x sigma) c).
Proof.
  intros Rc.
  assert (Hs : forall m s, rle (c m (dscons (dsubst s x) (dcomp s sigma))) (c m (dcomp s (dscons x sigma)))
                 /\ rle (c m (dcomp s (dscons x sigma))) (c m (dscons (dsubst s x) (dcomp s sigma)))).
  { intros m s; split; apply creg_rle; [exact Rc | | exact Rc |]; intros [|]; reflexivity. }
  split; intros m.
  - destruct m as [| m]; [exists 0; intros s; exact I |].
    exists (S m); intros s; unfold cpapp, comp_shift, cvtube, vshift, vtube; cbn [vpapp]; apply Hs.
  - exists (S m); intros s; unfold cpapp, comp_shift, cvtube, vshift, vtube; cbn [vpapp].
    apply (rle_trans _ (c (S m) (dcomp s (dscons x sigma)))); [apply (proj1 Rc); auto | apply Hs].
Qed.
