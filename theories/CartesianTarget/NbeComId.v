(** Composition at an identity type [TId A a0 a1] in C5's completeness
    model, stage by stage: at a stage where the direction is trivial it
    reads, up to the fuel, its base; where the cofibration holds, its
    tube at the target; and elsewhere [vcom_id] (Evaluation.v), which
    reads, where the base at the stage and the tube at every consistent
    clause of the cofibration read pairs, the pair of [vidcof]'s
    cofibration and the composition at the path type of the paths
    ([rcof_com_id_pair]), and otherwise, where the base reads
    something, a stuck neutral ([vcom_id_stuck]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComSum.v, its composition
    at a sum stage by stage, where [vcom_sum] reads the composition at
    a part under the payloads; [vcom_id] reads the composition at the
    path type under the paths of the base and of the tube, and its
    pair's cofibration from the cofibrations of the base and the tube.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export NbeAgree.
From Loquat.CartesianTarget Require Import NbeSplit NbeComStage.
Import ListNotations.

(** * Composition at an identity type at one fuel *)

Lemma eval_com_id n A a0 a1 r r' a t b rho delta sigma :
  eval (S n) (com (TId A a0 a1) r r' a t b) rho delta sigma =
  let d := dcomp sigma delta in
  let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
  if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta sigma
  else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
  else vcom_id n A a0 a1 (venv sigma rho) d (dsubst d r) (dsubst d r') (csubst d a) T
         (vshift sigma (eval n b rho delta)).
Proof. reflexivity. Qed.

Lemma vle_vidpath w w' : vle w w' -> vle (vidpath w) (vidpath w').
Proof. exact (ord_idpath rle_order w w'). Qed.

(** The line of the composition at the path type that [vcom_id] reads. *)
Definition id_line (d : stage) (A : ty) (a0 a1 : tm) : ty :=
  TPath (ty_dshift (part_ty d A)) (part_tm d a0) (part_tm d a1).

(** Where the base and the tube at every consistent clause read pairs,
    [vcom_id] reads the pair of [vidcof]'s cofibration and the
    composition at the path type of the paths. *)
Lemma vcom_id_pair n A a0 a1 rho d r r' a T w cb p :
  w dvar = RIdPair cb p -> clauses_forall (stuck_clauses a) T is_ridpair = true ->
  vcom_id (S n) A a0 a1 rho d r r' a T w =
  RIdPair (vidcof r r' (stuck_clauses a) T cb)
    (eval n (com (id_line d A a0 a1) r r' a (papp (var 1) (dvar 0)) (var 0))
       (econs (vidpath w) (econs (vtube (vidpath T)) rho)) dvar dvar).
Proof. intros Hw HT; cbn [vcom_id]; rewrite Hw, HT; reflexivity. Qed.

(** Where the base reads something at the stage, and the base and the
    tube at every consistent clause are not all pairs, [vcom_id] reads
    the neutral composition of the readbacks of the type, of the
    endpoints, of the tube at the clauses and of the base, reflected at
    the identity type at the target, when all are defined. *)
Lemma vcom_id_stuck n A a0 a1 rho d r r' a T w : w dvar <> RBot ->
  (is_ridpair (w dvar) = true -> clauses_forall (stuck_clauses a) T is_ridpair = false) ->
  vcom_id (S n) A a0 a1 rho d r r' a T w =
  match readback_ty n A (venv dshift rho) (dup d),
        readback n A (venv dshift rho) (dup d) (eval n a0 (venv dshift rho) (dup d)),
        readback n A (venv dshift rho) (dup d) (eval n a1 (venv dshift rho) (dup d)),
        rsys (stuck_clauses a) (fun C => readback n (TId A a0 a1) (venv (face_mgu C) (venv dshift rho))
                                           (dcomp (face_mgu C) (dup d)) (vshift (face_mgu C) T)),
        readback n (TId A a0 a1) rho (dscons r d) w with
  | Some A', Some t0, Some t1, Some Ts, Some b =>
      RNe (TId A a0 a1) rho (dscons r' d) (com (TId A' t0 t1) r r' (ccanon a) Ts b)
  | _, _, _, _, _ => RBot
  end.
Proof.
  intros Hb Hp; cbn [vcom_id]; destruct (w dvar) eqn:E; try contradiction; try reflexivity.
  rewrite (Hp eq_refl); reflexivity.
Qed.

(** * One composition at one stage *)

Section Id.

Variables (A : ty) (a0 a1 : tm) (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta sigma : stage).

Let d := dcomp sigma delta.
Let E := cenv_shift dshift (cenv_shift sigma rho).
Let L := fun m => ceval (com (TId A a0 a1) r r' a t b) rho delta m sigma.

(** The base at the stage, the tube, and [vcom_id] at each fuel. *)
Let W := comp_shift sigma (ceval b rho delta).
Let Tc := ceval t E (dup d).
Let g := fun m => vcom_id m A a0 a1 (cat (cenv_shift sigma rho) m) d (dsubst d r) (dsubst d r')
  (csubst d a) (Tc m) (W m).

(** The environment of the composition at the path type: the paths of
    the base and of the tube. *)
Let Ep := ccons (cidpath W) (ccons (cvtube (cidpath Tc)) (cenv_shift sigma rho)).

Hypothesis (G : cereg rho).

Let RW : creg W := creg_shift _ _ (creg_eval _ _ _ G).
Let RT : creg Tc := creg_eval _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)).

(** Along a direction trivial at the stage, the composition reads its
    base. *)
Lemma rcof_com_id_base : dim_eqb (dsubst d r) (dsubst d r') = true ->
  rcof L (fun m => W m dvar).
Proof.
  intros Hr; apply rcof_branch; [exact G |]; intros n; unfold ceval.
  rewrite eval_com_id; cbv zeta; fold d; rewrite Hr; reflexivity.
Qed.

(** Along a direction not trivial at the stage, where the cofibration
    holds there, the composition reads its tube at the target. *)
Lemma rcof_com_id_tube : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = true ->
  rcof L (fun m => Tc m (dscons (dsubst d r') dvar)).
Proof.
  intros Hr Ha; unfold L, Tc, ceval; split; intros [| n].
  - exists 0; exact I.
  - exists (S n); rewrite eval_com_id; cbv zeta; fold d; rewrite Hr, Ha.
    apply (proj1 (fuel_mono n (S n) ltac:(lia))); [apply env_le_refl | apply seq_refl].
  - exists 0; exact I.
  - exists (S (S n)); rewrite eval_com_id; cbv zeta; fold d; rewrite Hr, Ha.
    apply (proj1 (fuel_mono (S n) (S n) ltac:(lia))); [| apply seq_refl].
    exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ (cat_le rho (S n) (S (S n)) G ltac:(lia)))).
Qed.

(** Off the cofibration and along a direction not trivial there, the
    composition reads, up to the fuel, [vcom_id]. *)
Lemma rcof_com_id_off : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = false -> rcof L g.
Proof.
  intros Hr Ha; unfold L, g, Tc, W, ceval; split; intros m.
  - destruct m as [| n]; [exists 0; exact I |].
    exists (S n); rewrite eval_com_id; cbv zeta; fold d; rewrite Hr, Ha.
    apply vcom_id_le; [lia | apply env_le_refl | apply seq_refl | |].
    + apply (proj1 (fuel_mono n (S n) ltac:(lia))); [apply env_le_refl | apply seq_refl].
    + apply vle_shift, (proj1 (fuel_mono n (S n) ltac:(lia))); [apply env_le_refl | apply seq_refl].
  - exists (S m); rewrite eval_com_id; cbv zeta; fold d; rewrite Hr, Ha.
    pose proof (cat_le rho m (S m) G ltac:(lia)) as Hc.
    apply vcom_id_le; [lia | exact (env_le_venv sigma _ _ Hc) | apply seq_refl | |].
    + apply (proj1 (fuel_mono m m ltac:(lia))); [| apply seq_refl].
      exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ Hc)).
    + apply vle_shift, (proj1 (fuel_mono m m ltac:(lia))); [exact Hc | apply seq_refl].
Qed.

Lemma com_id_g_le m m' : m <= m' -> rle (g m) (g m').
Proof.
  intros H; unfold g; apply vcom_id_le; [exact H | | apply seq_refl | apply (proj1 RT), H | apply (proj1 RW), H].
  apply cat_le; [apply cereg_shift, G | exact H].
Qed.

(** The environment of [vcom_id]'s composition at the path type, at
    each fuel, and [Ep]. *)
Let Ev n := econs (vidpath (W n)) (econs (vtube (vidpath (Tc n))) (cat (cenv_shift sigma rho) n)).

Lemma com_id_Ev_le n n' : n <= n' -> env_le (Ev n) (Ev n').
Proof.
  intros H; apply env_le_econs; [apply vle_vidpath, (proj1 RW), H |].
  apply env_le_econs; [apply vle_vtube, vle_vidpath, (proj1 RT), H |].
  apply cat_le; [apply cereg_shift, G | exact H].
Qed.

Lemma com_id_Ep_Ev n : env_le (cat Ep n) (Ev n) /\ env_le (Ev n) (cat Ep n).
Proof. split; intros [| [| k]]; apply vle_refl. Qed.

(** The premises of [rcof_com_id_pair] at one fuel, from a base read
    as a pair at some fuel and a tube read as a pair at some fuel at
    every consistent clause. *)
Lemma com_id_pair_fuel cb : cidp W cb ->
  (forall C, In C (stuck_clauses (csubst d a)) -> clause_ok C = true ->
     exists m, is_ridpair (Tc m (dcomp dvar (face_mgu C))) = true) ->
  exists M p, W M dvar = RIdPair cb p /\
    clauses_forall (stuck_clauses (csubst d a)) (Tc M) is_ridpair = true.
Proof.
  intros (m0 & p0 & H0) HT.
  destruct (ev_forall (stuck_clauses (csubst d a)) (fun C n =>
    clause_ok C = true -> is_ridpair (Tc n (dcomp dvar (face_mgu C))) = true)) as (m1 & H1).
  { intros C HC; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (HT C HC Ok) as (m & Hm); exists m; intros m' Hm' _.
    exact (is_ridpair_le rle_order _ _ (proj1 RT m m' Hm' _) Hm). }
  pose proof (proj1 RW m0 (Nat.max m0 m1) ltac:(lia) dvar) as HW; rewrite H0 in HW.
  destruct (ridpair_head_le rle_order _ _ _ HW) as (p & Hp).
  exists (Nat.max m0 m1), p; split; [exact Hp |].
  unfold clauses_forall; apply forallb_forall; intros C HC.
  destruct (clause_ok C) eqn:Ok; [| reflexivity].
  exact (H1 (Nat.max m0 m1) ltac:(lia) C HC Ok).
Qed.

(** Off the cofibration and along a direction not trivial there, where
    the base at the stage reads a pair of the cofibration [cb] and the
    tube at every consistent clause reads a pair, both at the fuel
    [M], the composition reads, up to the fuel, the pair of
    [vidcof]'s cofibration at the tube at [M] and the composition at
    the path type of the paths. *)
Lemma rcof_com_id_pair M cb p : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = false -> W M dvar = RIdPair cb p ->
  clauses_forall (stuck_clauses (csubst d a)) (Tc M) is_ridpair = true ->
  rcof L (fun m => RIdPair (vidcof (dsubst d r) (dsubst d r') (stuck_clauses (csubst d a)) (Tc M) cb)
    (ceval (com (id_line d A a0 a1) (dsubst d r) (dsubst d r') (csubst d a)
       (papp (var 1) (dvar 0)) (var 0)) Ep dvar m dvar)).
Proof.
  intros Hr Ha Hw HT.
  set (X := com (id_line d A a0 a1) (dsubst d r) (dsubst d r') (csubst d a)
              (papp (var 1) (dvar 0)) (var 0)).
  assert (EM : forall n, M <= n ->
    g (S n) = RIdPair (vidcof (dsubst d r) (dsubst d r') (stuck_clauses (csubst d a)) (Tc M) cb)
                (eval n X (Ev (S n)) dvar dvar)).
  { intros n Hn; unfold g.
    pose proof (proj1 RW M (S n) ltac:(lia) dvar) as HW; rewrite Hw in HW.
    destruct (ridpair_head_le rle_order _ _ _ HW) as (p' & Hp').
    pose proof (fun s => proj1 RT M (S n) ltac:(lia) s) as HTn.
    rewrite (vidcof_le rle_order _ _ _ _ _ _ HTn HT).
    apply (vcom_id_pair _ _ _ _ _ _ _ _ _ _ _ _ p' Hp').
    exact (clauses_forall_le rle _ _ _ _ HTn (is_ridpair_le rle_order) HT). }
  eapply rcof_trans; [exact (rcof_com_id_off Hr Ha) |].
  split; intros m; exists (S (Nat.max m M)).
  - eapply rle_trans; [apply (com_id_g_le m (S (Nat.max m M))); lia |].
    rewrite EM by lia; cbn [rle]; split; [reflexivity |]; unfold ceval.
    apply (proj1 (fuel_mono (Nat.max m M) (S (Nat.max m M)) ltac:(lia))); [| apply seq_refl].
    exact (proj2 (com_id_Ep_Ev _)).
  - rewrite EM by lia; cbn [rle]; split; [reflexivity |]; unfold ceval.
    apply (proj1 (fuel_mono m (Nat.max m M) ltac:(lia))); [| apply seq_refl].
    exact (env_le_trans _ _ _ (proj1 (com_id_Ep_Ev m)) (com_id_Ev_le m (S (Nat.max m M)) ltac:(lia))).
Qed.

End Id.
