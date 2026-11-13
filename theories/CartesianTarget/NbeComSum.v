(** Composition at a sum [TSum A B] in C5's completeness model, stage by
    stage: at a stage where the direction is trivial it reads, up to the
    fuel, its base; where the cofibration holds, its tube at the target;
    and elsewhere [vcom_sum] (Evaluation.v), which reads, where the base
    at the stage and the tube at every consistent clause of the
    cofibration read one injection, that injection of the composition
    at the part of the payloads ([rcof_com_sum_part]), and otherwise,
    where the base reads something, a stuck neutral ([vcom_sum_stuck]).
    The two parts are taken at once, as [spart b A B]
    (NbeSumRel.v). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComEl.v, its composition at
    a decoding stage by stage, where [vcom_el] reads the composition at
    the abstraction of a code's decoding under an environment of paths;
    [vcom_sum] reads the composition at a part under the payloads of the
    base and of the tube as a path.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export NbeAgree.
From Loquat.CartesianTarget Require Import NbeSplit NbeComStage NbeRbSum.
Import ListNotations.

(** * Composition at a sum at one fuel *)

Lemma eval_com_sum n A B r r' a t b rho delta sigma :
  eval (S n) (com (TSum A B) r r' a t b) rho delta sigma =
  let d := dcomp sigma delta in
  let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
  if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta sigma
  else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
  else vcom_sum n A B (venv sigma rho) d (dsubst d r) (dsubst d r') (csubst d a) T
         (vshift sigma (eval n b rho delta)).
Proof. reflexivity. Qed.

(** The head test of an injection into the part [b]. *)
Definition is_rpart (b : bool) : rd -> bool := spart b is_rinl is_rinr.

Lemma rle_rpart b x y : rle x y -> is_rpart b x = true -> is_rpart b y = true.
Proof.
  destruct b, x; cbn [is_rpart spart is_rinl is_rinr]; intros H1 H2; try discriminate;
    destruct y; cbn [rle] in H1; try contradiction; reflexivity.
Qed.

Lemma vle_vout w w' : vle w w' -> vle (vout w) (vout w').
Proof.
  intros H sigma; specialize (H sigma); unfold vout.
  destruct (w sigma); destruct (w' sigma); cbn [rle] in H |- *;
    try exact I; try contradiction; try discriminate; try exact H; reflexivity.
Qed.

(** Where the base and the tube at every consistent clause read an
    injection into the part [b], [vcom_sum] reads that injection of the
    composition at the part of the payloads. *)
Lemma vcom_sum_part b n A B rho d r r' a T w :
  is_rpart b (w dvar) = true -> clauses_forall (stuck_clauses a) T (is_rpart b) = true ->
  vcom_sum (S n) A B rho d r r' a T w =
  spart b RInl RInr (eval n (com (part_ty d (spart b A B)) r r' a (papp (var 1) (dvar 0)) (var 0))
    (econs (vout w) (econs (vtube (vout T)) rho)) dvar dvar).
Proof.
  intros Hw HT; destruct b; cbn [is_rpart spart] in *; cbn [vcom_sum];
    destruct (w dvar); cbn [is_rinl is_rinr] in Hw; try discriminate; rewrite HT; reflexivity.
Qed.

(** Where the base reads something at the stage, and the base and the
    tube at every consistent clause do not read injections into one
    part, [vcom_sum] reads the neutral composition of the readbacks of
    the parts, of the tube at the clauses and of the base, reflected at
    the sum at the target, when all are defined. *)
Lemma vcom_sum_stuck n A B rho d r r' a T w : w dvar <> RBot ->
  (is_rinl (w dvar) = true -> clauses_forall (stuck_clauses a) T is_rinl = false) ->
  (is_rinr (w dvar) = true -> clauses_forall (stuck_clauses a) T is_rinr = false) ->
  vcom_sum (S n) A B rho d r r' a T w =
  match readback_ty n A (venv dshift rho) (dup d),
        readback_ty n B (venv dshift rho) (dup d),
        rsys (stuck_clauses a) (fun C => readback n (TSum A B) (venv (face_mgu C) (venv dshift rho))
                                           (dcomp (face_mgu C) (dup d)) (vshift (face_mgu C) T)),
        readback n (TSum A B) rho (dscons r d) w with
  | Some A', Some B', Some Ts, Some b =>
      RNe (TSum A B) rho (dscons r' d) (com (TSum A' B') r r' (ccanon a) Ts b)
  | _, _, _, _ => RBot
  end.
Proof.
  intros Hb Hl Hr; cbn [vcom_sum]; destruct (w dvar) eqn:E; try contradiction; try reflexivity.
  - rewrite (Hl eq_refl); reflexivity.
  - rewrite (Hr eq_refl); reflexivity.
Qed.

(** * One composition at one stage *)

Section Sum.

Variables (A B : ty) (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta sigma : stage).

Let d := dcomp sigma delta.
Let E := cenv_shift dshift (cenv_shift sigma rho).
Let L := fun m => ceval (com (TSum A B) r r' a t b) rho delta m sigma.

(** The base at the stage, the tube, and [vcom_sum] at each fuel. *)
Let W := comp_shift sigma (ceval b rho delta).
Let Tc := ceval t E (dup d).
Let g := fun m => vcom_sum m A B (cat (cenv_shift sigma rho) m) d (dsubst d r) (dsubst d r')
  (csubst d a) (Tc m) (W m).

(** The environment of the composition at a part: the payloads of the
    base and of the tube as a path. *)
Let Ep := ccons (cout W) (ccons (cvtube (cout Tc)) (cenv_shift sigma rho)).

Hypothesis (G : cereg rho).

Let RW : creg W := creg_shift _ _ (creg_eval _ _ _ G).
Let RT : creg Tc := creg_eval _ _ _ (cereg_shift _ _ (cereg_shift _ _ G)).

(** Along a direction trivial at the stage, the composition reads its
    base. *)
Lemma rcof_com_sum_base : dim_eqb (dsubst d r) (dsubst d r') = true ->
  rcof L (fun m => W m dvar).
Proof.
  intros Hr; apply rcof_branch; [exact G |]; intros n; unfold ceval.
  rewrite eval_com_sum; cbv zeta; fold d; rewrite Hr; reflexivity.
Qed.

(** Along a direction not trivial at the stage, where the cofibration
    holds there, the composition reads its tube at the target. *)
Lemma rcof_com_sum_tube : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = true ->
  rcof L (fun m => Tc m (dscons (dsubst d r') dvar)).
Proof.
  intros Hr Ha; unfold L, Tc, ceval; split; intros [| n].
  - exists 0; exact I.
  - exists (S n); rewrite eval_com_sum; cbv zeta; fold d; rewrite Hr, Ha.
    apply (proj1 (fuel_mono n (S n) ltac:(lia))); [apply env_le_refl | apply seq_refl].
  - exists 0; exact I.
  - exists (S (S n)); rewrite eval_com_sum; cbv zeta; fold d; rewrite Hr, Ha.
    apply (proj1 (fuel_mono (S n) (S n) ltac:(lia))); [| apply seq_refl].
    exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ (cat_le rho (S n) (S (S n)) G ltac:(lia)))).
Qed.

(** Off the cofibration and along a direction not trivial there, the
    composition reads, up to the fuel, [vcom_sum]. *)
Lemma rcof_com_sum_off : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = false -> rcof L g.
Proof.
  intros Hr Ha; unfold L, g, Tc, W, ceval; split; intros m.
  - destruct m as [| n]; [exists 0; exact I |].
    exists (S n); rewrite eval_com_sum; cbv zeta; fold d; rewrite Hr, Ha.
    apply (proj1 (proj2 (proj2 (fuel_mono n (S n) ltac:(lia))))); [apply env_le_refl | apply seq_refl | |].
    + apply (proj1 (fuel_mono n (S n) ltac:(lia))); [apply env_le_refl | apply seq_refl].
    + apply vle_shift, (proj1 (fuel_mono n (S n) ltac:(lia))); [apply env_le_refl | apply seq_refl].
  - exists (S m); rewrite eval_com_sum; cbv zeta; fold d; rewrite Hr, Ha.
    pose proof (cat_le rho m (S m) G ltac:(lia)) as Hc.
    apply (proj1 (proj2 (proj2 (fuel_mono m m ltac:(lia))))); [exact (env_le_venv sigma _ _ Hc) | apply seq_refl | |].
    + apply (proj1 (fuel_mono m m ltac:(lia))); [| apply seq_refl].
      exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ Hc)).
    + apply vle_shift, (proj1 (fuel_mono m m ltac:(lia))); [exact Hc | apply seq_refl].
Qed.

Lemma g_le m m' : m <= m' -> rle (g m) (g m').
Proof.
  intros H; unfold g; apply vcom_sum_le; [exact H | | apply seq_refl | apply (proj1 RT), H | apply (proj1 RW), H].
  apply cat_le; [apply cereg_shift, G | exact H].
Qed.

(** The environment of [vcom_sum]'s composition at a part, at each
    fuel, and [Ep]. *)
Let Ev n := econs (vout (W n)) (econs (vtube (vout (Tc n))) (cat (cenv_shift sigma rho) n)).

Lemma Ev_le n n' : n <= n' -> env_le (Ev n) (Ev n').
Proof.
  intros H; apply env_le_econs; [apply vle_vout, (proj1 RW), H |].
  apply env_le_econs; [apply vle_vtube, vle_vout, (proj1 RT), H |].
  apply cat_le; [apply cereg_shift, G | exact H].
Qed.

Lemma Ep_Ev n : env_le (cat Ep n) (Ev n) /\ env_le (Ev n) (cat Ep n).
Proof. split; intros [| [| k]]; apply vle_refl. Qed.

(** Off the cofibration and along a direction not trivial there, where
    the base at the stage and the tube at every consistent clause read
    an injection into the part [b], the composition reads, up to the
    fuel, that injection of the composition at the part of the
    payloads. *)
Lemma rcof_com_sum_part bp : dim_eqb (dsubst d r) (dsubst d r') = false ->
  decide [] (csubst d a) = false -> cpart bp W ->
  (forall C, In C (stuck_clauses (csubst d a)) -> clause_ok C = true ->
     exists m, is_rpart bp (Tc m (dcomp dvar (face_mgu C))) = true) ->
  rcof L (fun m => spart bp RInl RInr
    (ceval (com (part_ty d (spart bp A B)) (dsubst d r) (dsubst d r') (csubst d a)
       (papp (var 1) (dvar 0)) (var 0)) Ep dvar m dvar)).
Proof.
  intros Hr Ha Hw HT.
  destruct (ev_forall (stuck_clauses (csubst d a)) (fun C n =>
    clause_ok C = true -> is_rpart bp (Tc n (dcomp dvar (face_mgu C))) = true)) as (m1 & H1).
  { intros C HC; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (HT C HC Ok) as (m & Hm); exists m; intros m' Hm' _.
    exact (rle_rpart _ _ _ (proj1 RT m m' Hm' _) Hm). }
  assert (Hw' : exists m0, is_rpart bp (W m0 dvar) = true) by (destruct bp; exact Hw).
  destruct Hw' as (m0 & H0).
  set (X := com (part_ty d (spart bp A B)) (dsubst d r) (dsubst d r') (csubst d a)
              (papp (var 1) (dvar 0)) (var 0)).
  assert (EM : forall n, Nat.max m0 m1 <= n -> g (S n) = spart bp RInl RInr (eval n X (Ev (S n)) dvar dvar)).
  { intros n Hn; unfold g; apply vcom_sum_part.
    - exact (rle_rpart _ _ _ (proj1 RW m0 (S n) ltac:(lia) dvar) H0).
    - unfold clauses_forall; apply forallb_forall; intros C HC.
      destruct (clause_ok C) eqn:Ok; [| reflexivity].
      exact (H1 (S n) ltac:(lia) C HC Ok). }
  eapply rcof_trans; [exact (rcof_com_sum_off Hr Ha) |].
  split; intros m; exists (S (Nat.max m (Nat.max m0 m1))).
  - eapply rle_trans; [apply (g_le m (S (Nat.max m (Nat.max m0 m1)))); lia |].
    rewrite EM by lia; destruct bp; cbn [spart rle]; unfold ceval;
      (apply (proj1 (fuel_mono (Nat.max m (Nat.max m0 m1)) (S (Nat.max m (Nat.max m0 m1))) ltac:(lia)));
        [| apply seq_refl]);
      exact (proj2 (Ep_Ev _)).
  - rewrite EM by lia; destruct bp; cbn [spart rle]; unfold ceval;
      (apply (proj1 (fuel_mono m (Nat.max m (Nat.max m0 m1)) ltac:(lia))); [| apply seq_refl]);
      exact (env_le_trans _ _ _ (proj1 (Ep_Ev m)) (Ev_le m (S (Nat.max m (Nat.max m0 m1))) ltac:(lia))).
Qed.

End Sum.
