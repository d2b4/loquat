(** The readback of a lifted code at the universe above: where a code's
    decoding reads back at the level [l] to [x], the lift of that
    decoding ([ty_lift]) reads back at [S l] to [nflift x], with
    environments and stages below in the lift order of LiftOrder.v and
    twice the fuel; and so a value read back at the universe [TU l] has
    its lift ([rlift]) read back at [TU (S l)] to the [nflift] of its
    readback.

    Source: Written here, following C4's LiftReadback.v
    (CartesianUniverses), with the clauses of C5's new codes.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia Wf_nat.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianTarget Require Import Equivalences.
From Loquat.CartesianTarget Require Export LiftFuel.

(** * At a universe, from the readback of codes *)

(** Readback at [TU l] and at [TU (S l)] of a value and of its lift,
    from the readback of the codes it reads, one step lower. *)
Lemma readback_u_lift_of n m l rho rho' delta delta' v v' x :
  1 <= m ->
  (forall A rho rho' delta delta' x, env_lle rho rho' -> seq delta delta' ->
     readback_code (pred n) l A rho delta = Some x ->
     readback_code (pred m) (S l) (ty_lift A) rho' delta' = Some (nflift x)) ->
  vlle v v' -> readback n (TU l) rho delta v = Some x ->
  readback m (TU (S l)) rho' delta' (fun sigma => rlift (v' sigma)) = Some (nflift x).
Proof.
  intros Hm Hc Hv E; destruct n as [| n]; [discriminate |]; destruct m as [| m]; [lia |].
  simpl in E |- *; pose proof (Hv dvar) as Hv0.
  destruct (v dvar) as [e | | | | | | | A rho1 d1 | | | |]; simpl in Hv0;
    try (destruct (v' dvar); try contradiction; injection E as <-; reflexivity).
  - rewrite Hv0; injection E as <-; reflexivity.
  - destruct (v' dvar); try contradiction; destruct Hv0 as (<- & Hd1 & Hr1).
    exact (Hc _ _ _ _ _ _ Hr1 Hd1 E).
  - discriminate.
Qed.

(** * Codes *)

(** The system of the lifted codes at the faces of a Glue code. *)
Lemma rbsys_lift (rb rb' : list eqn -> option tm) es t :
  (forall e x, rb e = Some x -> rb' e = Some (nflift x)) -> rbsys rb es = Some t ->
  rbsys rb' es = Some (nflift t).
Proof.
  intros H; revert t; induction es as [| e es IH]; intros t E; simpl in E |- *;
    [now injection E as <- |].
  destruct (rb e) eqn:E1; [| discriminate]; destruct (rbsys rb es) eqn:E2; [| discriminate].
  injection E as <-; rewrite (H _ _ E1), (IH _ eq_refl); reflexivity.
Qed.

Theorem readback_code_lift n : forall m, 2 * n <= m ->
  forall l A rho rho' delta delta' x, env_lle rho rho' -> seq delta delta' ->
  readback_code n l A rho delta = Some x ->
  readback_code m (S l) (ty_lift A) rho' delta' = Some (nflift x).
Proof.
  induction n as [n IH] using lt_wf_ind; intros m Hm l A rho rho' delta delta' x Hr Hd E.
  destruct n as [| n]; [discriminate |]; destruct m as [| m]; [lia |].
  (* The variable [0] reflected at a type and at its lift. *)
  assert (Hvr : forall A rho rho' delta delta', env_lle rho rho' -> seq delta delta' ->
    vlle (fun sigma => reflect n A (venv sigma (renv S rho)) (dcomp sigma delta) (var 0))
         (fun sigma => reflect m (ty_lift A) (venv sigma (renv S rho')) (dcomp sigma delta')
                         (var 0))).
  { intros A0 r0 r0' d0 d0' Hr0 Hd0 sigma; apply reflect_lle;
      [lia | apply tlle_lift | apply env_lle_venv, env_lle_renv, Hr0
      | apply dcomp_seq; [apply seq_refl | exact Hd0]]. }
  destruct A as [| A B | A B | A a0 a1 | c T f B | | j | c | | | | A B | A a0 a1]; simpl in E |- *.
  - injection E as <-; reflexivity.
  - destruct (readback_code n l A rho delta) as [a |] eqn:E1; [| discriminate].
    destruct (readback_code n l B _ delta) as [b |] eqn:E2; [| discriminate].
    injection E as <-.
    rewrite (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _ Hr Hd E1).
    rewrite (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _
      (env_lle_econs _ _ _ _ (Hvr _ _ _ _ _ Hr Hd) (env_lle_renv _ _ _ Hr)) Hd E2).
    reflexivity.
  - destruct (readback_code n l A rho delta) as [a |] eqn:E1; [| discriminate].
    destruct (readback_code n l B _ delta) as [b |] eqn:E2; [| discriminate].
    injection E as <-.
    rewrite (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _ Hr Hd E1).
    rewrite (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _
      (env_lle_econs _ _ _ _ (Hvr _ _ _ _ _ Hr Hd) (env_lle_renv _ _ _ Hr)) Hd E2).
    reflexivity.
  - destruct (readback_code n l A _ _) as [a |] eqn:E1; [| discriminate].
    destruct (readback n A rho _ (eval n a0 rho delta)) as [t0 |] eqn:E2; [| discriminate].
    destruct (readback n A rho _ (eval n a1 rho delta)) as [t1 |] eqn:E3; [| discriminate].
    injection E as <-.
    assert (Hs : seq (dscons (dvar 0) (dcomp dshift delta))
                   (dscons (dvar 0) (dcomp dshift delta')))
      by exact (dscons_seq _ _ _ (dcomp_seq _ _ _ _ (seq_refl _) Hd)).
    rewrite (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _ (env_lle_venv _ _ _ Hr) Hs E1).
    rewrite (readback_lle n m A (ty_lift A) _ _ _ _ _ _ _ ltac:(lia) (tlle_lift _) Hr
      (dscons_seq _ _ _ Hd) (eval_lle n m _ _ _ _ _ ltac:(lia) Hr Hd) E2).
    rewrite (readback_lle n m A (ty_lift A) _ _ _ _ _ _ _ ltac:(lia) (tlle_lift _) Hr
      (dscons_seq _ _ _ Hd) (eval_lle n m _ _ _ _ _ ltac:(lia) Hr Hd) E3).
    reflexivity.
  - rewrite (csubst_ext _ _ c Hd) in E; destruct (decide _ _);
      [exact (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _ Hr Hd E) |].
    destruct (rbsys (fun e => readback_code _ _ _ _ _) _) as [t |] eqn:E0; [| discriminate].
    destruct (rbsys (fun e => readback _ _ _ _ _) _) as [s |] eqn:E2; [| discriminate].
    destruct (readback_code n l B rho delta) as [b |] eqn:E1; [| discriminate].
    pose proof (fun e => env_lle_venv (face_mgu e) _ _ Hr) as Hr'.
    pose proof (fun e => dcomp_seq _ (face_mgu e) _ _ (seq_refl _) Hd) as Hd'.
    rewrite (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _ Hr Hd E1).
    rewrite (rbsys_lift _ _ _ _ (fun e x =>
      IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ x (Hr' e) (Hd' e)) E0).
    rewrite (rbsys_mono _ _ _ _ (fun e x => readback_lle n m (equiv T B)
      (equiv (ty_lift T) (ty_lift B)) _ _ _ _ _ _ x ltac:(lia)
      (or_intror (eq_sym (ty_lift_equiv T B))) (Hr' e) (Hd' e) (eval_lle n m f _ _ _ _ ltac:(lia) (Hr' e) (Hd' e))) E2).
    injection E as <-; reflexivity.
  - injection E as <-; reflexivity.
  - injection E as <-; reflexivity.
  - destruct m as [| m]; [lia |].
    change (eval (S m) (clift c) rho' delta')
      with (fun sigma => rlift (eval m c rho' delta' sigma)).
    apply (readback_u_lift_of n (S m) l rho rho' delta delta' (eval n c rho delta)
      (eval m c rho' delta') x); [lia | | | exact E].
    + intros A rho0 rho0' d0 d0' x0 Hr0 Hd0 E0; destruct n as [| n]; [discriminate |].
      exact (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _ Hr0 Hd0 E0).
    + apply eval_lle; [lia | exact Hr | exact Hd].
  - injection E as <-; reflexivity.
  - injection E as <-; reflexivity.
  - injection E as <-; reflexivity.
  - destruct (readback_code n l A rho delta) as [a |] eqn:E1; [| discriminate].
    destruct (readback_code n l B rho delta) as [b |] eqn:E2; [| discriminate].
    injection E as <-.
    rewrite (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _ Hr Hd E1),
      (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _ Hr Hd E2).
    reflexivity.
  - destruct (readback_code n l A rho delta) as [a |] eqn:E1; [| discriminate].
    destruct (readback n A rho delta (eval n a0 rho delta)) as [t0 |] eqn:E2; [| discriminate].
    destruct (readback n A rho delta (eval n a1 rho delta)) as [t1 |] eqn:E3; [| discriminate].
    injection E as <-.
    rewrite (IH n ltac:(lia) m ltac:(lia) _ _ _ _ _ _ _ Hr Hd E1).
    rewrite (readback_lle n m A (ty_lift A) _ _ _ _ _ _ _ ltac:(lia) (tlle_lift _) Hr
      Hd (eval_lle n m _ _ _ _ _ ltac:(lia) Hr Hd) E2).
    rewrite (readback_lle n m A (ty_lift A) _ _ _ _ _ _ _ ltac:(lia) (tlle_lift _) Hr
      Hd (eval_lle n m _ _ _ _ _ ltac:(lia) Hr Hd) E3).
    reflexivity.
Qed.

(** * At a universe *)

Corollary readback_u_lift n m l rho rho' delta delta' v v' x : 2 * n <= m ->
  env_lle rho rho' -> seq delta delta' -> vlle v v' ->
  readback n (TU l) rho delta v = Some x ->
  readback m (TU (S l)) rho' delta' (fun sigma => rlift (v' sigma)) = Some (nflift x).
Proof.
  intros Hm Hr Hd Hv E; destruct n as [| n]; [discriminate |].
  apply (readback_u_lift_of (S n) m l rho rho' delta delta' v v' x); [lia | | exact Hv | exact E].
  intros A rho0 rho0' d0 d0' x0 Hr0 Hd0 E0; simpl in E0.
  exact (readback_code_lift n (pred m) ltac:(lia) _ _ _ _ _ _ _ Hr0 Hd0 E0).
Qed.

(** * Examples *)

(** A code of a function type and its lift, read back at their
    universes. *)
Example readback_code_lift_pi n l a b rho delta x :
  readback_code n l (TPi (TEl a) (TEl b)) rho delta = Some x ->
  readback_code (2 * n) (S l) (TPi (TEl (clift a)) (TEl (clift b))) rho delta = Some (nflift x).
Proof.
  apply (readback_code_lift n (2 * n) ltac:(lia) l (TPi (TEl a) (TEl b)));
    [apply env_lle_refl | apply seq_refl].
Qed.
