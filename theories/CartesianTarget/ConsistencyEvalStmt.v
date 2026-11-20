(** The invariant of C5's evaluator below a bound, stated at a fuel,
    for C5's consistency (part (c3b) of docs/plans/c5-cons.md): one
    statement for each function of Evaluation.v's mutual block, as in
    EvalStageExt.v's [eval_vrel]. A term below [k] through its stage
    (ConsistencyBound.v's [tm_nb]), under an environment below [k]
    (ConsistencyReadings.v's [enb]), has a value below [k] ([nb_eval]);
    the operations on readings and values keep readings below [k]; and
    readback, at a type below [k] through its stage, of a value below
    [k] writes a term below [k] ([nb_readback]). A composition's type
    and tube are one higher, under its direction. [nb_at n] gathers the
    statements at the fuel [n]; at [0] they hold ([nb_at_0]), and the
    steps from [n] to [n + 1] are in the files that cite [nb_at].

    Source: Written here, following C5's EvalStageExt.v, whose
    statement it takes clause by clause.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import Evaluation ConsistencyBound ConsistencyReadings.

(** * The statements at a fuel *)

Section Fuel.

Variable n : nat.

Definition nb_eval : Prop := forall t rho delta k,
  enb k rho -> tm_nb k (tm_dsubst delta t) -> vnb k (eval n t rho delta).

Definition nb_com_el : Prop := forall ca c rho d r r' a T w k,
  rnb (S k) ca -> tm_nb (S k) (tm_dsubst (dup d) c) -> enb k rho -> dim_nb k r -> dim_nb k r' ->
  cof_nb k a -> vnb (S k) T -> vnb k w -> rnb k (vcom_el n ca c rho d r r' a T w).

Definition nb_com_sum : Prop := forall A B rho d r r' a T w k,
  ty_nb (S k) (ty_dsubst (dup d) (TSum A B)) -> enb k rho -> dim_nb k r -> dim_nb k r' ->
  cof_nb k a -> vnb (S k) T -> vnb k w -> rnb k (vcom_sum n A B rho d r r' a T w).

Definition nb_com_id : Prop := forall A a0 a1 rho d r r' a T w k,
  ty_nb (S k) (ty_dsubst (dup d) (TId A a0 a1)) -> enb k rho -> dim_nb k r -> dim_nb k r' ->
  cof_nb k a -> vnb (S k) T -> vnb k w -> rnb k (vcom_id n A a0 a1 rho d r r' a T w).

Definition nb_natrec : Prop := forall C s rho delta wz x k,
  ty_nb k (ty_dsubst delta C) -> tm_nb k (tm_dsubst delta s) -> enb k rho -> vnb k wz ->
  vnb k x -> rnb k (vnatrec n C s rho delta wz x).

Definition nb_emptyrec : Prop := forall C rho delta x k,
  ty_nb k (ty_dsubst delta C) -> enb k rho -> vnb k x -> rnb k (vemptyrec n C rho delta x).

Definition nb_sumrec : Prop := forall C l r rho delta x k,
  ty_nb k (ty_dsubst delta C) -> tm_nb k (tm_dsubst delta l) -> tm_nb k (tm_dsubst delta r) ->
  enb k rho -> vnb k x -> rnb k (vsumrec n C l r rho delta x).

Definition nb_idJ : Prop := forall A C c rho delta x k,
  ty_nb k (ty_dsubst delta A) -> ty_nb k (ty_dsubst delta C) -> tm_nb k (tm_dsubst delta c) ->
  enb k rho -> vnb k x -> rnb k (vidJ n A C c rho delta x).

Definition nb_unglue_at : Prop := forall a rho delta wf g k,
  cof_nb k (csubst delta a) -> enb k rho -> vnb k wf -> vnb k g ->
  vnb k (vunglue_at n a rho delta wf g).

Definition nb_app : Prop := forall f a k, rnb k f -> vnb k a -> rnb k (vapp n f a).

Definition nb_papp : Prop := forall p r k, rnb k p -> dim_nb k r -> rnb k (vpapp n p r).

Definition nb_if : Prop := forall C rho delta b w1 w2 k,
  ty_nb k (ty_dsubst delta C) -> enb k rho -> vnb k b -> vnb k w1 -> vnb k w2 ->
  rnb k (vif n C rho delta b w1 w2).

Definition nb_s1ind : Prop := forall C rho delta wb wl x k,
  ty_nb k (ty_dsubst delta C) -> enb k rho -> vnb k wb -> vnb k wl -> vnb k x ->
  rnb k (vs1ind n C rho delta wb wl x).

Definition nb_reflect : Prop := forall A rho delta e k,
  ty_nb k (ty_dsubst delta A) -> enb k rho -> tm_nb k e -> rnb k (reflect n A rho delta e).

Definition nb_fst : Prop := forall a k, rnb k a -> rnb k (vfst n a).

Definition nb_snd : Prop := forall a x k, rnb k a -> vnb k x -> rnb k (vsnd n a x).

Definition nb_unglue : Prop := forall a k, rnb k a -> rnb k (vunglue n a).

Definition nb_readback : Prop := forall A rho delta v k t,
  ty_nb k (ty_dsubst delta A) -> enb k rho -> vnb k v -> readback n A rho delta v = Some t ->
  tm_nb k t.

Definition nb_readback_ty : Prop := forall A rho delta k A',
  ty_nb k (ty_dsubst delta A) -> enb k rho -> readback_ty n A rho delta = Some A' -> ty_nb k A'.

Definition nb_readback_code : Prop := forall l A rho delta k t,
  ty_nb k (ty_dsubst delta A) -> enb k rho -> readback_code n l A rho delta = Some t -> tm_nb k t.

(** All of them at the fuel [n]. *)
Definition nb_at : Prop :=
  nb_eval /\ nb_com_el /\ nb_com_sum /\ nb_com_id /\ nb_natrec /\ nb_emptyrec /\ nb_sumrec /\
  nb_idJ /\ nb_unglue_at /\ nb_app /\ nb_papp /\ nb_if /\ nb_s1ind /\ nb_reflect /\ nb_fst /\
  nb_snd /\ nb_unglue /\ nb_readback /\ nb_readback_ty /\ nb_readback_code.

End Fuel.

(** * No fuel *)

Theorem nb_at_0 : nb_at 0.
Proof.
  repeat split; intros; simpl; try exact I; try discriminate; intros k' s _; exact I.
Qed.
