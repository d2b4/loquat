(** Steps of the invariant of C5's evaluator below a bound, for C5's
    consistency (part (c3b) of docs/plans/c5-cons.md): from the
    statements of ConsistencyEvalStmt.v at a fuel [n] ([nb_at n]), those
    at [n + 1] of the eliminators [if], [natrec], [emptyrec], [sumrec],
    [idJ] and [s1ind]. A constructor runs its branch, evaluated at [n];
    a composition at the circle evaluates [s1ind_com]; a neutral is
    reflected at the motive, its motive and branches read back at [n]
    under variables reflected at their types, so the neutral written
    is below [k] when its parts are.

    Source: Written here, following C5's EvalStageExt.v, whose cases of
    these functions it takes.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Import Evaluation IdentityLaws ConsistencyBound
  ConsistencyReadings ConsistencyEvalSyntax ConsistencyEvalStmt ConsistencyEvalSmall.

(** * The neutral eliminations below a bound *)

(** An elimination is below [k] when its parts are; the loop branch of
    [s1ind] one higher, under its dimension binder. *)
Lemma tm_nb_tif k C e t1 t2 :
  ty_nb k C -> tm_nb k e -> tm_nb k t1 -> tm_nb k t2 -> tm_nb k (tif C e t1 t2).
Proof. unfold ty_nb, tm_nb, gnb; simpl; intros -> -> -> ->; reflexivity. Qed.
Lemma tm_nb_natrec k C z s e :
  ty_nb k C -> tm_nb k z -> tm_nb k s -> tm_nb k e -> tm_nb k (natrec C z s e).
Proof. unfold ty_nb, tm_nb, gnb; simpl; intros -> -> -> ->; reflexivity. Qed.
Lemma tm_nb_emptyrec k C e : ty_nb k C -> tm_nb k e -> tm_nb k (emptyrec C e).
Proof. unfold ty_nb, tm_nb, gnb; simpl; intros -> ->; reflexivity. Qed.
Lemma tm_nb_sumrec k C l r e :
  ty_nb k C -> tm_nb k l -> tm_nb k r -> tm_nb k e -> tm_nb k (sumrec C l r e).
Proof. unfold ty_nb, tm_nb, gnb; simpl; intros -> -> -> ->; reflexivity. Qed.
Lemma tm_nb_idJ k A C c e :
  ty_nb k A -> ty_nb k C -> tm_nb k c -> tm_nb k e -> tm_nb k (idJ A C c e).
Proof. unfold ty_nb, tm_nb, gnb; simpl; intros -> -> -> ->; reflexivity. Qed.
Lemma tm_nb_s1ind k C b l e :
  ty_nb k C -> tm_nb k b -> tm_nb (S k) l -> tm_nb k e -> tm_nb k (s1ind C b l e).
Proof.
  intros hC hb hl he; pose proof (tm_nb_under k l hl) as h.
  unfold ty_nb, tm_nb, gnb in *; simpl; rewrite hC, hb, he, h; reflexivity.
Qed.

(** The term [idJ] computes to at a pair, the type of its motive's
    variable, and the term [s1ind] computes to at a composition, are
    below [k] when their parts are. *)
Lemma tm_nb_idJ_pair k A C c a p :
  ty_nb k A -> ty_nb k C -> tm_nb k c -> cof_nb k a -> tm_nb k p -> tm_nb k (idJ_pair A C c a p).
Proof.
  unfold ty_nb, tm_nb, cof_nb, gnb; rewrite tm_dsubst_idJ_pair; intros -> -> -> -> ->; reflexivity.
Qed.

Lemma ty_nb_singleton k A a : ty_nb k A -> tm_nb k a -> ty_nb k (Typing.singleton A a).
Proof.
  intros hA ha; pose proof (ty_nb_ren k S A hA) as h1; pose proof (tm_nb_ren k S a ha) as h2.
  unfold Typing.singleton, ty_nb, tm_nb, gnb in *; simpl; rewrite hA, h1, h2; reflexivity.
Qed.

Lemma tm_nb_s1ind_com k C r r' a :
  ty_nb k C -> dim_nb k r -> dim_nb k r' -> cof_nb k a ->
  tm_nb k (s1ind_com (ty_ren (up_ren (fun j => 4 + j)) C) (var 2) (papp (var 3) (dvar 0)) r r' a
             (papp (var 1) (dvar 0)) (var 0)).
Proof.
  intros hC hr hr' ha; pose proof (ty_nb_ren k (up_ren (fun j => 4 + j)) C hC) as h.
  unfold ty_nb, tm_nb, cof_nb, dim_nb, gnb in *; rewrite tm_dsubst_s1ind_com, h, hr, hr', ha.
  reflexivity.
Qed.

(** A type or term below [k] through a stage is below [k'] through that
    stage followed by one from [k] to [k']. *)
Lemma ty_nb_dcomp k k' s delta C :
  ty_nb k (ty_dsubst delta C) -> stage_nb k k' s -> ty_nb k' (ty_dsubst (dcomp s delta) C).
Proof. intros h hs; unfold dcomp; rewrite <- ty_dsubst_comp; exact (ty_nb_subst k k' _ s h hs). Qed.
Lemma tm_nb_dcomp k k' s delta t :
  tm_nb k (tm_dsubst delta t) -> stage_nb k k' s -> tm_nb k' (tm_dsubst (dcomp s delta) t).
Proof. intros h hs; unfold dcomp; rewrite <- tm_dsubst_comp; exact (tm_nb_subst k k' _ s h hs). Qed.

(** Case on each readback in the goal, naming its equation. *)
Ltac nb_reads :=
  repeat match goal with
  | |- context [readback_ty ?n ?C ?r ?d] =>
      let E := fresh "E" in destruct (readback_ty n C r d) eqn:E; [| exact I]
  | |- context [readback ?n ?C ?r ?d ?v] =>
      let E := fresh "E" in destruct (readback n C r d v) eqn:E; [| exact I]
  end.

(** Discharge the bounds of environments built from bounded values and
    constants. *)
Ltac nb_auto := unfold vvar0, vtrue, vfalse, vzero, vbase in *;
  repeat first [assumption | reflexivity | apply enb_econs | apply enb_renv | apply vnb_const
               | apply vnb_pred | apply vnb_out | apply vnb_idpath].

(** * The steps *)

Theorem nb_if_step n : nb_at n -> nb_if (S n).
Proof.
  intros H; nb_destruct H; intros C rho delta b w1 w2 k hC hr hb h1 h2; simpl.
  pose proof (vnb_at k b hb) as hb0.
  destruct (b dvar) as [e | | | | | | | | | | |]; try exact I; try reflexivity.
  simpl in hb0.
  destruct e; try (exact (vnb_at k _ h1)); try (exact (vnb_at k _ h2)).
  all: nb_reads.
  all: apply Hre; [exact hC | apply enb_econs; assumption |].
  all: apply tm_nb_tif; [refine (Hrt _ _ _ _ _ hC _ E) | exact hb0
                         | refine (Hrb _ _ _ _ _ _ hC _ _ E0) | refine (Hrb _ _ _ _ _ _ hC _ _ E1)].
  all: nb_auto.
Qed.

Theorem nb_emptyrec_step n : nb_at n -> nb_emptyrec (S n).
Proof.
  intros H; nb_destruct H; intros C rho delta x k hC hr hx; simpl.
  pose proof (vnb_at k x hx) as hx0.
  destruct (x dvar) as [e | | | | | | | | | | |]; try exact I; try reflexivity.
  simpl in hx0; nb_reads.
  apply Hre; [exact hC | apply enb_econs; assumption |].
  apply tm_nb_emptyrec; [refine (Hrt _ _ _ _ _ hC _ E) | exact hx0]; nb_auto.
Qed.

Theorem nb_natrec_step n : nb_at n -> nb_natrec (S n).
Proof.
  intros H; nb_destruct H; intros C s rho delta wz x k hC hs hr hz hx; simpl.
  pose proof (vnb_at k x hx) as hx0.
  destruct (x dvar) as [e | | | | | | | | | | |]; try exact I; try reflexivity.
  simpl in hx0.
  destruct e; try (exact (vnb_at k _ hz)).
  all: try solve [apply vnb_at, Hev; [| exact hs]; apply enb_econs; [| nb_auto];
       intros k' sg hsg; apply Hnr;
       [eapply ty_nb_dcomp; eassumption | eapply tm_nb_dcomp; eassumption
       | apply (enb_venv k); assumption | apply (vnb_shift k); assumption
       | apply (vnb_shift k); [apply vnb_pred |]; assumption]].
  all: nb_reads.
  all: apply Hre; [exact hC | apply enb_econs; assumption |].
  all: apply tm_nb_natrec; [refine (Hrt _ _ _ _ _ hC _ E) | refine (Hrb _ _ _ _ _ _ hC _ _ E0)
                           | refine (Hrb _ _ _ _ _ _ hC _ _ E1) | exact hx0]; nb_auto.
  all: apply Hev; [nb_auto | exact hs].
  all: intros k' sg hsg; apply Hre;
    [eapply ty_nb_dcomp; eassumption | apply (enb_venv k); nb_auto | reflexivity].
Qed.

Theorem nb_sumrec_step n : nb_at n -> nb_sumrec (S n).
Proof.
  intros H; nb_destruct H; intros C l r rho delta x k hC hl hrr hr hx; simpl.
  pose proof (vnb_at k x hx) as hx0.
  destruct (x dvar) as [| X rho1 delta1 e | | | | | | | | | |]; try exact I; try reflexivity.
  2, 3: apply vnb_at, Hev; nb_auto.
  destruct X as [| | | | | | | | | | | A1 A2 |]; try exact I; try reflexivity.
  destruct hx0 as (hA & hr1 & he); change (enb k rho1) in hr1.
  pose proof hA as hA'; nb_parts hA'.
  nb_reads.
  apply Hre; [exact hC | apply enb_econs; assumption |].
  apply tm_nb_sumrec; [refine (Hrt _ _ _ _ _ hC _ E) | refine (Hrb _ _ _ _ _ _ hC _ _ E0)
                      | refine (Hrb _ _ _ _ _ _ hC _ _ E1) | exact he]; nb_auto.
  change (ty_nb k (ty_dsubst delta1 A2)) in H; change (ty_nb k (ty_dsubst delta1 A1)) in H0.
  all: try (apply Hev; [apply enb_econs; [| apply enb_renv; exact hr] | assumption]).
  all: intros k' sg hsg; simpl; apply Hre; [eapply ty_nb_dcomp; eassumption
       | apply (enb_venv k); [apply enb_renv |]; assumption | reflexivity].
Qed.

Theorem nb_idJ_step n : nb_at n -> nb_idJ (S n).
Proof.
  intros H; nb_destruct H; intros A C c rho delta x k hA hC hc hr hx; simpl.
  pose proof (vnb_at k x hx) as hx0.
  destruct (x dvar) as [| X rho1 delta1 e | | | | | | | | | a p |]; try exact I; try reflexivity.
  2: { destruct hx0 as (ha & hp); apply vnb_at, Hev;
       [apply enb_econs; [apply vnb_idpath |]; assumption |].
       rewrite tm_dsubst_id; apply tm_nb_idJ_pair; try apply ty_nb_ren; try apply tm_nb_ren;
       try assumption; reflexivity. }
  destruct X as [| | | | | | | | | | | | X a0 a1]; try exact I; try reflexivity.
  destruct hx0 as (hX & hr1 & he); change (enb k rho1) in hr1.
  pose proof hX as hX'; nb_parts hX'.
  nb_reads.
  change (tm_nb k (tm_dsubst delta1 a1)) in H; change (tm_nb k (tm_dsubst delta1 a0)) in H0.
  apply Hre; [exact hC | apply enb_econs; [| exact hr] |].
  { intros k' sg hsg; split; [apply (Hev _ _ _ k); assumption | apply hx, hsg]. }
  apply tm_nb_idJ; [refine (Hrt _ _ _ _ _ hA _ E) | refine (Hrt _ _ _ _ _ hC _ E0)
                   | refine (Hrb _ _ _ _ _ _ hC _ _ E1) | exact he]; nb_auto.
  - intros k' sg hsg; apply Hre; [| apply (enb_venv k); [apply enb_econs; [apply vnb_ren, Hev |
      apply enb_renv] |] | reflexivity]; try assumption.
    eapply ty_nb_dcomp; [| eassumption]; rewrite ty_dsubst_id.
    apply ty_nb_singleton; [apply ty_nb_ren; assumption | reflexivity].
  - apply Hev; [apply enb_econs; [apply Hev |] | reflexivity]; assumption.
  - apply Hev; assumption.
Qed.

Theorem nb_s1ind_step n : nb_at n -> nb_s1ind (S n).
Proof.
  intros H; nb_destruct H; intros C rho delta wb wl x k hC hr hb hl hx; simpl.
  pose proof (vnb_at k x hx) as hx0.
  destruct (x dvar) as [e | | | | | | r r' a t u | | | | |]; try exact I; try reflexivity.
  2: { destruct hx0 as (h1 & h2 & ha & ht & hu); apply vnb_at, Hev.
       - apply enb_econs; [exact hu |]; apply enb_econs; [apply vnb_tube; exact ht |].
         apply enb_econs; [exact hb |]; apply enb_econs; assumption.
       - rewrite tm_dsubst_id; apply tm_nb_s1ind_com; assumption. }
  simpl in hx0; destruct e; try exact (vnb_at k _ hb).
  all: lazymatch goal with hx0 : tm_nb _ (tloop ?d) |- _ => destruct d as [| | j] | _ => idtac end.
  all: try solve [apply Hpa; [apply vnb_at, hl |];
                  unfold tm_nb, dim_nb, gnb in *; simpl in hx0; injection hx0; tauto].
  all: nb_reads.
  all: apply Hre; [exact hC | apply enb_econs; assumption |].
  all: apply tm_nb_s1ind; [refine (Hrt _ _ _ _ _ hC _ E) | refine (Hrb _ _ _ _ _ _ hC _ _ E0)
                          | refine (Hrb _ _ _ _ (S k) _ _ _ _ E1) | exact hx0]; nb_auto.
  all: try (eapply ty_nb_dcomp; [exact hC | apply stage_nb_dshift]).
  all: try apply vnb_loop0.
  all: try (apply (enb_venv k); [exact hr | apply stage_nb_dshift]).
  all: intros k' sg hsg; apply Hpa;
    [apply hl; exact (stage_nb_comp _ _ _ _ _ (stage_nb_dshift k) hsg) | apply hsg; lia].
Qed.
