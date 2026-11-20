(** The syntax that C5's evaluator writes, below a bound, for C5's
    consistency (part (c3b) of docs/plans/c5-cons.md): a code's
    composition (Evaluation.v's [vcom_el]) composes at Abstraction.v's
    [ty_abs] of the code's decoding, and values its slots by the
    decoding's [ty_parts]; both stay below a bound [m] that the
    decoding is below ([ty_nb_abs], [ty_parts_nb]), the slots naming
    the composition's direction. A code read back is pushed through its
    lifts ([unlift], [pushlift]); a composition at a sum or an
    identity type types its payloads by [part_ty] and [part_tm]; and
    the cofibration of a composition of pairs, Domain.v's [vidcof],
    stays below the bound of its direction and tube.

    Source: Written here, following C5's Abstraction.v and Domain.v,
    with ConsistencyBound.v's predicates.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianTarget Require Import SyntaxLaws Domain Abstraction ConsistencyBound ConsistencyClauses
  ConsistencyReadings.
Import ListNotations.

(** * Below a bound, at each former *)

Lemma dcut_lt k i : i < k -> dcut k i = dvar i.
Proof. intros h; unfold dcut; destruct (Nat.ltb_spec i k); [reflexivity | lia]. Qed.

(** The equations that the predicates unfold to. *)
Ltac nb_unfold := unfold ty_nb, tm_nb, cof_nb, gnb, dim_nb in *.

Lemma ty_nb_under k A : ty_nb (S k) A -> ty_dsubst (dup (dcut k)) A = A.
Proof. apply ty_nb_dup. Qed.
Lemma tm_nb_under k t : tm_nb (S k) t -> tm_dsubst (dup (dcut k)) t = t.
Proof. apply tm_nb_dup. Qed.
Lemma ty_nb_under_inv k A : ty_dsubst (dup (dcut k)) A = A -> ty_nb (S k) A.
Proof. apply ty_nb_dup. Qed.
Lemma tm_nb_under_inv k t : tm_dsubst (dup (dcut k)) t = t -> tm_nb (S k) t.
Proof. apply tm_nb_dup. Qed.

(** * Abstraction.v's abstraction *)

(** The number of dimension binders of a context of binders. *)
Fixpoint ndim (ctx : list bool) : nat :=
  match ctx with
  | [] => 0
  | true :: ctx => ndim ctx
  | false :: ctx => S (ndim ctx)
  end.

Lemma tm_nb_tslot ctx j : forall m, ndim ctx < m -> tm_nb m (tslot ctx j).
Proof.
  unfold tslot; induction ctx as [| [|] ctx IH]; intros m hm; simpl in hm |- *.
  - nb_unfold; simpl; rewrite (dcut_lt m 0 hm); reflexivity.
  - pose proof (tm_nb_ren m S _ (IH m hm)) as h; nb_unfold; simpl; rewrite h; reflexivity.
  - destruct m as [| m]; [lia |].
    pose proof (tm_nb_subst m (S m) _ dshift (IH m ltac:(lia)) (stage_nb_dshift m)) as h.
    unfold tm_dshift; nb_unfold; simpl; rewrite h, (dcut_lt (S m) 0 ltac:(lia)); reflexivity.
Qed.

Theorem ty_nb_abs A : forall ctx j m, ndim ctx < m -> ty_nb m A -> ty_nb m (ty_abs ctx j A).
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | l | t | | |
                 | A IHA B IHB | A IHA a0 a1];
    intros ctx j m hm h; simpl; try exact h.
  - nb_unfold; simpl in h |- *; injection h as h1 h2.
    rewrite (IHA ctx j m hm h1), (IHB (true :: ctx) _ m hm h2); reflexivity.
  - nb_unfold; simpl in h |- *; injection h as h1 h2.
    rewrite (IHA ctx j m hm h1), (IHB (true :: ctx) _ m hm h2); reflexivity.
  - simpl in h; unfold ty_nb, gnb in h; simpl in h; injection h as h1 h2 h3.
    pose proof (IHA (false :: ctx) j (S m) ltac:(simpl; lia) (ty_nb_under_inv m A h1)) as hA.
    pose proof (tm_nb_tslot ctx (j + length (ty_parts (false :: ctx) A)) m hm) as ht0.
    pose proof (tm_nb_tslot ctx (S (j + length (ty_parts (false :: ctx) A))) m hm) as ht1.
    apply ty_nb_under in hA; nb_unfold; simpl; rewrite hA, ht0, ht1; reflexivity.
  - unfold ty_nb, gnb in h; simpl in h; injection h as h1 h2 h3 h4.
    pose proof (tm_nb_tslot ctx (j + length (ty_parts ctx T)) m hm) as hs.
    nb_unfold; simpl; rewrite h1, (IHT ctx j m hm h2), hs, (IHB ctx _ m hm h4); reflexivity.
  - pose proof (tm_nb_tslot ctx j m hm) as hs; nb_unfold; simpl; rewrite hs; reflexivity.
  - nb_unfold; simpl in h |- *; injection h as h1 h2.
    rewrite (IHA ctx j m hm h1), (IHB ctx _ m hm h2); reflexivity.
  - unfold ty_nb, gnb in h; simpl in h; injection h as h1 h2 h3.
    pose proof (tm_nb_tslot ctx (j + length (ty_parts ctx A)) m hm) as ht0.
    pose proof (tm_nb_tslot ctx (S (j + length (ty_parts ctx A))) m hm) as ht1.
    nb_unfold; simpl; rewrite (IHA ctx j m hm h1), ht0, ht1; reflexivity.
Qed.

Lemma tm_nb_close ctx : forall m t, tm_nb (m + ndim ctx) t -> tm_nb m (close_ctx ctx t).
Proof.
  induction ctx as [| [|] ctx IH]; intros m t h; simpl in h |- *.
  - rewrite Nat.add_0_r in h; exact h.
  - apply IH; nb_unfold; simpl; rewrite h; reflexivity.
  - apply IH; rewrite Nat.add_succ_r in h; apply tm_nb_under in h; nb_unfold; simpl; rewrite h;
      reflexivity.
Qed.

Theorem ty_parts_nb A : forall ctx m, ty_nb (m + ndim ctx) A ->
  forall u, In u (ty_parts ctx A) -> tm_nb m u.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB | | l | t | | |
                 | A IHA B IHB | A IHA a0 a1];
    intros ctx m h u hu; simpl in hu; try contradiction; unfold ty_nb, gnb in h; simpl in h.
  - injection h as h1 h2; apply in_app_iff in hu as [hu | hu];
      [exact (IHA ctx m h1 u hu) | exact (IHB (true :: ctx) m h2 u hu)].
  - injection h as h1 h2; apply in_app_iff in hu as [hu | hu];
      [exact (IHA ctx m h1 u hu) | exact (IHB (true :: ctx) m h2 u hu)].
  - injection h as h1 h2 h3; apply in_app_iff in hu as [hu | [<- | [<- | []]]];
      [| apply tm_nb_close; exact h2 | apply tm_nb_close; exact h3].
    apply ty_nb_under_inv in h1; apply (IHA (false :: ctx) m); [simpl; rewrite Nat.add_succ_r |];
      assumption.
  - injection h as h1 h2 h3 h4; apply in_app_iff in hu as [hu | [<- | hu]];
      [exact (IHT ctx m h2 u hu) | apply tm_nb_close; exact h3 | exact (IHB ctx m h4 u hu)].
  - injection h as h1; destruct hu as [<- | []]; apply tm_nb_close; exact h1.
  - injection h as h1 h2; apply in_app_iff in hu as [hu | hu];
      [exact (IHA ctx m h1 u hu) | exact (IHB ctx m h2 u hu)].
  - injection h as h1 h2 h3; apply in_app_iff in hu as [hu | [<- | [<- | []]]];
      [exact (IHA ctx m h1 u hu) | apply tm_nb_close; exact h2 | apply tm_nb_close; exact h3].
Qed.

Lemma ty_parts_nth_nb k A j : ty_nb k A -> tm_nb k (nth j (ty_parts [] A) abort).
Proof.
  intros h; destruct (Nat.lt_ge_cases j (length (ty_parts [] A))) as [hj | hj].
  - apply (ty_parts_nb A [] k); [rewrite Nat.add_0_r; exact h | apply nth_In, hj].
  - rewrite nth_overflow by exact hj; reflexivity.
Qed.

(** * Codes read back *)

Lemma tm_nb_clift k t : tm_nb k (clift t) -> tm_nb k t.
Proof. nb_unfold; simpl; intros h; injection h; tauto. Qed.

Lemma tm_nb_clift_intro k t : tm_nb k t -> tm_nb k (clift t).
Proof. nb_unfold; intros h; simpl; rewrite h; reflexivity. Qed.

Lemma tm_nb_unlift t : forall k, tm_nb k t -> tm_nb k (unlift t).
Proof. induction t; intros k h; simpl; try exact h; apply IHt, tm_nb_clift, h. Qed.

Lemma tm_nb_nflift t : forall k, tm_nb k t -> tm_nb k (nflift t).
Proof.
  induction t; intros k h; cbn [nflift];
    try first [exact h | apply tm_nb_clift_intro; exact h | reflexivity].
  - unfold tm_nb, gnb in h; simpl in h; injection h as h1 h2 h3 h4.
    pose proof (IHt1 k h2) as e2; pose proof (IHt2 k h4) as e4; nb_unfold; simpl.
    rewrite h1, h3, e2, e4; reflexivity.
  - unfold tm_nb, gnb in h; simpl in h; injection h as h1 h2.
    pose proof (IHt1 k h1) as e1; pose proof (IHt2 k h2) as e2; nb_unfold; simpl.
    rewrite e1, e2; reflexivity.
  - unfold tm_nb, gnb in h; simpl in h; injection h as h1 h2.
    pose proof (IHt1 k h1) as e1; pose proof (IHt2 k h2) as e2; nb_unfold; simpl.
    rewrite e1, e2; reflexivity.
  - unfold tm_nb, gnb in h; simpl in h; injection h as h1 h2 h3.
    pose proof (IHt1 (S k) (tm_nb_under_inv k _ h1)) as e1; apply tm_nb_under in e1.
    nb_unfold; simpl; rewrite e1, h2, h3; reflexivity.
  - unfold tm_nb, gnb in h; simpl in h; injection h as h1 h2 h3 h4.
    pose proof (IHt1 k h2) as e2; pose proof (IHt3 k h4) as e4; nb_unfold; simpl.
    rewrite h1, e2, h3, e4; reflexivity.
  - unfold tm_nb, gnb in h; simpl in h; injection h as h1 h2.
    pose proof (IHt1 k h1) as e1; pose proof (IHt2 k h2) as e2; nb_unfold; simpl.
    rewrite e1, e2; reflexivity.
  - unfold tm_nb, gnb in h; simpl in h; injection h as h1 h2 h3.
    pose proof (IHt1 k h1) as e1; nb_unfold; simpl; rewrite e1, h2, h3; reflexivity.
Qed.

Lemma tm_nb_pushlift t : forall k, tm_nb k t -> tm_nb k (pushlift t).
Proof.
  induction t; intros k h; simpl; try exact h.
  apply tm_nb_nflift, IHt, tm_nb_clift, h.
Qed.

(** * Payloads of a composition *)

Lemma ty_nb_part_ty k d X : ty_nb (S k) (ty_dsubst (dup d) X) -> ty_nb (S k) (part_ty d X).
Proof. apply ty_nb_ren. Qed.

Lemma tm_nb_part_tm k d t : tm_nb (S k) (tm_dsubst (dup d) t) -> tm_nb (S k) (part_tm d t).
Proof. apply tm_nb_ren. Qed.

(** The cofibration of a composition of pairs. *)
Lemma cof_nb_vidcof k r r' Cs T cb :
  dim_nb k r -> dim_nb k r' -> (forall C, In C Cs -> clause_nb (S k) C) -> vnb (S k) T ->
  cof_nb k cb -> cof_nb k (vidcof r r' Cs T cb).
Proof.
  intros hr0 hr' hC hT hb; unfold vidcof.
  assert (hs : stage_nb (S k) k (dscons r' dvar))
    by exact (stage_nb_dscons k k r' dvar hr' (stage_nb_dvar k k (le_n k))).
  induction Cs as [| C Cs IH]; simpl; [apply cof_nb_cand; split; [apply cof_nb_ceq; split |]; assumption |].
  assert (hr : cof_nb k (fold_right _ (cand (ceq r r') cb) Cs))
    by (apply IH; intros C' h; apply hC; right; exact h).
  destruct (clause_ok C); [| exact hr].
  pose proof (hC C (or_introl eq_refl)) as hc.
  pose proof (hT (S k) (dcomp dvar (face_mgu C))
                (stage_nb_comp _ _ _ _ _ (face_mgu_nb (S k) C hc) (stage_nb_dvar _ _ (le_n _)))) as ht.
  destruct (T (dcomp dvar (face_mgu C))) as [| | | | | | | | | | c a |]; try exact hr.
  apply cof_nb_cor; split; [| exact hr]; apply cof_nb_cand; split;
    apply (cof_nb_subst (S k) k _ _); [apply cof_nb_conj, hc | exact hs | exact (proj1 ht) | exact hs].
Qed.

(** * Instances of a binder at a direction *)

Lemma dscons_dup_seq r d : seq (dcomp (dscons r dvar) (dup d)) (dscons r d).
Proof. intros [| i]; unfold dcomp, dup, dscons; simpl; [reflexivity |]; destruct (d i); reflexivity. Qed.

Lemma ty_nb_inst k A d r :
  ty_nb (S k) (ty_dsubst (dup d) A) -> dim_nb k r -> ty_nb k (ty_dsubst (dscons r d) A).
Proof.
  intros h hr; rewrite <- (ty_dsubst_ext A _ _ (dscons_dup_seq r d)); unfold dcomp; rewrite <- ty_dsubst_comp.
  exact (ty_nb_subst (S k) k _ _ h (stage_nb_dscons k k r dvar hr (stage_nb_dvar k k (le_n k)))).
Qed.

Lemma tm_nb_inst k t d r :
  tm_nb (S k) (tm_dsubst (dup d) t) -> dim_nb k r -> tm_nb k (tm_dsubst (dscons r d) t).
Proof.
  intros h hr; rewrite <- (tm_dsubst_ext t _ _ (dscons_dup_seq r d)); unfold dcomp; rewrite <- tm_dsubst_comp.
  exact (tm_nb_subst (S k) k _ _ h (stage_nb_dscons k k r dvar hr (stage_nb_dvar k k (le_n k)))).
Qed.
