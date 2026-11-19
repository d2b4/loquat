(** Names below a bound, the first part of the invariant that C5's
    normalization of a closed term that names no dimension writes a
    normal form that names none (part (c3a) of docs/plans/c5-cons.md).
    A dimension, cofibration, type or term names only dimensions below
    [k] when the substitution [dcut k], the identity below [k] and [0]
    above, fixes it ([gnb], for any action of substitutions with an
    extensionality, a composition and an identity law). So two
    substitutions that agree below [k] act alike on it ([gnb_agree]),
    a substitution that sends the names below [k] to names below [k']
    takes it below [k'] ([gnb_subst]), a binder adds one to the bound
    ([gnb_dup]), and below [0] is [ConsistencyNames.v]'s [tm_dfree]
    ([tm_nb_dfree]). ConsistencyClauses.v, ConsistencyReadings.v and
    ConsistencyStuck.v take the predicates to clauses, readings and
    stuck compositions.

    Source: Written here, following C5's ConsistencyNames.v and
    DimStability.v, whose dimension substitution it takes at the cut.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianTarget Require Import SyntaxLaws Domain ConsistencyNames ConsistencyCof.

(** * The cut at a bound *)

(** The identity below [k] and [0] above. *)
Definition dcut (k : nat) : stage := fun i => if i <? k then dvar i else d0.

(** [dim_nb k r]: [r] is a constant or a name below [k]. *)
Definition dim_nb (k : nat) (r : dim) : Prop := dsubst (dcut k) r = r.

Lemma dim_nb_iff k r : dim_nb k r <-> match r with dvar j => j < k | _ => True end.
Proof.
  unfold dim_nb, dcut; destruct r as [| | j]; simpl; [tauto | tauto |].
  destruct (Nat.ltb_spec j k); split; intros h; try discriminate; tauto || lia.
Qed.

(** [stage_nb k k' s]: [s] sends the names below [k] to constants or
    names below [k']. *)
Definition stage_nb (k k' : nat) (s : stage) : Prop := forall i, i < k -> dim_nb k' (s i).

Lemma stage_nb_dvar k k' : k <= k' -> stage_nb k k' dvar.
Proof. intros h i hi; apply dim_nb_iff; lia. Qed.

Lemma stage_nb_mono k0 k k' k'' s :
  k0 <= k -> k' <= k'' -> stage_nb k k' s -> stage_nb k0 k'' s.
Proof.
  intros h0 h1 hs i hi; specialize (hs i ltac:(lia)); apply dim_nb_iff in hs; apply dim_nb_iff.
  destruct (s i); lia.
Qed.

Lemma dim_nb_subst k k' r s : dim_nb k r -> stage_nb k k' s -> dim_nb k' (dsubst s r).
Proof.
  intros hr hs; apply dim_nb_iff in hr; destruct r as [| | j]; simpl; [reflexivity | reflexivity |].
  exact (hs j hr).
Qed.

Lemma stage_nb_comp k k' k'' s t :
  stage_nb k k' s -> stage_nb k' k'' t -> stage_nb k k'' (dcomp t s).
Proof. intros hs ht i hi; exact (dim_nb_subst _ _ _ _ (hs i hi) ht). Qed.

Lemma stage_nb_dshift k : stage_nb k (S k) dshift.
Proof. intros i hi; unfold dshift; apply dim_nb_iff; lia. Qed.

Lemma stage_nb_dscons k k' r s :
  dim_nb k' r -> stage_nb k k' s -> stage_nb (S k) k' (dscons r s).
Proof. intros hr hs [| i] hi; [exact hr | exact (hs i ltac:(lia))]. Qed.

Lemma stage_nb_dup k k' s : stage_nb k k' s -> stage_nb (S k) (S k') (dup s).
Proof.
  intros hs; apply stage_nb_dscons; [apply dim_nb_iff; lia |].
  intros i hi; exact (dim_nb_subst _ _ _ _ (hs i hi) (stage_nb_dshift k')).
Qed.

(** Under a binder, the cut is the cut one higher. *)
Lemma dcut_up k : seq (dup (dcut k)) (dcut (S k)).
Proof.
  intros [| i]; unfold dup, dcut, dscons; [reflexivity |].
  destruct (Nat.ltb_spec i k), (Nat.ltb_spec (S i) (S k)); simpl; try reflexivity; lia.
Qed.

(** * Names below a bound, for any action of substitutions *)

Section Bound.

Context {X : Type} (act : stage -> X -> X)
  (act_ext : forall s s' x, seq s s' -> act s x = act s' x)
  (act_comp : forall s t x, act s (act t x) = act (dcomp s t) x)
  (act_id : forall x, act dvar x = x).

Definition gnb (k : nat) (x : X) : Prop := act (dcut k) x = x.

(** Substitutions that agree below [k] act alike. *)
Lemma gnb_agree k x s s' : gnb k x -> (forall i, i < k -> s i = s' i) -> act s x = act s' x.
Proof using act_ext act_comp.
  unfold gnb; intros h hs; rewrite <- h, !act_comp; apply act_ext; intros i.
  unfold dcomp, dcut; destruct (Nat.ltb_spec i k); simpl; [apply hs; assumption | reflexivity].
Qed.

Lemma gnb_subst k k' x s : gnb k x -> stage_nb k k' s -> gnb k' (act s x).
Proof using act_ext act_comp.
  unfold gnb at 2; rewrite act_comp; intros h hs.
  apply (gnb_agree k x _ _ h); intros i hi; exact (hs i hi).
Qed.

Lemma gnb_mono k k' x : k <= k' -> gnb k x -> gnb k' x.
Proof using act_ext act_comp act_id.
  intros h hx; rewrite <- (act_id x); exact (gnb_subst k k' x dvar hx (stage_nb_dvar k k' h)).
Qed.

(** Below [0], every substitution fixes it. *)
Lemma gnb_zero x : gnb 0 x <-> forall s, act s x = x.
Proof using act_ext act_comp act_id.
  split; [| intros h; apply h].
  intros h s; rewrite <- (act_id x) at 2; apply (gnb_agree 0 x s dvar h); lia.
Qed.

(** Under a binder, one higher. *)
Lemma gnb_dup k x : gnb (S k) x <-> act (dup (dcut k)) x = x.
Proof using act_ext.
  unfold gnb; rewrite (act_ext _ _ x (dcut_up k)); tauto.
Qed.

End Bound.

(** * Instances *)

Definition cof_nb := gnb csubst.
Definition ty_nb := gnb ty_dsubst.
Definition tm_nb := gnb tm_dsubst.

Lemma cof_act_ext s s' a : seq s s' -> csubst s a = csubst s' a.
Proof. apply csubst_ext. Qed.
Lemma cof_act_comp s t a : csubst s (csubst t a) = csubst (dcomp s t) a.
Proof. apply csubst_comp. Qed.
Lemma ty_act_ext s s' A : seq s s' -> ty_dsubst s A = ty_dsubst s' A.
Proof. apply ty_dsubst_ext. Qed.
Lemma ty_act_comp s t A : ty_dsubst s (ty_dsubst t A) = ty_dsubst (dcomp s t) A.
Proof. apply ty_dsubst_comp. Qed.
Lemma tm_act_ext s s' u : seq s s' -> tm_dsubst s u = tm_dsubst s' u.
Proof. apply tm_dsubst_ext. Qed.
Lemma tm_act_comp s t u : tm_dsubst s (tm_dsubst t u) = tm_dsubst (dcomp s t) u.
Proof. apply tm_dsubst_comp. Qed.

Definition cof_nb_agree := gnb_agree csubst cof_act_ext cof_act_comp.
Definition cof_nb_subst := gnb_subst csubst cof_act_ext cof_act_comp.
Definition cof_nb_mono := gnb_mono csubst cof_act_ext cof_act_comp csubst_id.
Definition cof_nb_dup := gnb_dup csubst cof_act_ext.
Definition ty_nb_agree := gnb_agree ty_dsubst ty_act_ext ty_act_comp.
Definition ty_nb_subst := gnb_subst ty_dsubst ty_act_ext ty_act_comp.
Definition ty_nb_mono := gnb_mono ty_dsubst ty_act_ext ty_act_comp ty_dsubst_id.
Definition ty_nb_dup := gnb_dup ty_dsubst ty_act_ext.
Definition tm_nb_agree := gnb_agree tm_dsubst tm_act_ext tm_act_comp.
Definition tm_nb_subst := gnb_subst tm_dsubst tm_act_ext tm_act_comp.
Definition tm_nb_mono := gnb_mono tm_dsubst tm_act_ext tm_act_comp tm_dsubst_id.
Definition tm_nb_dup := gnb_dup tm_dsubst tm_act_ext.

Lemma dim_nb_mono k k' r : k <= k' -> dim_nb k r -> dim_nb k' r.
Proof. intros h hr; apply dim_nb_iff in hr; apply dim_nb_iff; destruct r; lia. Qed.

(** Below [0] is naming no dimension. *)
Lemma tm_nb_dfree t : tm_nb 0 t <-> tm_dfree t.
Proof. exact (gnb_zero tm_dsubst tm_act_ext tm_act_comp tm_dsubst_id t). Qed.

Lemma ty_nb_dfree A : ty_nb 0 A <-> ty_dfree A.
Proof. exact (gnb_zero ty_dsubst ty_act_ext ty_act_comp ty_dsubst_id A). Qed.

Lemma cof_nb_dfree a : cof_nb 0 a <-> cof_dfree a.
Proof. exact (gnb_zero csubst cof_act_ext cof_act_comp csubst_id a). Qed.
