(** Readings below a bound, for C5's consistency (part (c3a) of
    docs/plans/c5-cons.md): a reading is below [k] ([rnb]) when its
    terms, cofibrations and directions are (ConsistencyBound.v), a
    closure's, a code's or a neutral's syntax through its stage, and the
    environments of closures, codes and neutrals below [k] at every
    stage that keeps names below [k] ([enb]); a path at every name
    below every bound above [k]; a stuck composition's tube one higher,
    under the binder of its direction. Values below [k] ([vnb]) are
    kept by shifts, renaming and Domain.v's constants and operations.

    Source: Written here, following C5's StageLaws.v, whose relation on
    readings [rrel] [rnb] follows clause by clause.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianTarget Require Import SyntaxLaws Domain ConsistencyBound.

(** * Readings below a bound *)

(** [rnb k a]: the reading [a] names only dimensions below [k]; a
    closure, a code or a neutral's type through its stage, its
    environment at every stage that keeps names below [k]; a path at
    every name below every bound above [k]; a stuck composition's tube one higher, under
    the binder of its direction. *)
Fixpoint rnb (k : nat) (a : rd) {struct a} : Prop :=
  match a with
  | RNf t => tm_nb k t
  | RNe A rho delta e =>
      ty_nb k (ty_dsubst delta A) /\
      (forall j k' s, stage_nb k k' s -> rnb k' (rho j s)) /\ tm_nb k e
  | RLam t rho delta =>
      tm_nb k (tm_dsubst delta t) /\ forall j k' s, stage_nb k k' s -> rnb k' (rho j s)
  | RPair a1 a2 => rnb k a1 /\ rnb k a2
  | RPath f => forall k' r, k <= k' -> dim_nb k' r -> rnb k' (f r)
  | RGlue a1 => rnb k a1
  | RHcom r r' c t u =>
      dim_nb k r /\ dim_nb k r' /\ cof_nb k c /\
      (forall k' s, stage_nb (S k) k' s -> rnb k' (t s)) /\
      forall k' s, stage_nb k k' s -> rnb k' (u s)
  | RCode A rho delta =>
      ty_nb k (ty_dsubst delta A) /\ forall j k' s, stage_nb k k' s -> rnb k' (rho j s)
  | RInl a1 => rnb k a1
  | RInr a1 => rnb k a1
  | RIdPair c a1 => cof_nb k c /\ rnb k a1
  | RBot => True
  end.

(** A value is below [k] when its reading at every stage that keeps
    names below [k] is, and an environment when its values are. *)
Definition vnb (k : nat) (v : val) : Prop := forall k' s, stage_nb k k' s -> rnb k' (v s).
Definition enb (k : nat) (rho : nat -> val) : Prop := forall j, vnb k (rho j).

Theorem rnb_mono a : forall k k', k <= k' -> rnb k a -> rnb k' a.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a1 IH
                 | r r' c t IHt u IHu | A rho IH delta | a1 IH | a1 IH | c a1 IH |];
    intros k k' hk h; simpl in *.
  - exact (tm_nb_mono k k' t hk h).
  - destruct h as (h1 & h2 & h3); split; [exact (ty_nb_mono k k' _ hk h1) |].
    split; [| exact (tm_nb_mono k k' e hk h3)].
    intros j k'' s hs; apply h2, (stage_nb_mono k k' k'' k'' s hk (le_n _) hs).
  - destruct h as (h1 & h2); split; [exact (tm_nb_mono k k' _ hk h1) |].
    intros j k'' s hs; apply h2, (stage_nb_mono k k' k'' k'' s hk (le_n _) hs).
  - destruct h; split; [exact (IH1 k k' hk ltac:(assumption)) | exact (IH2 k k' hk ltac:(assumption))].
  - intros k'' r hk' hr; apply h; [lia | exact hr].
  - exact (IH k k' hk h).
  - destruct h as (h1 & h2 & h3 & h4 & h5).
    split; [exact (dim_nb_mono k k' r hk h1) |]; split; [exact (dim_nb_mono k k' r' hk h2) |].
    split; [exact (cof_nb_mono k k' c hk h3) |]; split.
    + intros k'' s hs; apply h4, (stage_nb_mono (S k) (S k') k'' k'' s ltac:(lia) (le_n _) hs).
    + intros k'' s hs; apply h5, (stage_nb_mono k k' k'' k'' s hk (le_n _) hs).
  - destruct h as (h1 & h2); split; [exact (ty_nb_mono k k' _ hk h1) |].
    intros j k'' s hs; apply h2, (stage_nb_mono k k' k'' k'' s hk (le_n _) hs).
  - exact (IH k k' hk h).
  - exact (IH k k' hk h).
  - destruct h as (h1 & h2); split; [exact (cof_nb_mono k k' c hk h1) | exact (IH k k' hk h2)].
  - exact I.
Qed.

Lemma vnb_mono k k' v : k <= k' -> vnb k v -> vnb k' v.
Proof. intros hk h k'' s hs; apply h, (stage_nb_mono k k' k'' k'' s hk (le_n _) hs). Qed.

Lemma enb_mono k k' rho : k <= k' -> enb k rho -> enb k' rho.
Proof. intros hk h j; exact (vnb_mono k k' _ hk (h j)). Qed.

(** A value below [k] reads below [k] at the identity stage. *)
Lemma vnb_at k v : vnb k v -> rnb k (v dvar).
Proof. intros h; exact (h k dvar (stage_nb_dvar k k (le_n k))). Qed.

Lemma vnb_shift k k' v s : vnb k v -> stage_nb k k' s -> vnb k' (vshift s v).
Proof. intros h hs k'' t ht; exact (h k'' _ (stage_nb_comp k k' k'' s t hs ht)). Qed.

Lemma enb_venv k k' rho s : enb k rho -> stage_nb k k' s -> enb k' (venv s rho).
Proof. intros h hs j; exact (vnb_shift k k' _ s (h j) hs). Qed.

Lemma enb_econs k v rho : vnb k v -> enb k rho -> enb k (econs v rho).
Proof. intros hv hr [| j]; [exact hv | exact (hr j)]. Qed.

(** * Renaming of term variables *)

Lemma tm_nb_ren k xi t : tm_nb k t -> tm_nb k (tm_ren xi t).
Proof. unfold tm_nb, gnb; intros h; rewrite tm_dsubst_ren, h; reflexivity. Qed.

Lemma ty_nb_ren k xi A : ty_nb k A -> ty_nb k (ty_ren xi A).
Proof. unfold ty_nb, gnb; intros h; rewrite ty_dsubst_ren, h; reflexivity. Qed.

Theorem rnb_ren xi a : forall k, rnb k a -> rnb k (rd_ren xi a).
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a1 IH
                 | r r' c t IHt u IHu | A rho IH delta | a1 IH | a1 IH | c a1 IH |];
    intros k h; simpl in *.
  - exact (tm_nb_ren k xi t h).
  - destruct h as (h1 & h2 & h3); split; [exact h1 |].
    split; [intros j k' s hs; apply IH, h2, hs | exact (tm_nb_ren k xi e h3)].
  - destruct h as (h1 & h2); split; [exact h1 |]; intros j k' s hs; apply IH, h2, hs.
  - destruct h; split; [apply IH1 | apply IH2]; assumption.
  - intros k' r hk hr; apply IH, h; assumption.
  - apply IH, h.
  - destruct h as (h1 & h2 & h3 & h4 & h5); repeat split; try assumption;
      intros k' s hs; [apply IHt, h4, hs | apply IHu, h5, hs].
  - destruct h as (h1 & h2); split; [exact h1 |]; intros j k' s hs; apply IH, h2, hs.
  - apply IH, h.
  - apply IH, h.
  - destruct h; split; [| apply IH]; assumption.
  - exact I.
Qed.

Lemma vnb_ren k xi v : vnb k v -> vnb k (vren xi v).
Proof. intros h k' s hs; exact (rnb_ren xi _ k' (h k' s hs)). Qed.

Lemma enb_renv k xi rho : enb k rho -> enb k (renv xi rho).
Proof. intros h j; exact (vnb_ren k xi _ (h j)). Qed.

(** * The constants and the operations of Domain.v *)

(** A value constant in its stage, at a term naming no dimension. *)
Lemma vnb_const k t : tm_nb 0 t -> vnb k (fun _ => RNf t).
Proof. intros h k' s _; exact (tm_nb_mono 0 k' t (Nat.le_0_l _) h). Qed.

Lemma vnb_bot k : vnb k vbot.
Proof. intros k' s _; exact I. Qed.

Lemma vnb_dummy k : vnb k vdummy.
Proof. apply vnb_const; reflexivity. Qed.

Lemma rnb_succ k a : rnb k a -> rnb k (rsucc a).
Proof.
  destruct a; simpl; intros h; try exact I; try reflexivity.
  unfold tm_nb, gnb in *; simpl; rewrite h; reflexivity.
Qed.

(** The parts of a term below [k] are. *)
Lemma tm_nb_tsucc k u : tm_nb k (tsucc u) -> tm_nb k u.
Proof. unfold tm_nb, gnb; simpl; intros h; injection h; tauto. Qed.

Lemma vnb_pred k x : vnb k x -> vnb k (vpred x).
Proof.
  intros h k' s hs; specialize (h k' s hs); unfold vpred.
  destruct (x s) as [t | | | | | | | | | | | ]; simpl in *; try exact I; try reflexivity.
  destruct t; try reflexivity; exact (tm_nb_tsucc k' _ h).
Qed.

Lemma vnb_out k x : vnb k x -> vnb k (vout x).
Proof.
  intros h k' s hs; specialize (h k' s hs); unfold vout.
  destruct (x s); simpl in *; try exact I; try reflexivity; exact h.
Qed.

Lemma vnb_idpath k x : vnb k x -> vnb k (vidpath x).
Proof.
  intros h k' s hs; specialize (h k' s hs); unfold vidpath.
  destruct (x s); simpl in *; try exact I; try reflexivity; exact (proj2 h).
Qed.

Lemma rnb_loop k r : dim_nb k r -> rnb k (rloop r).
Proof.
  intros h; destruct r; simpl; try reflexivity.
  unfold tm_nb, gnb; simpl; rewrite h; reflexivity.
Qed.

Lemma vnb_loop0 k : vnb (S k) vloop0.
Proof. intros k' s hs; apply rnb_loop, hs; lia. Qed.

Lemma vnb_base k : vnb k vbase.
Proof. apply vnb_const; reflexivity. Qed.

(** A tube one higher gives, as a path, a value below [k]. *)
Lemma vnb_tube k t : vnb (S k) t -> vnb k (vtube t).
Proof.
  intros h k' s hs k'' r hk hr; apply h, stage_nb_dscons; [exact hr |].
  exact (stage_nb_mono k k k' k'' s (le_n k) hk hs).
Qed.

Lemma vnb_code k A rho delta :
  ty_nb k (ty_dsubst delta A) -> enb k rho -> vnb k (vcode A rho delta).
Proof.
  intros hA hr k' s hs; simpl; split.
  - unfold dcomp; rewrite <- ty_dsubst_comp; exact (ty_nb_subst k k' _ s hA hs).
  - exact (enb_venv k k' rho s hr hs).
Qed.

Lemma rnb_lift k a : rnb k a -> rnb k (rlift a).
Proof.
  destruct a; simpl; intros h; try exact h.
  - unfold tm_nb, gnb in *; simpl; rewrite h; reflexivity.
  - destruct h as (h1 & h2); split; [| exact h2].
    unfold ty_nb, gnb in *; rewrite ty_dsubst_lift, ty_dsubst_lift, h1; reflexivity.
Qed.
