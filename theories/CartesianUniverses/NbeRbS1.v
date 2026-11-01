(** Readback at the circle in C4's completeness model, C4's Norm,
    part (n3d7b3b2) (docs/plans/c4-norm.md): related computations at a
    relation equivalent to [s1_rel] read back alike at two closures of
    the circle, and the circle reads back as itself. By induction on
    [s1per] (NbePerS1.v): a stuck composition reads back as a
    composition with its tube read at the faces of its cofibration
    (Evaluation.v's [readback]), each face a stage at which the
    cofibration holds, as [s1per] relates the tubes there;
    cofibrations that hold at the same stages have the same faces
    (CartesianInterval's [faces_iff]).

    Source: Written here, following C3's NbeGlueS1.v (CartesianCircle), whose
    [cs1] is C4's [s1per]. Departure: readback is stated at two closures
    of the circle and a relation equivalent to [s1_rel], the right
    unfoldings of [teq_] left to the induction on it (NbeReflectBool.v's
    [crb_glue_on] and [crb_el]), where C3 moves readback to a closure's
    head.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1Agree,
    CartesianUniverses.NbeCofS1, CartesianInterval.FacesCanon,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import FacesCanon.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianUniverses Require Import NbeCofS1.
From Loquat.CartesianUniverses Require Export NbeS1Agree.
Import ListNotations.

(** * Readback *)

(** [rbs1 c t]: from some fuel on, every value above [c]'s reads back
    to [t] at the circle, under any environment and stage. *)
Definition rbs1 (c : comp) (t : tm) : Prop :=
  exists m0, forall m, m0 <= m -> forall rho delta v, vle (c m) v ->
    readback m TS1 rho delta v = Some t.

Lemma rbs1_nf c t : crnf c t -> rbs1 c t.
Proof.
  intros (m0 & E); exists (S m0); intros [| n] Hn rho delta v V; [lia |].
  pose proof (V dvar) as V0; rewrite (E (S n) ltac:(lia)) in V0; simpl in V0.
  simpl; rewrite V0; reflexivity.
Qed.

(** Below a stuck composition at a later fuel are the tube and base of
    the readings at earlier fuels. *)
Lemma tube_le c m m' r r' a t u : cmono c -> m <= m' -> c m' dvar = RHcom r r' a t u ->
  vle (chtube c m) t /\ vle (chbase c m) u.
Proof.
  intros M Hm E; destruct (vle_tube_base _ _ (M _ _ Hm dvar)) as (Ht & Hu).
  rewrite E in Ht, Hu; split; intros s; [apply Ht | apply Hu].
Qed.

(** The tubes of two families, read back alike at each face, give one
    system at every fuel from some fuel on. *)
Lemma rsys_rbs1 (F : list eqn) (X X' : eqn -> comp) :
  (forall e, In e F -> exists T, rbs1 (X e) T /\ rbs1 (X' e) T) ->
  exists S m0,
    (forall m, m0 <= m -> forall rho delta (f : eqn -> val), (forall e, In e F -> vle (X e m) (f e)) ->
       rsys F (fun e => readback m TS1 rho delta (f e)) = Some S) /\
    (forall m, m0 <= m -> forall rho delta (f : eqn -> val), (forall e, In e F -> vle (X' e m) (f e)) ->
       rsys F (fun e => readback m TS1 rho delta (f e)) = Some S).
Proof.
  induction F as [| e F IH]; intros H.
  - exists abort, 0; split; intros; reflexivity.
  - destruct (H e (or_introl eq_refl)) as (T & (m1 & H1) & (m2 & H2)).
    destruct IH as (S & m3 & H3 & H3'); [intros e' He'; apply H; right; exact He' |].
    exists (tsplit (cshift (eqc e)) T (cshift (disj F)) S), (Nat.max m1 (Nat.max m2 m3)).
    split; intros m Hm rho delta f Hf; simpl.
    + rewrite (H1 m ltac:(lia) rho delta (f e) (Hf e (or_introl eq_refl))).
      rewrite (H3 m ltac:(lia) rho delta f (fun e' He' => Hf e' (or_intror He'))); reflexivity.
    + rewrite (H2 m ltac:(lia) rho delta (f e) (Hf e (or_introl eq_refl))).
      rewrite (H3' m ltac:(lia) rho delta f (fun e' He' => Hf e' (or_intror He'))); reflexivity.
Qed.

Lemma s1per_rb c c' : s1per c c' -> cmono c -> cmono c' -> exists t, rbs1 c t /\ rbs1 c' t.
Proof.
  induction 1 as [c c' t Hc Hc' _ _ | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ _ _ _ _ _ _ _ _ _];
    intros M M'.
  - exists t; split; apply rbs1_nf; assumption.
  - destruct (cmono_tube_base _ M) as (Mt & Mb), (cmono_tube_base _ M') as (Mt' & Mb').
    assert (HF : forall e, In e (faces a) -> exists T,
      rbs1 (comp_shift (dup (face_mgu e)) (chtube c)) T /\
      rbs1 (comp_shift (dup (face_mgu e)) (chtube c')) T).
    { intros e He; apply (IHt (dcomp dshift (face_mgu e)) (dvar 0));
        [| apply cmono_shift, Mt | apply cmono_shift, Mt'].
      apply Semantics.sat_mono, face_mgu_sat_cof, He. }
    destruct (rsys_rbs1 _ _ _ HF) as (Sy & m1 & H1 & H1').
    destruct (IHb dvar (cmono_shift _ _ Mb) (cmono_shift _ _ Mb')) as (b & (m2 & H2) & (m3 & H3)).
    destruct Hc as (m4 & E), Hc' as (m5 & E').
    pose proof (faces_iff _ _ Ha) as FE.
    exists (com TS1 r r' (disj (faces a)) Sy b); split.
    + exists (S (Nat.max m1 (Nat.max m2 m4))); intros [| n] Hn rho delta v V; [lia |].
      destruct (E (S n) ltac:(lia)) as (t & u & Et).
      pose proof (V dvar) as V0; rewrite Et in V0.
      destruct (rle_hcom_inv _ _ _ _ _ _ V0) as (t' & u' & Ev & Vt & Vu).
      destruct (tube_le c n (S n) _ _ _ _ _ M ltac:(lia) Et) as (Lt & Lb).
      assert (R1 : rsys (faces a) (fun e => readback n TS1 rho delta (vshift (dup (face_mgu e)) t'))
                   = Some Sy)
        by exact (H1 n ltac:(lia) rho delta (fun e => vshift (dup (face_mgu e)) t')
                    (fun e _ => vle_shift _ _ _ (vle_trans _ _ _ Lt Vt))).
      assert (R2 : readback n TS1 rho delta u' = Some b)
        by exact (H2 n ltac:(lia) rho delta u' (vle_trans _ _ _ Lb Vu)).
      simpl; rewrite Ev, R1, R2; reflexivity.
    + exists (S (Nat.max m1 (Nat.max m3 m5))); intros [| n] Hn rho delta v V; [lia |].
      destruct (E' (S n) ltac:(lia)) as (t & u & Et).
      pose proof (V dvar) as V0; rewrite Et in V0.
      destruct (rle_hcom_inv _ _ _ _ _ _ V0) as (t' & u' & Ev & Vt & Vu).
      destruct (tube_le c' n (S n) _ _ _ _ _ M' ltac:(lia) Et) as (Lt & Lb).
      assert (R1 : rsys (faces a) (fun e => readback n TS1 rho delta (vshift (dup (face_mgu e)) t'))
                   = Some Sy)
        by exact (H1' n ltac:(lia) rho delta (fun e => vshift (dup (face_mgu e)) t')
                    (fun e _ => vle_shift _ _ _ (vle_trans _ _ _ Lt Vt))).
      assert (R2 : readback n TS1 rho delta u' = Some b)
        by exact (H3 n ltac:(lia) rho delta u' (vle_trans _ _ _ Lb Vu)).
      simpl; rewrite Ev, <- FE, R1, R2; reflexivity.
Qed.

Lemma crb_s1 rho delta rho' delta' R : releq R s1_rel -> crb_at TS1 rho delta TS1 rho' delta' R.
Proof.
  intros HR c c' Hc; apply HR in Hc; destruct Hc as (Rc & Rc' & P).
  destruct (s1per_rb c c' (P dvar) (proj1 Rc) (proj1 Rc')) as (t & (m & H) & (m' & H')).
  exists t; split; [exists m; apply (H m (le_n m)) | exists m'; apply (H' m' (le_n m'))];
    apply vle_refl.
Qed.

Lemma crbty_s1 rho delta rho' delta' : crbty_at TS1 rho delta TS1 rho' delta'.
Proof. exists TS1; split; exists 1; reflexivity. Qed.

(** * Examples *)

(** [base] at every fuel reads back as [base] at the circle. *)
Example crb_s1_base rho delta : crb TS1 rho delta (fun _ => vbase) tbase.
Proof.
  assert (H : crnf (fun _ => vbase) tbase) by (exists 0; reflexivity).
  destruct (rbs1_nf _ _ H) as (m & Hm); exists m; apply (Hm m (le_n m)), vle_refl.
Qed.
