(** Readback at the circle in C5's completeness model, C5's Norm,
    part (n4k) (docs/plans/c5-norm.md): related computations at a
    relation equivalent to [s1_rel] read back alike at two closures of
    the circle, and the circle reads back as itself. By induction on
    [s1per] (NbePerS1.v): a stuck composition reads back as a
    composition with its tube read at each consistent clause of the
    normal form of its cofibration's canonical form, shifted
    (Evaluation.v's [readback]). Such a clause's unifier is, up to
    pointwise equality, a stage [dscons x sigma] at which the
    cofibration holds, as [s1per] relates the tubes there; the fuel
    order and the tube's regularity close the gap between the two
    stages. Cofibrations that hold at the same stages have the same
    canonical form.

    Source: Written here, following C4's NbeRbS1.v
    (CartesianUniverses), by the route of decisions.md, 2026-11-11.
    Departure: C4 reads the tube at [dup (face_mgu e)] for each face
    [e] of the cofibration, which [s1per]'s clause at [dscons x sigma]
    matches by conversion; C5 reads it at [face_mgu C] for each
    consistent clause [C] of [nf (cshift (ccanon a))], so the clauses
    are related by [vle] and regularity ([creg] replaces C4's [cmono]
    in the hypotheses), and inconsistent clauses read back as [abort].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianInterval_Conj Require Import Clauses.
From Loquat.CartesianTarget Require Import NbeCofS1 NbeSbS1.
From Loquat.CartesianTarget Require Export NbeS1Agree.

(** * Clauses of a canonical cofibration *)

(** Cofibrations that hold at the same stages have one canonical form. *)
Lemma ccanon_sat_iff a a' :
  (forall sigma, Semantics.sat sigma a <-> Semantics.sat sigma a') -> ccanon a = ccanon a'.
Proof.
  intros H; apply ccanon_agree; apply entails_complete; intros sigma Hs;
    apply H, Hs; now left.
Qed.

(** The unifier of a consistent clause of the shifted canonical form
    satisfies the cofibration once its index 0 is dropped. *)
Lemma clause_tail_sat a C : In C (nf (cshift (ccanon a))) -> clause_ok C = true ->
  Semantics.sat (fun n => face_mgu C (S n)) a.
Proof.
  intros HC Hok.
  assert (H : Semantics.sat (face_mgu C) (cshift (ccanon a)))
    by (apply sat_nf; exists C; split; [exact HC | apply face_mgu_sat, Hok]).
  unfold cshift in H; apply Semantics.sat_csubst in H.
  apply (Semantics.entails_sound _ _ (ccanon_entails_r a)); intros c [<- | []].
  exact H.
Qed.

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

(** The tubes of two families, read back alike at each consistent
    clause, give one system at every fuel from some fuel on. *)
Lemma rsys_rbs1 (Cs : list (list eqn)) (X X' : list eqn -> comp) :
  (forall C, In C Cs -> clause_ok C = true -> exists T, rbs1 (X C) T /\ rbs1 (X' C) T) ->
  exists S m0,
    (forall m, m0 <= m -> forall rho delta (f : list eqn -> val),
       (forall C, In C Cs -> clause_ok C = true -> vle (X C m) (f C)) ->
       rsys Cs (fun C => readback m TS1 rho delta (f C)) = Some S) /\
    (forall m, m0 <= m -> forall rho delta (f : list eqn -> val),
       (forall C, In C Cs -> clause_ok C = true -> vle (X' C m) (f C)) ->
       rsys Cs (fun C => readback m TS1 rho delta (f C)) = Some S).
Proof.
  induction Cs as [| C Cs IH]; intros H.
  - exists abort, 0; split; intros; reflexivity.
  - destruct IH as (S & m3 & H3 & H3');
      [intros C' HC' Hok; apply H; [right; exact HC' | exact Hok] |].
    destruct (clause_ok C) eqn:Hok.
    + destruct (H C (or_introl eq_refl) Hok) as (T & (m1 & H1) & (m2 & H2)).
      exists (tsplit (conj C) T (dnf Cs) S), (Nat.max m1 (Nat.max m2 m3)).
      split; intros m Hm rho delta f Hf; cbn [rsys]; rewrite Hok.
      * rewrite (H1 m ltac:(lia) rho delta (f C) (Hf C (or_introl eq_refl) Hok)).
        rewrite (H3 m ltac:(lia) rho delta f (fun C' HC' => Hf C' (or_intror HC'))).
        reflexivity.
      * rewrite (H2 m ltac:(lia) rho delta (f C) (Hf C (or_introl eq_refl) Hok)).
        rewrite (H3' m ltac:(lia) rho delta f (fun C' HC' => Hf C' (or_intror HC'))).
        reflexivity.
    + exists (tsplit (conj C) abort (dnf Cs) S), m3.
      split; intros m Hm rho delta f Hf; cbn [rsys]; rewrite Hok.
      * rewrite (H3 m Hm rho delta f (fun C' HC' => Hf C' (or_intror HC'))); reflexivity.
      * rewrite (H3' m Hm rho delta f (fun C' HC' => Hf C' (or_intror HC'))); reflexivity.
Qed.

(** A regular computation's reading, shifted by a stage, is below a
    value above it shifted by a pointwise-equal stage. *)
Lemma vle_shift_seq d m t tau tau' : creg d -> seq tau' tau -> vle (d m) t ->
  vle (vshift tau' (d m)) (vshift tau t).
Proof.
  intros R Hs V s; unfold vshift.
  exact (rle_trans _ _ _ (creg_rle d m _ _ R (dcomp_seq _ _ _ _ (seq_refl s) Hs))
           (V (dcomp s tau))).
Qed.

Lemma s1per_rb c c' : s1per c c' -> creg c -> creg c' -> exists t, rbs1 c t /\ rbs1 c' t.
Proof.
  induction 1 as [c c' t Hc Hc' _ _ | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ _ _ _ _ _ _ _ _ _];
    intros R R'.
  - exists t; split; apply rbs1_nf; assumption.
  - destruct (creg_tube_base _ R) as (Rt & Rb), (creg_tube_base _ R') as (Rt' & Rb').
    assert (HF : forall C, In C (nf (cshift (ccanon a))) -> clause_ok C = true -> exists T,
      rbs1 (comp_shift (dscons (face_mgu C 0) (fun n => face_mgu C (S n))) (chtube c)) T /\
      rbs1 (comp_shift (dscons (face_mgu C 0) (fun n => face_mgu C (S n))) (chtube c')) T).
    { intros C HC Hok; apply IHt;
        [exact (clause_tail_sat a C HC Hok) | apply creg_shift, Rt | apply creg_shift, Rt']. }
    destruct (rsys_rbs1 _ _ _ HF) as (Sy & m1 & H1 & H1').
    destruct (IHb dvar (creg_shift _ _ Rb) (creg_shift _ _ Rb')) as (b & (m2 & H2) & (m3 & H3)).
    destruct Hc as (m4 & E), Hc' as (m5 & E').
    pose proof (ccanon_sat_iff _ _ Ha) as FE.
    assert (Sq : forall C, seq (dscons (face_mgu C 0) (fun n => face_mgu C (S n))) (face_mgu C))
      by (intros C [| k]; reflexivity).
    exists (com TS1 r r' (ccanon a) Sy b); split.
    + exists (S (Nat.max m1 (Nat.max m2 m4))); intros [| n] Hn rho delta v V; [lia |].
      destruct (E (S n) ltac:(lia)) as (t & u & Et).
      pose proof (V dvar) as V0; rewrite Et in V0.
      destruct (rle_hcom_inv _ _ _ _ _ _ V0) as (t' & u' & Ev & Vt & Vu).
      destruct (tube_le c n (S n) _ _ _ _ _ (proj1 R) ltac:(lia) Et) as (Lt & Lb).
      assert (R1 : rsys (nf (cshift (ccanon a)))
                     (fun C => readback n TS1 rho delta (vshift (face_mgu C) t')) = Some Sy)
        by exact (H1 n ltac:(lia) rho delta (fun C => vshift (face_mgu C) t')
                    (fun C _ _ => vle_shift_seq _ _ _ _ _ Rt (Sq C) (vle_trans _ _ _ Lt Vt))).
      assert (R2 : readback n TS1 rho delta u' = Some b)
        by exact (H2 n ltac:(lia) rho delta u' (vle_trans _ _ _ Lb Vu)).
      cbn [readback]; rewrite Ev, R1, R2; reflexivity.
    + exists (S (Nat.max m1 (Nat.max m3 m5))); intros [| n] Hn rho delta v V; [lia |].
      destruct (E' (S n) ltac:(lia)) as (t & u & Et).
      pose proof (V dvar) as V0; rewrite Et in V0.
      destruct (rle_hcom_inv _ _ _ _ _ _ V0) as (t' & u' & Ev & Vt & Vu).
      destruct (tube_le c' n (S n) _ _ _ _ _ (proj1 R') ltac:(lia) Et) as (Lt & Lb).
      assert (R1 : rsys (nf (cshift (ccanon a)))
                     (fun C => readback n TS1 rho delta (vshift (face_mgu C) t')) = Some Sy)
        by exact (H1' n ltac:(lia) rho delta (fun C => vshift (face_mgu C) t')
                    (fun C _ _ => vle_shift_seq _ _ _ _ _ Rt' (Sq C) (vle_trans _ _ _ Lt Vt))).
      assert (R2 : readback n TS1 rho delta u' = Some b)
        by exact (H3 n ltac:(lia) rho delta u' (vle_trans _ _ _ Lb Vu)).
      cbn [readback]; rewrite Ev, <- FE, R1, R2; reflexivity.
Qed.

Lemma crb_s1 rho delta rho' delta' R : releq R s1_rel -> crb_at TS1 rho delta TS1 rho' delta' R.
Proof.
  intros HR c c' Hc; apply HR in Hc; destruct Hc as (Rc & Rc' & P).
  destruct (s1per_rb c c' (P dvar) Rc Rc') as (t & (m & H) & (m' & H')).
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
