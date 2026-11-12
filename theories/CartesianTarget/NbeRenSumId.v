(** Toward C5's completeness model under renamings, at the types C5
    adds to C4's: the relations at the natural numbers, the empty type
    and the unit type hold of the renamings of related computations; a
    normal form read by a renamed computation that reads only normal
    forms is the renaming of one the computation reads; the clauses
    [sum_at] and [id_at] move along equal relations; and a renamed
    computation reads the cofibration of an element of an identity type
    that the computation reads. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeRenLaws.v
    (CartesianUniverses), whose [bool_rel_ren] the laws at the natural
    numbers and the empty type follow. Departure: [nat_rel] asks a
    normal form at a later stage of the same numeral shape ([nsame])
    as one at an earlier stage, so its law reads the earlier normal
    form of the renamed computation back to one of the computation
    ([cnf_ren_inv]), by the monotonicity of regular computations in
    fuel.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export NbeRenLaws.

(** * Normal forms under renamings *)

Lemma cnf_ren_inv xi c sigma t : cmono c -> (forall m, rnfs (c m sigma)) ->
  cnf (cren xi c) sigma t -> exists t0, cnf c sigma t0 /\ t = tm_ren xi t0.
Proof.
  intros M N (m & H); pose proof (H m (le_n m)) as H0.
  unfold cren, vren in H0; rewrite rnfo_ren in H0.
  destruct (N m) as [Hb | (t0 & Ht0)]; rewrite ?Hb, ?Ht0 in H0; [discriminate |].
  injection H0 as <-; exists t0; split; [| reflexivity].
  exists m; intros m' Hm; pose proof (M m m' Hm sigma) as L; rewrite Ht0 in L; cbn in L.
  rewrite L; reflexivity.
Qed.

Lemma nsame_ren xi : forall t t', nsame t t' -> nsame (tm_ren xi t) (tm_ren xi t').
Proof.
  fix IH 1; intros t t' H; destruct t; cbn in *; try exact I.
  - subst t'; reflexivity.
  - destruct H as (u' & -> & Hu); exists (tm_ren xi u'); split; [reflexivity | exact (IH _ _ Hu)].
Qed.

Lemma rnfs_ren xi d : (forall m sigma, rnfs (d m sigma)) -> forall m sigma, rnfs (cren xi d m sigma).
Proof.
  intros Nd m sigma; unfold cren, vren; destruct (Nd m sigma) as [-> | (t & ->)];
    [left | right; eexists]; reflexivity.
Qed.

(** * The relations at the natural numbers, the empty type and the unit type *)

Lemma cnumeric_ren xi c : creg c -> cnumeric c -> cnumeric (cren xi c).
Proof.
  intros Cc (Nc & Sc); split; [apply rnfs_ren, Nc |].
  intros sigma s t Ht.
  destruct (cnf_ren_inv xi c sigma t (proj1 Cc) (fun m => Nc m sigma) Ht) as (t0 & H0 & ->).
  destruct (Sc sigma s t0 H0) as (t0' & H0' & Ns).
  exists (tm_ren xi t0'); split; [apply cnf_ren, H0' | apply nsame_ren, Ns].
Qed.

Lemma nat_rel_ren xi c c' : nat_rel c c' -> nat_rel (cren xi c) (cren xi c').
Proof.
  intros (Cc & Cc' & Nc & Nc' & H).
  split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' |]].
  split; [apply cnumeric_ren; assumption | split; [apply cnumeric_ren; assumption |]].
  intros sigma; destruct (H sigma) as (t & Ht & Ht').
  exists (tm_ren xi t); split; apply cnf_ren; assumption.
Qed.

Lemma empty_rel_ren xi c c' : empty_rel c c' -> empty_rel (cren xi c) (cren xi c').
Proof.
  intros (Cc & Cc' & Nc & Nc' & H).
  split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' |]].
  split; [apply rnfs_ren, Nc | split; [apply rnfs_ren, Nc' |]].
  intros sigma; destruct (H sigma) as (t & Ht & Ht').
  exists (tm_ren xi t); split; apply cnf_ren; assumption.
Qed.

Lemma unit_rel_ren xi c c' : unit_rel c c' -> unit_rel (cren xi c) (cren xi c').
Proof.
  intros (Cc & Cc' & H); split; [apply creg_ren, Cc | split; [apply creg_ren, Cc' |]].
  intros sigma; destruct (H sigma) as [Ht Ht'].
  split; [exact (cnf_ren xi _ _ _ Ht) | exact (cnf_ren xi _ _ _ Ht')].
Qed.

(** * Sums and identity types along equal relations *)

Lemma sum_at_releq RA RB RA' RB' c c' : releq RA RA' -> releq RB RB' ->
  sum_at RA RB c c' -> sum_at RA' RB' c c'.
Proof.
  intros EA EB (Sc & Sc' & H); split; [exact Sc | split; [exact Sc' |]].
  destruct H as [(L & L' & Ha) | [(L & L' & Ha) | N]];
    [left; split; [exact L | split; [exact L' | apply EA, Ha]]
    | right; left; split; [exact L | split; [exact L' | apply EB, Ha]] | right; right; exact N].
Qed.

Lemma id_at_releq RP RP' c c' : releq RP RP' -> id_at RP c c' -> id_at RP' c c'.
Proof.
  intros EP (Sc & Sc' & H); split; [exact Sc | split; [exact Sc' |]].
  destruct H as [(cf & cf' & L & L' & Hs & Ha) | N]; [| right; exact N].
  left; exists cf, cf'; split; [exact L | split; [exact L' | split; [exact Hs | apply EP, Ha]]].
Qed.

(** A renamed computation reads the cofibrations the computation reads. *)
Lemma cidp_ren_inv xi c cf : cidp (cren xi c) cf -> cidp c cf.
Proof.
  intros (m & p & H); unfold cren, vren in H.
  destruct (c m dvar) eqn:E; try discriminate H.
  injection H as -> _; exists m; eexists; exact E.
Qed.
