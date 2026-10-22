(** Products of lower bounds on sensitivities, for NumFuzz's checker:
    the bound on a scale times a sensitivity, and the bound on the
    scales [t] for which [t * s] meets a bound, which a [letbox]
    needs, each exact as the sums of NumFuzz.Bounds are. A rule that
    scales a vector scales each coordinate by one scale, and the common
    scale lemma picks one for finitely many coordinates; finite choice
    then gathers the coordinates' witnesses into vectors.

    Source: Written here, for the strict lower bounds of the owner
    decision of 2026-10-21 (docs/process/backlog.md), as
    NumFuzz.Bounds.

    System: NumFuzz. Layer: algorithms.
    Dependencies: NumFuzz.Bounds, Fuzz.Grade, Stdlib.

    License: MIT. *)

From Stdlib Require Import QArith Qcanon Lqa Bool Arith Lia.
From Loquat.Fuzz Require Import Grade.
From Loquat.NumFuzz Require Import Bounds.

(** * Products *)

(** [bmul c b] bounds the products of a scale within [c] and a
    sensitivity within [b]. A strict factor gives a strict product,
    but where the other factor is zero or infinite. *)
Definition bmul (c b : bnd) : bnd :=
  match c, b with
  | ge s, ge u => ge (gmul s u)
  | gt s, ge (fin u) => if is_zero u then ge gzero else gt (qmul s u)
  | gt _, ge inf => ge inf
  | ge (fin s), gt u => if is_zero s then ge gzero else gt (qmul s u)
  | ge inf, gt _ => ge inf
  | gt s, gt u => gt (qmul s u)
  end.

Lemma sat_bmul r c b :
  sat r (bmul c b) <->
  exists s u, sat s c /\ sat u b /\ gle (gmul s u) r.
Proof.
  split.
  - destruct r as [p|]; [|intros _; exists inf, inf; repeat split;
      apply sat_inf].
    destruct c as [[s|]|s], b as [[u|]|u]; cbn; intros H;
      try contradiction.
    + exists (fin s), (fin u). cbn. to_q. repeat split; lra.
    + exists (fin s), inf. cbn. split; [to_q; lra|].
      split; [exact I | exact H].
    + destruct (is_zero s) eqn:Es; cbn in H.
      * exists (fin s), inf. cbn. rewrite Es. to_q. split; [lra|].
        split; [exact I | exact H].
      * apply not_true_iff_false in Es. rewrite is_zero_spec in Es.
        pose proof (nnq_pos s Es) as Hs. to_q.
        destruct (nnq_of (this (nval p) / this (nval s))%Q) as [w Hw].
        { apply Qle_shift_div_l; lra. }
        assert (E : (this (nval p) / this (nval s) * this (nval s)
          == this (nval p))%Q) by (field; lra).
        exists (fin s), (fin w). cbn. to_q. rewrite Hw. split; [lra|].
        split; [apply Qlt_shift_div_l; lra | lra].
    + exists inf, (fin u). cbn. split; [exact I|].
      split; [to_q; lra | exact H].
    + destruct (is_zero u) eqn:Eu; cbn in H.
      * exists inf, (fin u). cbn. rewrite Eu. to_q. split; [exact I|].
        split; [lra | exact H].
      * apply not_true_iff_false in Eu. rewrite is_zero_spec in Eu.
        pose proof (nnq_pos u Eu) as Hu. to_q.
        destruct (nnq_of (this (nval p) / this (nval u))%Q) as [w Hw].
        { apply Qle_shift_div_l; lra. }
        assert (E : (this (nval p) / this (nval u) * this (nval u)
          == this (nval p))%Q) by (field; lra).
        exists (fin w), (fin u). cbn. to_q. rewrite Hw.
        split; [apply Qlt_shift_div_l; lra | split; lra].
    + (* Both strict: raise each factor by [e], small enough. *)
      to_q. set (sp := this (nval s)) in *; set (up := this (nval u)) in *;
        set (pp := this (nval p)) in *.
      set (D := (sp + up + 1 + pp)%Q).
      set (e := ((pp - sp * up) / D)%Q).
      assert (HD : (0 < D)%Q) by (unfold D; lra).
      assert (He : (e * D == pp - sp * up)%Q) by (unfold e; field; lra).
      assert (He0 : (0 < e)%Q) by (unfold e; apply Qlt_shift_div_l; lra).
      assert (He1 : (e <= 1)%Q).
      { unfold e. apply Qle_shift_div_r; [lra|]. unfold D. nra. }
      destruct (nnq_of (sp + e)%Q) as [s' Hs']; [lra|].
      destruct (nnq_of (up + e)%Q) as [u' Hu']; [lra|].
      exists (fin s'), (fin u'). cbn. to_q. rewrite Hs', Hu'.
      split; [lra|]. split; [lra|]. unfold D in He.
      change (this (nval p)) with pp.
      assert (e * e <= e)%Q by nra. assert (0 <= e * pp)%Q by nra. lra.
  - intros (s & u & Hs & Hu & H). apply sat_mono with (gmul s u);
      [|exact H]. clear H r.
    destruct c as [s0|s0], b as [u0|u0]; cbn [bmul] in *;
      repeat match goal with
      | r : grade |- _ => destruct r
      end;
      cbn [sat gle glt gmul gzero] in *; zero_cases;
      cbn [sat gle glt gmul gzero is_zero] in *; try tauto;
      repeat match goal with
      | H : ?a <> q0 |- _ => apply nnq_pos in H
      end;
      to_q; try lra; nra.
Qed.

(** * The scale of a [letbox] *)

(** [bdiv b s] bounds the scales [t] for which [t * s] meets [b], or
    is [None] when there are none. *)
Definition bdiv (b : bnd) (s : grade) : option bnd :=
  match s with
  | fin sg =>
      if is_zero sg then (if sat_dec gzero b then Some (ge gzero) else None)
      else Some (match b with
                 | ge inf => ge inf
                 | ge (fin a) => ge (fin (qdiv a sg))
                 | gt a => gt (qdiv a sg)
                 end)
  | inf => Some (if sat_dec gzero b then ge gzero else gt q0)
  end.

Lemma bdiv_some b s c : bdiv b s = Some c ->
  forall t, sat t c <-> sat (gmul t s) b.
Proof.
  intros E t. destruct s as [sg|]; cbn in E.
  - destruct (is_zero sg) eqn:Ez.
    + apply is_zero_spec in Ez. subst sg.
      destruct (sat_dec gzero b) as [H|H]; [|discriminate].
      injection E as <-. change (fin q0) with gzero.
      rewrite mul_zero_r. split; [easy|]. intros _. apply le_zero.
    + apply not_true_iff_false in Ez. rewrite is_zero_spec in Ez.
      injection E as <-.
      pose proof (nnq_pos sg Ez) as Hs.
      assert (Ez' : is_zero sg = false)
        by (apply not_true_iff_false; now rewrite is_zero_spec).
      destruct b as [[a|]|a]; destruct t as [tg|]; cbn; rewrite ?Ez'; cbn;
        try tauto; to_q;
        set (w := (this (nval a) * / this (nval sg))%Q) in *;
        assert (Hw : (w * this (nval sg) == this (nval a))%Q)
          by (unfold w; field; intros E; rewrite E in Hs; discriminate);
        split; intros; nra.
  - destruct (sat_dec gzero b) as [H|H]; injection E as <-.
    + split; [|intros _; destruct t; apply le_zero].
      intros _. destruct t as [tg|]; cbn; [|apply sat_inf].
      destruct (is_zero tg); [exact H | apply sat_inf].
    + destruct t as [tg|]; cbn; [|split; intros; [apply sat_inf | exact I]].
      destruct (is_zero tg) eqn:Ez.
      * apply is_zero_spec in Ez. subst tg. cbn. split; [|tauto].
        intros Hl. exfalso. to_q. lra.
      * apply not_true_iff_false in Ez. rewrite is_zero_spec in Ez.
        split; intros; [apply sat_inf | exact (nnq_pos _ Ez)].
Qed.

Lemma bdiv_none b s : bdiv b s = None -> forall t, ~ sat (gmul t s) b.
Proof.
  intros E t. destruct s as [sg|]; cbn in E; [|discriminate].
  destruct (is_zero sg) eqn:Ez; [|discriminate].
  destruct (sat_dec gzero b) as [H|H]; [discriminate|].
  apply is_zero_spec in Ez. subst sg. change (fin q0) with gzero.
  now rewrite mul_zero_r.
Qed.

(** * One scale for many coordinates *)

Local Open Scope nat_scope.

(** A property of scales closed downward: a smaller scale does as
    well, as it does for every bound on [s * u + d] below a target. *)
Definition down_closed (P : grade -> Prop) : Prop :=
  forall s s', gle s' s -> P s -> P s'.

(** Finitely many properties closed downward, each met by a scale
    within [c], are met together by the least of those scales. *)
Lemma common_scale (c : bnd) (n : nat) (P : nat -> grade -> Prop) :
  (forall x, x < n -> down_closed (P x)) ->
  (forall x, x < n -> exists s, sat s c /\ P x s) ->
  exists s, sat s c /\ forall x, x < n -> P x s.
Proof.
  induction n as [|n IH]; intros Hd Hs.
  - exists inf. split; [apply sat_inf | intros x Hx; lia].
  - destruct IH as (s1 & Hc1 & H1); [intros x Hx; apply Hd; lia
      | intros x Hx; apply Hs; lia|].
    destruct (Hs n) as (s2 & Hc2 & H2); [lia|].
    destruct (gle_total s1 s2) as [Hl|Hl].
    + exists s1. split; [exact Hc1|]. intros x Hx.
      destruct (Nat.eq_dec x n) as [->|Hn]; [|apply H1; lia].
      exact (Hd n ltac:(lia) _ _ Hl H2).
    + exists s2. split; [exact Hc2|]. intros x Hx.
      destruct (Nat.eq_dec x n) as [->|Hn]; [exact H2|].
      exact (Hd x ltac:(lia) _ _ Hl (H1 x ltac:(lia))).
Qed.

(** The coordinates of a scaled sum: below the target [r] there are a
    sensitivity within [u] and one within [d] with [s * u' + d'] below
    [r]. Closed downward in [s]. *)
Definition scaled_below (u d : bnd) (r s : grade) : Prop :=
  exists u' d', sat u' u /\ sat d' d /\ gle (gadd (gmul s u') d') r.

Lemma scaled_below_down u d r : down_closed (scaled_below u d r).
Proof.
  intros s s' Hl (u' & d' & Hu & Hd & H). exists u', d'.
  repeat split; [exact Hu | exact Hd |]. eapply le_trans; [|exact H].
  apply add_mono; [apply mul_mono; [exact Hl | apply le_refl] | apply le_refl].
Qed.

Lemma scaled_below_sat c u d r :
  sat r (badd (bmul c u) d) <-> exists s, sat s c /\ scaled_below u d r s.
Proof.
  rewrite sat_badd. split.
  - intros (r1 & r2 & H1 & H2 & H). apply sat_bmul in H1.
    destruct H1 as (s & u' & Hs & Hu & H1). exists s. split; [exact Hs|].
    exists u', r2. repeat split; [exact Hu | exact H2 |].
    eapply le_trans; [|exact H]. apply add_mono; [exact H1 | apply le_refl].
  - intros (s & Hs & u' & d' & Hu & Hd & H). exists (gmul s u'), d'.
    repeat split; [|exact Hd | exact H]. apply sat_bmul.
    exists s, u'. repeat split; [exact Hs | exact Hu | apply le_refl].
Qed.

(** * Finite choice *)

Lemma fin_choice {A : Type} (a0 : A) (n : nat) (P : nat -> A -> Prop) :
  (forall x, x < n -> exists a, P x a) ->
  exists f : nat -> A, forall x, x < n -> P x (f x).
Proof.
  induction n as [|n IH]; intros H.
  - exists (fun _ => a0). intros x Hx. lia.
  - destruct IH as [f Hf]; [intros x Hx; apply H; lia|].
    destruct (H n) as [a Ha]; [lia|].
    exists (fun x => if Nat.eqb x n then a else f x). intros x Hx.
    destruct (Nat.eqb_spec x n) as [->|Hn]; [exact Ha | apply Hf; lia].
Qed.
