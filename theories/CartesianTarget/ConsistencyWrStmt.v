(** The evaluator's invariant on written terms, stated at a fuel, for
    C5's consistency (part (w2) of docs/plans/c5-cons.md): one
    statement for each function of Evaluation.v's mutual block but
    [readback_ty], whose types [wr] does not read. Under a written
    environment ([ewr]), evaluation gives a written value
    ([ws_eval]); the operations on readings and values keep readings
    written; reflection of a written neutral head gives a written
    reading ([ws_reflect]); and readback writes a term of the shape
    [wr] ([ws_readback]). No premise is on syntax: [wr] constrains
    written terms only. [ws_at n] gathers the statements at the fuel
    [n]; at [0] they hold ([ws_at_0]); the steps from [n] to [n + 1]
    of reflection, projections, application, paths, [unglue] and the
    eliminators are here, from [ws_at n].

    Source: Written here, following C5's Evaluation.v, whose mutual
    block it states function by function, as EvalStageExt.v's
    [eval_vrel] does.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Evaluation NfOfInvNe ConsistencyWritten ConsistencyWrReadings.
Import ListNotations.

(** * The statements at a fuel *)

Section Fuel.

Variable n : nat.

Definition ws_eval : Prop := forall t rho delta, ewr rho -> vwr (eval n t rho delta).

Definition ws_com_el : Prop := forall ca c rho d r r' a T w,
  rwr ca -> ewr rho -> vwr T -> vwr w -> rwr (vcom_el n ca c rho d r r' a T w).

Definition ws_com_sum : Prop := forall A B rho d r r' a T w,
  ewr rho -> vwr T -> vwr w -> rwr (vcom_sum n A B rho d r r' a T w).

Definition ws_com_id : Prop := forall A a0 a1 rho d r r' a T w,
  ewr rho -> vwr T -> vwr w -> rwr (vcom_id n A a0 a1 rho d r r' a T w).

Definition ws_natrec : Prop := forall C s rho delta wz x,
  ewr rho -> vwr wz -> vwr x -> rwr (vnatrec n C s rho delta wz x).

Definition ws_emptyrec : Prop := forall C rho delta x,
  ewr rho -> vwr x -> rwr (vemptyrec n C rho delta x).

Definition ws_sumrec : Prop := forall C l r rho delta x,
  ewr rho -> vwr x -> rwr (vsumrec n C l r rho delta x).

Definition ws_idJ : Prop := forall A C c rho delta x,
  ewr rho -> vwr x -> rwr (vidJ n A C c rho delta x).

Definition ws_unglue_at : Prop := forall a rho delta wf g,
  ewr rho -> vwr wf -> vwr g -> vwr (vunglue_at n a rho delta wf g).

Definition ws_app : Prop := forall f a, rwr f -> vwr a -> rwr (vapp n f a).

Definition ws_papp : Prop := forall p r, rwr p -> rwr (vpapp n p r).

Definition ws_if : Prop := forall C rho delta b w1 w2,
  ewr rho -> vwr b -> vwr w1 -> vwr w2 -> rwr (vif n C rho delta b w1 w2).

Definition ws_s1ind : Prop := forall C rho delta wb wl x,
  ewr rho -> vwr wb -> vwr wl -> vwr x -> rwr (vs1ind n C rho delta wb wl x).

Definition ws_reflect : Prop := forall A rho delta e,
  ewr rho -> wr e -> ne_head e -> rwr (reflect n A rho delta e).

Definition ws_fst : Prop := forall a, rwr a -> rwr (vfst n a).

Definition ws_snd : Prop := forall a x, rwr a -> vwr x -> rwr (vsnd n a x).

Definition ws_unglue : Prop := forall a, rwr a -> rwr (vunglue n a).

Definition ws_readback : Prop := forall A rho delta v t,
  ewr rho -> vwr v -> readback n A rho delta v = Some t -> wr t.

Definition ws_readback_code : Prop := forall l A rho delta t,
  ewr rho -> readback_code n l A rho delta = Some t -> wr t.

(** All of them at the fuel [n]. *)
Definition ws_at : Prop :=
  ws_eval /\ ws_com_el /\ ws_com_sum /\ ws_com_id /\ ws_natrec /\ ws_emptyrec /\ ws_sumrec /\
  ws_idJ /\ ws_unglue_at /\ ws_app /\ ws_papp /\ ws_if /\ ws_s1ind /\ ws_reflect /\ ws_fst /\
  ws_snd /\ ws_unglue /\ ws_readback /\ ws_readback_code.

End Fuel.

(** * No fuel *)

Theorem ws_at_0 : ws_at 0.
Proof. repeat split; intros; cbn; try exact I; try discriminate; intros s; exact I. Qed.

(** * The small steps *)

Ltac wr_ih H :=
  destruct H as (Hev & Hcel & Hcs & Hci & Hnr & Her & Hsr & Hj & Hua & Hap & Hpa & Hif & Hs1 & Hrf
                 & Hfs & Hsn & Hun & Hrb & Hrc).

Section Step.

Variable n : nat.
Hypothesis IH : ws_at n.

Lemma ws_reflect_S : ws_reflect (S n).
Proof.
  wr_ih IH.
  intros A rho delta e Hrho Hw Hh; cbn [reflect].
  assert (Hs : wrs e) by (apply wrs_of_wr; [intros u ->; exact Hh | exact Hw]).
  assert (Hn : rwr (RNe A rho delta e)) by (cbn [rwr]; split; [exact Hw | split; [exact Hh | exact Hrho]]).
  destruct A; try exact Hs; try exact Hn; try exact (vwr_star dvar).
  - destruct (decide [] _); [exact (Hrf _ _ _ _ Hrho Hw Hh) | exact Hn].
  - specialize (Hev t rho delta Hrho dvar).
    destruct (eval n t rho delta dvar); cbn in Hev |- *; try exact wrs_abort; try exact I.
    + exact Hs.
    + exact (Hrf _ _ _ _ Hev Hw Hh).
Qed.

Lemma ws_fst_S : ws_fst (S n).
Proof.
  wr_ih IH.
  intros a h; cbn [vfst]; destruct a; try exact wrs_abort; try exact I; [| exact (proj1 h)].
  destruct t; try exact wrs_abort; destruct h as (h1 & h2 & h3); exact (Hrf _ _ _ _ h3 (wr_fst _ h1) I).
Qed.

Lemma ws_snd_S : ws_snd (S n).
Proof.
  wr_ih IH.
  intros a x h hx; cbn [vsnd]; destruct a; try exact wrs_abort; try exact I; [| exact (proj2 h)].
  destruct t; try exact wrs_abort; destruct h as (h1 & h2 & h3).
  exact (Hrf _ _ _ _ (ewr_econs _ _ hx h3) (wr_snd _ h1) I).
Qed.

Lemma ws_unglue_S : ws_unglue (S n).
Proof.
  wr_ih IH.
  intros a h; cbn [vunglue]; destruct a; try exact wrs_abort; try exact I; [| exact h].
  destruct t; try exact wrs_abort; destruct h as (h1 & h2 & h3).
  exact (Hrf _ _ _ _ h3 (wr_unglue _ _ _ h1) I).
Qed.

Lemma ws_app_S : ws_app (S n).
Proof.
  wr_ih IH.
  intros f a h ha; cbn [vapp]; destruct f; try exact wrs_abort; try exact I.
  - destruct t; try exact wrs_abort; destruct h as (h1 & h2 & h3).
    destruct (readback _ _ _ _ _) as [u |]; [| exact I].
    exact (Hrf _ _ _ _ (ewr_econs _ _ ha h3) (wr_app _ _ h1) I).
  - exact (Hev _ _ _ (ewr_econs _ _ ha h) dvar).
Qed.

Lemma ws_papp_S : ws_papp (S n).
Proof.
  wr_ih IH.
  intros p r h; cbn [vpapp]; destruct p; try exact wrs_abort; try exact I; [| exact (h r)].
  destruct t; try exact wrs_abort; destruct h as (h1 & h2 & h3).
  destruct r; [exact (Hev _ _ _ h3 dvar) | exact (Hev _ _ _ h3 dvar) |].
  exact (Hrf _ _ _ _ h3 (wr_papp _ _ h1) I).
Qed.

Lemma ws_unglue_at_S : ws_unglue_at (S n).
Proof.
  wr_ih IH.
  intros a rho delta wf g hr hf hg s; cbn [vunglue_at].
  destruct (decide [] _); [exact (Hap _ _ (Hfs _ (hf s)) (vwr_shift _ _ hg)) | exact (Hun _ (hg s))].
Qed.

(** * The eliminators *)

Lemma ws_if_S : ws_if (S n).
Proof.
  wr_ih IH.
  intros C rho delta b w1 w2 hr hb h1 h2; cbn [vif]; pose proof (hb dvar) as hb0.
  destruct (b dvar) as [t | | | | | | | | | | |]; try exact wrs_abort; try exact I.
  assert (Hg : forall C' v1 v2, rwr (reflect n C (econs b rho) delta (tif C' t v1 v2))).
  { intros C' v1 v2; exact (Hrf _ _ _ _ (ewr_econs _ _ hb hr) (wr_if _ _ _ _ (wrs_wr _ hb0)) I). }
  destruct t; try exact (h1 dvar); try exact (h2 dvar);
    repeat match goal with |- rwr (match ?x with _ => _ end) => destruct x end; try exact I; apply Hg.
Qed.

Lemma ws_emptyrec_S : ws_emptyrec (S n).
Proof.
  wr_ih IH.
  intros C rho delta x hr hx; cbn [vemptyrec]; pose proof (hx dvar) as hx0.
  destruct (x dvar) as [t | | | | | | | | | | |]; try exact wrs_abort; try exact I.
  destruct (readback_ty _ _ _ _); [| exact I].
  exact (Hrf _ _ _ _ (ewr_econs _ _ hx hr) (wr_emptyrec _ _ (wrs_wr _ hx0)) I).
Qed.

Lemma ws_s1ind_S : ws_s1ind (S n).
Proof.
  wr_ih IH.
  intros C rho delta wb wl x hr hb hl hx; cbn [vs1ind]; pose proof (hx dvar) as hx0.
  destruct (x dvar) as [t | | | | | | r r' a t u | | | | |]; try exact wrs_abort; try exact I.
  2: { destruct hx0 as [ht hu].
       apply (Hev _ _ _ (ewr_econs _ _ hu (ewr_econs _ _ (vwr_tube _ ht)
                (ewr_econs _ _ hb (ewr_econs _ _ hl hr))))). }
  assert (Hg : forall C' b' l', rwr (reflect n C (econs x rho) delta (s1ind C' b' l' t))).
  { intros C' b' l'; exact (Hrf _ _ _ _ (ewr_econs _ _ hx hr) (wr_s1ind _ _ _ _ (wrs_wr _ hx0)) I). }
  destruct t; try exact (hb dvar);
    try (destruct d; try exact (Hpa _ _ (hl dvar)));
    repeat match goal with |- rwr (match ?x with _ => _ end) => destruct x end; try exact I; apply Hg.
Qed.

Lemma ws_natrec_S : ws_natrec (S n).
Proof.
  wr_ih IH.
  intros C s rho delta wz x hr hz hx; cbn [vnatrec]; pose proof (hx dvar) as hx0.
  destruct (x dvar) as [t | | | | | | | | | | |] eqn:Ex; try exact wrs_abort; try exact I.
  assert (Hg : forall C' z' s', rwr (reflect n C (econs x rho) delta (natrec C' z' s' t))).
  { intros C' z' s'; exact (Hrf _ _ _ _ (ewr_econs _ _ hx hr) (wr_natrec _ _ _ _ (wrs_wr _ hx0)) I). }
  destruct t; try exact (hz dvar);
    try (repeat match goal with |- rwr (match ?x with _ => _ end) => destruct x end; try exact I; apply Hg).
  apply Hev, ewr_econs; [| exact (ewr_econs _ _ (vwr_pred _ hx) hr)].
  intros sigma; apply Hnr; [exact (ewr_venv _ _ hr) | exact (vwr_shift _ _ hz) |].
  exact (vwr_shift _ _ (vwr_pred _ hx)).
Qed.

Lemma ws_sumrec_S : ws_sumrec (S n).
Proof.
  wr_ih IH.
  intros C l r rho delta x hr hx; cbn [vsumrec]; pose proof (hx dvar) as hx0.
  destruct (x dvar) as [t | A rho1 delta1 e | | | | | | | a | a | |];
    try exact wrs_abort; try exact I.
  - destruct A; try exact wrs_abort; destruct hx0 as (h1 & h2 & h3).
    repeat match goal with |- rwr (match ?x with _ => _ end) => destruct x end; try exact I.
    exact (Hrf _ _ _ _ (ewr_econs _ _ hx hr) (wr_sumrec _ _ _ _ h1) I).
  - exact (Hev _ _ _ (ewr_econs _ _ (vwr_out _ hx) hr) dvar).
  - exact (Hev _ _ _ (ewr_econs _ _ (vwr_out _ hx) hr) dvar).
Qed.

Lemma ws_idJ_S : ws_idJ (S n).
Proof.
  wr_ih IH.
  intros A C c rho delta x hr hx; cbn [vidJ]; pose proof (hx dvar) as hx0.
  destruct (x dvar) as [t | A0 rho1 delta1 e | | | | | | | | | c0 a |];
    try exact wrs_abort; try exact I.
  - destruct A0; try exact wrs_abort; destruct hx0 as (h1 & h2 & h3).
    repeat match goal with |- rwr (match ?x with _ => _ end) => destruct x end; try exact I.
    refine (Hrf _ _ _ _ _ (wr_idJ _ _ _ _ h1) I).
    apply ewr_econs; [| exact hr]; intros s; cbn [rwr]; split; [exact (Hev _ _ _ h3 s) | exact (hx s)].
  - exact (Hev _ _ _ (ewr_econs _ _ (vwr_idpath _ hx) hr) dvar).
Qed.

End Step.
