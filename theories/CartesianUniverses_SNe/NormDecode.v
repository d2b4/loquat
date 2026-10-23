(** The normal type of a decoding [TEl a] in C4-SNe is the decoding
    [decty] of the normal form of [a] at the universe: [bool] for the
    code of [bool], a path type for the code of a path type, and [TEl e]
    for a neutral code [e]. The readback of a type and that of its code
    agree so on readings that evaluation produces, whose codes never
    decode to the universe and whose neutral terms are never codes.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4b) of the experiment "Injectivity
    under a cubical universe" (docs/system-map.md, "Experiments").

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses_SNe Require Export Fuel.
Import ListNotations.

(** * The decoding of a normal code *)

Fixpoint decty (t : tm) : ty :=
  match t with
  | cbool _ => TBool
  | cpath a a0 a1 => TPath (decty a) a0 a1
  | e => TEl e
  end.

(** A term that is not a code. *)
Definition notcode (t : tm) : Prop :=
  match t with cbool _ | cpath _ _ _ => False | _ => True end.

(** * Readings with no code of the universe *)

(** [rnu a]: the codes in [a] never decode to the universe, and its
    neutral terms are not codes; [rtok A] says the same of the
    endpoints and lines of [A], which may be the universe. *)
Fixpoint rnu (a : rd) : Prop :=
  match a with
  | RNf t => notcode t
  | RPath f => forall r, rnu (f r)
  | RCode A => rtnu A
  end
with rtnu (A : rty) : Prop :=
  match A with
  | RTPath L e0 e1 => (forall r, rtnu (L r)) /\ rnu e0 /\ rnu e1
  | RTU => False
  | RTNe e => notcode e
  | RTBool => True
  end.

Fixpoint rtok (A : rty) : Prop :=
  match A with
  | RTPath L e0 e1 => (forall r, rtok (L r)) /\ rnu e0 /\ rnu e1
  | _ => True
  end.

Lemma rtnu_rtok A : rtnu A -> rtok A.
Proof.
  revert A; fix IH 1; intros [| L e0 e1 | | e]; cbn; [tauto | | tauto | tauto].
  intros (HL & H0 & H1); split; [intros r; apply IH, HL | tauto].
Qed.

Lemma rnu_decode a : rnu a -> rtnu (decode a).
Proof. destruct a; cbn; tauto. Qed.

Lemma rnu_rapp a r : rnu a -> rnu (rapp a r).
Proof. destruct a; cbn; [intros; exact I | intros H; apply H | intros; exact I]. Qed.

Lemma rtnu_rline A r : rtnu A -> rtnu (rline A r).
Proof. destruct A; cbn; [intros; exact I | intros H; apply H | tauto | intros; exact I]. Qed.

Lemma rnu_rreflect A e : rtok A -> notcode e -> rnu (rreflect A e).
Proof.
  revert A e; fix IH 1; intros [| L e0 e1 | | e'] e; cbn; try tauto.
  intros (HL & H0 & H1) He [| | j]; [exact H0 | exact H1 |].
  apply IH; [apply HL | exact I].
Qed.

Lemma rnu_rif b a1 a2 neu :
  rnu a1 -> rnu a2 -> (forall e, rnu (neu e)) -> rnu (rif b a1 a2 neu).
Proof. intros H1 H2 H; destruct b as [t | |]; cbn; [destruct t; auto | exact I | exact I]. Qed.

(** * Evaluation produces such readings *)

Definition enu (rho : nat -> val) : Prop := forall n sigma, rnu (rho n sigma).

Lemma enu_venv tau rho : enu rho -> enu (venv tau rho).
Proof. intros H n sigma; apply H. Qed.

Lemma enu_econs v rho : (forall sigma, rnu (v sigma)) -> enu rho -> enu (econs v rho).
Proof. intros Hv H [| n] sigma; [apply Hv | apply H]. Qed.

Lemma eval_rnu_all :
  (forall A rho delta, enu rho -> forall sigma, rtok (evalty A rho delta sigma)) /\
  (forall t rho delta, enu rho -> forall sigma, rnu (eval t rho delta sigma)).
Proof.
  apply ty_tm_mut; intros; cbn; try exact I.
  - (* TPath *)
    split; [intros r; apply H, enu_venv, H2 | split; [apply H0 | apply H1]; exact H2].
  - (* TEl *) apply rtnu_rtok, rnu_decode, H, H0.
  - (* var *) apply H.
  - (* tif *)
    apply rnu_rif; [apply H1, H3 | apply H2, H3 |].
    intros e; unfold ifneu; apply rnu_rreflect; [apply H, enu_econs, H3; intros; exact I | exact I].
  - (* plam *) intros r; apply H, enu_venv, H0.
  - (* papp *) apply rnu_rapp, H, H0.
  - (* cpath *)
    split; [intros r; apply rnu_decode, H, enu_venv, H2 | split; [apply H0 | apply H1]; exact H2].
Qed.

Lemma env_rnu Gamma xi : enu (env Gamma xi).
Proof.
  revert xi; induction Gamma as [| A Gamma IH]; intros xi; cbn [env].
  - intros n sigma; exact I.
  - apply enu_econs; [| apply IH].
    intros sigma; apply rnu_rreflect; [apply (proj1 eval_rnu_all), IH | exact I].
Qed.

(** * Readback of a type and of its code *)

(** With enough fuel, reading back a type gives the decoding of reading
    it back as a code, when no code in it decodes to the universe. *)
Lemma readback_ty_code n T :
  tren dvar T T -> (forall sigma, rtnu (T sigma)) -> tfuel T <= n ->
  readback_ty n T = decty (readback_code n T).
Proof.
  revert T; induction n as [| n IH]; intros T HT HU Hn; unfold tfuel in Hn; [lia |].
  cbn [readback_ty readback_code].
  pose proof (HU dvar) as H0.
  destruct (T dvar) as [| L e0 e1 | | e] eqn:E; cbn in H0 |- *; [reflexivity | | contradiction |].
  - f_equal; apply IH; [apply tline_ren, HT | intros sigma; apply rtnu_rline, HU |].
    unfold tfuel; rewrite rdepth_tline by exact HT; rewrite E; cbn in Hn |- *; lia.
  - destruct e; first [contradiction | reflexivity].
Qed.

(** * The normal type of a decoding *)

(** The normal type of [TEl a] is the decoding of the normal form of
    [a] at the universe. *)
Theorem normty_El Gamma a : normty Gamma (TEl a) = decty (norm Gamma (TU 0) a).
Proof.
  set (E := env Gamma (fun n => n)); set (v := eval a E dvar).
  assert (Hv : vren dvar v v) by (apply eval_rren, env_rren).
  assert (HU : forall sigma, rtnu (vdecode v sigma))
    by (intros sigma; apply rnu_decode, (proj2 eval_rnu_all), env_rnu).
  pose proof (rdepth_decode (v dvar)) as D.
  unfold normty, norm; fold E; fold v.
  change (evalty (TEl a) E dvar) with (vdecode v).
  unfold fuel; cbn [readback evalty rdepth].
  rewrite (readback_ty_fuel_le (tfuel (vdecode v)) (S (vdepth (v dvar))) (vdecode v));
    [| apply vdecode_ren, Hv | apply le_n | unfold tfuel, vdecode; lia].
  apply readback_ty_code; [apply vdecode_ren, Hv | exact HU | unfold tfuel, vdecode; lia].
Qed.
