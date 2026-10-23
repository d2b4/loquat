(** The fuel of C4-SNe's readback suffices: readback with any fuel at
    least [fuel T v] gives what [fuel T v] gives, for values that
    evaluation produces. [rdepth] reads the line of a path type at
    [dscons (dvar 0) dvar], which identifies the line's dimension with
    the first one of the context, while readback reads it at a fresh
    variable; the two readings have the same depth, since one renames
    the dimension variables of the other.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4) of the experiment "Injectivity
    under a cubical universe" (docs/system-map.md, "Experiments"). The
    relation [rren c] holds of two readings when the second is the
    first with its dimension variables renamed by [c], up to the terms
    in neutral readings, of which it keeps only whether they are
    [true] or [false]; evaluation preserves it, as it preserves
    equality of readings in EvalLaws.v.

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.EvalLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses_SNe Require Export EvalLaws.

(** * Readings along a renaming *)

(** A renaming sends dimension variables to dimension variables. *)
Definition dren (c : stage) : Prop := forall n, exists k, c n = dvar k.

(** Two terms are alike when both or neither are [true], and both or
    neither are [false]: all that [rif] reads of a neutral reading. *)
Definition sameb (t t' : tm) : Prop :=
  (t = ttrue <-> t' = ttrue) /\ (t = tfalse <-> t' = tfalse).

Fixpoint rren (c : stage) (a b : rd) : Prop :=
  match a, b with
  | RNf t, RNf t' => sameb t t'
  | RPath f, RPath g => forall r, rren c (f r) (g (dsubst c r))
  | RCode A, RCode B => rtren c A B
  | _, _ => False
  end
with rtren (c : stage) (A B : rty) : Prop :=
  match A, B with
  | RTBool, RTBool => True
  | RTPath L e0 e1, RTPath L' e0' e1' =>
      (forall r, rtren c (L r) (L' (dsubst c r))) /\ rren c e0 e0' /\ rren c e1 e1'
  | RTU, RTU => True
  | RTNe _, RTNe _ => True
  | _, _ => False
  end.

Lemma sameb_refl t : sameb t t.
Proof. split; reflexivity. Qed.

Lemma sameb_papp t t' r r' : sameb (papp t r) (papp t' r').
Proof. split; split; intros H; discriminate H. Qed.

Lemma decode_ren c a b : rren c a b -> rtren c (decode a) (decode b).
Proof. destruct a, b; simpl; intros; try contradiction; auto. Qed.

Lemma rapp_ren c a b r : rren c a b -> rren c (rapp a r) (rapp b (dsubst c r)).
Proof. destruct a, b; simpl; intros; try contradiction; auto using sameb_papp, sameb_refl. Qed.

Lemma rline_ren c A B r : rtren c A B -> rtren c (rline A r) (rline B (dsubst c r)).
Proof. destruct A, B; simpl; try contradiction; auto; now intros [H _]. Qed.

Lemma rend0_ren c A B : rtren c A B -> rren c (rend0 A) (rend0 B).
Proof. destruct A, B; simpl; try contradiction; auto using sameb_refl; tauto. Qed.

Lemma rend1_ren c A B : rtren c A B -> rren c (rend1 A) (rend1 B).
Proof. destruct A, B; simpl; try contradiction; auto using sameb_refl; tauto. Qed.

Lemma rreflect_ren c A B e e' :
  dren c -> rtren c A B -> sameb e e' -> rren c (rreflect A e) (rreflect B e').
Proof.
  intros Hc; revert B e e'; induction A as [| L IH e0 e1 | | e0]; intros [] e e' H He;
    simpl in *; try contradiction; auto.
  destruct H as (HL & H0 & H1); intros [| | j]; simpl; auto.
  destruct (Hc j) as [k Hk]; rewrite Hk; apply IH; [| apply sameb_papp].
  specialize (HL (dvar j)); simpl in HL; rewrite Hk in HL; exact HL.
Qed.

Lemma rif_ren c b b' a1 a1' a2 a2' n n' :
  rren c b b' -> rren c a1 a1' -> rren c a2 a2' -> (forall e e', rren c (n e) (n' e')) ->
  rren c (rif b a1 a2 n) (rif b' a1' a2' n').
Proof.
  destruct b as [t | |], b' as [t' | |]; intros Hb H1 H2 Hn; simpl in Hb;
    try contradiction; try (simpl; exact (sameb_refl _)).
  destruct Hb as [Ht Hf].
  destruct (rif_cases t a1 a2 n) as [[-> E] | [[-> E] | E]].
  - rewrite (proj1 Ht eq_refl); exact H1.
  - rewrite (proj1 Hf eq_refl); exact H2.
  - destruct (rif_cases t' a1' a2' n') as [[-> E'] | [[-> E'] | E']].
    + rewrite (proj2 Ht eq_refl); exact H1.
    + rewrite (proj2 Hf eq_refl); exact H2.
    + rewrite E, E'; apply Hn.
Qed.

(** A renaming that fixes the first variable keeps the depth, which
    reads lines at it. *)
Lemma depth_ren_all c :
  c 0 = dvar 0 ->
  (forall a b, rren c a b -> vdepth a = vdepth b) /\
  (forall A B, rtren c A B -> rdepth A = rdepth B).
Proof.
  intros Hc; apply rd_rty_mut;
    [intros t [] H | intros f IH [] H | intros A IH [] H | intros [] H
    | intros L IH e0 IH0 e1 IH1 [] H | intros [] H | intros e [] H];
    simpl in *; try contradiction; auto.
  - specialize (H (dvar 0)); simpl in H; rewrite Hc in H; now rewrite (IH _ _ H).
  - destruct H as (HL & H0 & H1).
    pose proof (HL (dvar 0)) as Hx; simpl in Hx; rewrite Hc in Hx.
    rewrite (IH _ _ Hx), (IH d0 _ (HL _)), (IH d1 _ (HL _)), (IH0 _ H0), (IH1 _ H1);
      reflexivity.
Qed.

Lemma vdepth_ren c a b : c 0 = dvar 0 -> rren c a b -> vdepth a = vdepth b.
Proof. intros Hc; apply (depth_ren_all c Hc). Qed.

Lemma rdepth_ren c A B : c 0 = dvar 0 -> rtren c A B -> rdepth A = rdepth B.
Proof. intros Hc; apply (depth_ren_all c Hc). Qed.

(** * Values along a renaming *)

(** [v] over the dimensions of one context and [w] over those of
    another, related by the renaming [c] between them: at stages [s]
    and [s'] that commute with [c] and a renaming [c'], the readings
    are related along [c']. With [c] the identity, the relation says
    that [v] reads alike at stages that differ by a renaming. *)
Definition vren (c : stage) (v w : val) : Prop :=
  forall s s' c', dren c' -> seq (dcomp s' c) (dcomp c' s) -> rren c' (v s) (w s').

Definition tren (c : stage) (T T' : tval) : Prop :=
  forall s s' c', dren c' -> seq (dcomp s' c) (dcomp c' s) -> rtren c' (T s) (T' s').

Definition eren (c : stage) (rho rho' : nat -> val) : Prop :=
  forall n, vren c (rho n) (rho' n).

Lemma seq_ren s s' c c' r :
  seq (dcomp s' c) (dcomp c' s) -> dsubst s' (dsubst c r) = dsubst c' (dsubst s r).
Proof. intros H; destruct r as [| | n]; simpl; auto; apply H. Qed.

Lemma seq_ren_id c : seq (dcomp dvar c) (dcomp c dvar).
Proof. intros n; unfold dcomp; simpl; apply dsubst_id. Qed.

Lemma seq_ren_cons c c' s s' delta delta' r :
  seq delta' (dcomp c delta) -> seq (dcomp s' c) (dcomp c' s) ->
  seq (dscons (dsubst c' r) (dcomp s' delta')) (dcomp c' (dscons r (dcomp s delta))).
Proof.
  intros Hd Hs [| n]; unfold dcomp; simpl; [reflexivity |].
  rewrite (Hd n); unfold dcomp; apply seq_ren, Hs.
Qed.

Lemma eren_venv c c' rho rho' s s' :
  eren c rho rho' -> seq (dcomp s' c) (dcomp c' s) -> eren c' (venv s rho) (venv s' rho').
Proof.
  intros H Hs n u u' c'' Hc'' Hu; unfold venv, vshift; apply H; [exact Hc'' |].
  intros k; unfold dcomp at 1 3; rewrite !dsubst_dcomp.
  unfold dcomp; rewrite <- (seq_ren u u' c' c'' (s k) Hu); f_equal; apply Hs.
Qed.

Lemma eren_econs c v v' rho rho' :
  vren c v v' -> eren c rho rho' -> eren c (econs v rho) (econs v' rho').
Proof. intros Hv H [| n]; [exact Hv | apply H]. Qed.

Lemma vren_dummy c : vren c vdummy vdummy.
Proof. intros s s' c' _ _; apply sameb_refl. Qed.

(** * Evaluation along a renaming *)

Lemma eval_rren_all :
  (forall A rho rho' delta delta' c, dren c -> eren c rho rho' ->
     seq delta' (dcomp c delta) -> tren c (evalty A rho delta) (evalty A rho' delta')) /\
  (forall t rho rho' delta delta' c, dren c -> eren c rho rho' ->
     seq delta' (dcomp c delta) -> vren c (eval t rho delta) (eval t rho' delta')).
Proof.
  apply ty_tm_mut; intros; intros s s' c' Hc' Hs; simpl;
    try exact I; try exact (sameb_refl _).
  - (* TPath *)
    split; [| split; [apply (H0 _ _ _ _ c) | apply (H1 _ _ _ _ c)]; auto].
    intros r; apply (H _ _ _ _ c'); auto using seq_ren_id.
    + apply eren_venv with c; auto.
    + apply seq_ren_cons with c; auto.
  - (* TEl *) apply decode_ren, (H _ _ _ _ c); auto.
  - (* var *) apply H0; auto.
  - (* tif *)
    apply rif_ren; [apply (H0 _ _ _ _ c) | apply (H1 _ _ _ _ c) | apply (H2 _ _ _ _ c) | ];
      auto; intros e e'.
    unfold ifneu; apply rreflect_ren; [exact Hc' | | split; split; discriminate].
    apply (H _ _ _ _ c); auto using eren_econs, vren_dummy.
  - (* plam *)
    intros r; apply (H _ _ _ _ c'); auto using seq_ren_id.
    + apply eren_venv with c; auto.
    + apply seq_ren_cons with c; auto.
  - (* papp *)
    assert (E : dsubst s' (dsubst delta' d) = dsubst c' (dsubst s (dsubst delta d))).
    { rewrite (dsubst_seq _ _ d H2), dsubst_dcomp; apply seq_ren, Hs. }
    rewrite E; apply rapp_ren, (H _ _ _ _ c); auto.
  - (* cpath *)
    split; [| split; [apply (H0 _ _ _ _ c) | apply (H1 _ _ _ _ c)]; auto].
    intros r; apply decode_ren, (H _ _ _ _ c'); auto using seq_ren_id.
    + apply eren_venv with c; auto.
    + apply seq_ren_cons with c; auto.
Qed.

Lemma evalty_rren A rho delta :
  eren dvar rho rho -> tren dvar (evalty A rho delta) (evalty A rho delta).
Proof.
  intros H; apply eval_rren_all; [intros n; now exists n | exact H | ].
  apply seq_sym, dcomp_id_l.
Qed.

Lemma eval_rren t rho delta :
  eren dvar rho rho -> vren dvar (eval t rho delta) (eval t rho delta).
Proof.
  intros H; apply eval_rren_all; [intros n; now exists n | exact H | ].
  apply seq_sym, dcomp_id_l.
Qed.

Lemma env_rren Gamma xi : eren dvar (env Gamma xi) (env Gamma xi).
Proof.
  revert xi; induction Gamma as [| A Gamma IH]; intros xi; simpl.
  - intros n s s' c' _ _; apply sameb_refl.
  - apply eren_econs; [| apply IH].
    intros s s' c' Hc' Hs; apply rreflect_ren; [exact Hc' | | apply sameb_refl].
    apply evalty_rren; auto.
Qed.

(** * The parts that readback reads *)

Lemma tline_ren T : tren dvar T T -> tren dvar (tline T) (tline T).
Proof.
  intros H s s' c' Hc' Hs; unfold tline.
  assert (E : s' 0 = dsubst c' (s 0)) by apply Hs.
  rewrite E; apply rline_ren, H; [exact Hc' |].
  intros n; apply Hs.
Qed.

Lemma vline_ren v : vren dvar v v -> vren dvar (vline v) (vline v).
Proof.
  intros H s s' c' Hc' Hs; unfold vline.
  assert (E : s' 0 = dsubst c' (s 0)) by apply Hs.
  rewrite E; apply rapp_ren, H; [exact Hc' |].
  intros n; apply Hs.
Qed.

Lemma tend_ren r T : r = d0 \/ r = d1 -> tren dvar T T -> tren dvar (tend r T) (tend r T).
Proof.
  intros Hr H s s' c' Hc' Hs; unfold tend.
  replace r with (dsubst c' r) at 2 by (destruct Hr; subst; reflexivity).
  apply rline_ren, H; auto.
Qed.

Lemma vend0_ren T : tren dvar T T -> vren dvar (vend0 T) (vend0 T).
Proof. intros H s s' c' Hc' Hs; apply rend0_ren, H; auto. Qed.

Lemma vend1_ren T : tren dvar T T -> vren dvar (vend1 T) (vend1 T).
Proof. intros H s s' c' Hc' Hs; apply rend1_ren, H; auto. Qed.

Lemma vdecode_ren v : vren dvar v v -> tren dvar (vdecode v) (vdecode v).
Proof. intros H s s' c' Hc' Hs; apply decode_ren, H; auto. Qed.

(** * Depth at a fresh variable *)

(** The contraction of the first two dimensions, at which [rdepth]
    reads a line. *)
Definition contr : stage := dscons (dvar 0) dvar.

Lemma dren_contr : dren contr.
Proof. intros [| n]; [now exists 0 | now exists n]. Qed.

Lemma dren_id : dren dvar.
Proof. intros n; now exists n. Qed.

Lemma tren_seq T s s' : tren dvar T T -> seq s s' -> rtren dvar (T s) (T s').
Proof.
  intros H Hs; apply H; [apply dren_id |].
  intros n; unfold dcomp; simpl; rewrite dsubst_id; symmetry; apply Hs.
Qed.

Lemma vren_seq v s s' : vren dvar v v -> seq s s' -> rren dvar (v s) (v s').
Proof.
  intros H Hs; apply H; [apply dren_id |].
  intros n; unfold dcomp; simpl; rewrite dsubst_id; symmetry; apply Hs.
Qed.

Lemma rdepth_tline T : tren dvar T T -> rdepth (tline T dvar) = rdepth (rline (T dvar) (dvar 0)).
Proof.
  intros H.
  rewrite (rdepth_ren contr _ _ eq_refl (tline_ren T H dvar contr contr dren_contr
    (seq_refl _))).
  unfold tline; apply (rdepth_ren dvar _ _ eq_refl), (rline_ren dvar _ _ (dvar 0)).
  apply tren_seq; [exact H | intros [| n]; reflexivity].
Qed.

Lemma vdepth_vline v : vren dvar v v -> vdepth (vline v dvar) = vdepth (rapp (v dvar) (dvar 0)).
Proof.
  intros H.
  rewrite (vdepth_ren contr _ _ eq_refl (vline_ren v H dvar contr contr dren_contr
    (seq_refl _))).
  unfold vline; apply (vdepth_ren dvar _ _ eq_refl), (rapp_ren dvar _ _ (dvar 0)).
  apply vren_seq; [exact H | intros [| n]; reflexivity].
Qed.

Lemma vdepth_rapp a : vdepth (rapp a (dvar 0)) <= vdepth a.
Proof. destruct a; simpl; lia. Qed.

Lemma rdepth_decode a : rdepth (decode a) <= vdepth a.
Proof. destruct a; simpl; lia. Qed.

(** * Readback is stable in its fuel *)

Lemma readback_fuel_all n :
  (forall m T v, tren dvar T T -> vren dvar v v -> fuel T v <= n -> fuel T v <= m ->
     readback n T v = readback m T v) /\
  (forall m T, tren dvar T T -> tfuel T <= n -> tfuel T <= m ->
     readback_code n T = readback_code m T).
Proof.
  induction n as [| n IH]; [unfold fuel, tfuel; split; intros; lia |].
  split; [intros [| m] T v HT Hv Hn Hm | intros [| m] T HT Hn Hm];
    unfold fuel, tfuel in *; try lia; simpl.
  - destruct (T dvar) as [| L e0 e1 | |] eqn:E; try reflexivity.
    + f_equal; apply IH; auto using tline_ren, vline_ren;
        rewrite rdepth_tline, vdepth_vline, E by auto; simpl in *;
        pose proof (vdepth_rapp (v dvar)); lia.
    + apply IH; auto using vdecode_ren; unfold vdecode; simpl in *;
        pose proof (rdepth_decode (v dvar)); lia.
  - destruct (T dvar) as [| L e0 e1 | |] eqn:E; try reflexivity.
    assert (HL : S (rdepth (tline T dvar)) <= rdepth (RTPath L e0 e1)) by
      (rewrite rdepth_tline, E by auto; simpl; lia).
    assert (H0 : S (rdepth (tend d0 T dvar) + vdepth (vend0 T dvar))
                 <= rdepth (RTPath L e0 e1)) by
      (unfold tend, vend0; rewrite E; simpl; lia).
    assert (H1 : S (rdepth (tend d1 T dvar) + vdepth (vend1 T dvar))
                 <= rdepth (RTPath L e0 e1)) by
      (unfold tend, vend1; rewrite E; simpl; lia).
    f_equal; apply IH; auto using tline_ren, tend_ren, vend0_ren, vend1_ren; lia.
Qed.

Lemma readback_fuel n T v :
  tren dvar T T -> vren dvar v v -> fuel T v <= n ->
  readback n T v = readback (fuel T v) T v.
Proof. intros; apply (readback_fuel_all n); auto. Qed.

Lemma readback_code_fuel n T :
  tren dvar T T -> tfuel T <= n -> readback_code n T = readback_code (tfuel T) T.
Proof. intros; apply (readback_fuel_all n); auto. Qed.

Lemma readback_ty_fuel_le n m T :
  tren dvar T T -> tfuel T <= n -> tfuel T <= m -> readback_ty n T = readback_ty m T.
Proof.
  revert m T; induction n as [| n IH]; intros [| m] T HT Hn Hm; unfold tfuel in *;
    try lia; simpl.
  destruct (T dvar) as [| L e0 e1 | |] eqn:E; try reflexivity.
  f_equal; [apply IH | apply (readback_fuel_all n) .. ];
    auto using tline_ren, tend_ren, vend0_ren, vend1_ren;
    unfold tfuel, fuel, tend, vend0, vend1; try rewrite rdepth_tline by auto;
    rewrite E; simpl in *; lia.
Qed.

Lemma readback_ty_fuel n T :
  tren dvar T T -> tfuel T <= n -> readback_ty n T = readback_ty (tfuel T) T.
Proof. intros; apply readback_ty_fuel_le; auto. Qed.

(** * The normalization function *)

Lemma norm_fuel Gamma A t n :
  let T := evalty A (env Gamma (fun n => n)) dvar in
  let v := eval t (env Gamma (fun n => n)) dvar in
  fuel T v <= n -> readback n T v = norm Gamma A t.
Proof.
  intros T v H; apply readback_fuel; [apply evalty_rren, env_rren | apply eval_rren, env_rren
    | exact H].
Qed.

Lemma normty_fuel Gamma A n :
  let T := evalty A (env Gamma (fun n => n)) dvar in
  tfuel T <= n -> readback_ty n T = normty Gamma A.
Proof. intros T H; apply readback_ty_fuel; [apply evalty_rren, env_rren | exact H]. Qed.
