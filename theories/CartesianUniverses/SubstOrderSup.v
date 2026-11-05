(** The other direction of SubstOrder.v's order of C4's readings: [rsup
    g a b] holds when [a] is [b] with some readings undefined, except
    that a closure, a code or a reflected neutral of [b] may hold its
    term or type under a substitution of terms [sg], where [a]'s holds
    it under an environment below the values of [sg]'s terms at the fuel
    [S g]; its reflexivity, its composition with FuelOrder.v's order and
    Similarity.v's similarity, and its laws. So a value under an
    environment is below the value under the substitution at a larger
    fuel (EvalSubstSup.v). Part (n3d8h3c3) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C4's SubstOrder.v and
    SubstOrderLaws.v, with the sides swapped: there an environment is
    above the substitution's values at every fuel up to the grade, since
    a closure under a substitution is applied at fuels below it; here
    one fuel, the grade's successor, bounds the environment's values,
    since the substituted side may take as much more fuel as it needs,
    and the successor reads a variable under the identity substitution.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.SubstOrderLaws, CartesianUniverses.EvalRen,
    CartesianUniverses.EvalStage, CartesianUniverses.ReadingLaws,
    CartesianUniverses.Fuel, CartesianUniverses.SubstLaws,
    CartesianUniverses.SyntaxLaws, CartesianInterval.Faces,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces Decision.
From Loquat.CartesianUniverses Require Export SubstOrderLaws.
From Loquat.CartesianUniverses Require Import EvalRen EvalStage ReadingLaws Fuel SubstLaws SyntaxLaws.

(** * The relation *)

(** It recurs on its left argument, whose closures' environments hold
    the readings it is defined on. *)
Fixpoint rsup (g : nat) (a b : rd) {struct a} : Prop :=
  match a, b with
  | RBot, _ => True
  | RNf t, RNf t' => t = t'
  | RNe A' rho' delta' e', RNe A rho delta e =>
      e' = e /\ exists sg tau, A = ty_subst sg (ty_dsubst tau A') /\
        seq (dcomp delta tau) delta' /\
        forall k sigma, rsup g (rho' k sigma) (eval (S g) (sg k) rho delta sigma)
  | RLam t' rho' delta', RLam t rho delta =>
      exists sg tau, t = tm_subst (up sg) (tm_dsubst tau t') /\
        seq (dcomp delta tau) delta' /\
        forall k sigma, rsup g (rho' k sigma) (eval (S g) (sg k) rho delta sigma)
  | RPair a1 a2, RPair b1 b2 => rsup g a1 b1 /\ rsup g a2 b2
  | RPath f, RPath f' => forall r, rsup g (f r) (f' r)
  | RGlue a1, RGlue b1 => rsup g a1 b1
  | RHcom r r' c t u, RHcom r2 r2' c2 t2 u2 =>
      r = r2 /\ r' = r2' /\ c = c2 /\ (forall sigma, rsup g (t sigma) (t2 sigma)) /\
        forall sigma, rsup g (u sigma) (u2 sigma)
  | RCode A' rho' delta', RCode A rho delta =>
      exists sg tau, A = ty_subst sg (ty_dsubst tau A') /\
        seq (dcomp delta tau) delta' /\
        forall k sigma, rsup g (rho' k sigma) (eval (S g) (sg k) rho delta sigma)
  | _, _ => False
  end.

Definition vsup (g : nat) (v v' : val) : Prop := forall sigma, rsup g (v sigma) (v' sigma).

(** [env_sup g sg ρ δ ρ']: [ρ'] is below the values of the terms of
    [sg] under [ρ] and [δ] at the fuel [S g]. *)
Definition env_sup (g : nat) (sg : nat -> tm) (rho : nat -> val) (delta : stage)
  (rho' : nat -> val) : Prop :=
  forall k sigma, rsup g (rho' k sigma) (eval (S g) (sg k) rho delta sigma).

Lemma rsup_bot g b : rsup g RBot b.
Proof. destruct b; exact I. Qed.

(** * Reflexivity and the orders it includes *)

Lemma rsup_of_rle g a : forall b, rle a b -> rsup g a b.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' c t IHt u IHu
                 | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | b1 b2 | f0 | b0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |] H;
    cbn in H |- *; try easy; try (injection H as ->; reflexivity).
  - destruct H as (-> & Hd & -> & Hr); split; [reflexivity |].
    exists var, dvar; split; [symmetry; apply ty_subst_id_dvar |].
    split; [intros i; rewrite (dcomp_id_r delta0 i); symmetry; apply Hd |].
    intros k sigma; apply IH, Hr.
  - destruct H as (-> & Hd & Hr); exists var, dvar; split; [symmetry; apply tm_subst_up_id |].
    split; [intros i; rewrite (dcomp_id_r delta0 i); symmetry; apply Hd |].
    intros k sigma; apply IH, Hr.
  - destruct H; split; [apply IH1 | apply IH2]; assumption.
  - intros r; apply IH, H.
  - apply IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; intros s; [apply IHt, Ht | apply IHu, Hu].
  - destruct H as (-> & Hd & Hr); exists var, dvar; split; [symmetry; apply ty_subst_id_dvar |].
    split; [intros i; rewrite (dcomp_id_r delta0 i); symmetry; apply Hd |].
    intros k sigma; apply IH, Hr.
Qed.

Lemma rsup_refl g a : rsup g a a.
Proof. apply rsup_of_rle, rle_refl. Qed.

Lemma vsup_refl g v : vsup g v v.
Proof. intros sigma; apply rsup_refl. Qed.

(** * Composition with the order of the fuel and with similarity *)

Lemma rsup_le_l g a : forall a' b, rle a' a -> rsup g a b -> rsup g a' b.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' c t IHt u IHu
                 | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | b1 b2 | f0 | b0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |]
      [t2 | A2 rho2 delta2 e2 | t2 rho2 delta2 | c1 c2 | f2 | x0 | r2 r2' cb t3 u3 | A2 rho2 delta2 |] Hab Hbc;
    cbn in Hab, Hbc |- *; try easy;
    try (repeat match goal with H : RNf _ = RNf _ |- _ => injection H as H end; subst; reflexivity).
  - destruct Hab as (-> & Hd & -> & Hr); destruct Hbc as (-> & sg & tau & -> & Hs & Hv).
    split; [reflexivity |]; exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite (Hs i); symmetry; apply Hd.
    + intros k sigma; exact (IH k sigma _ _ (Hr k sigma) (Hv k sigma)).
  - destruct Hab as (-> & Hd & Hr); destruct Hbc as (sg & tau & -> & Hs & Hv).
    exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite (Hs i); symmetry; apply Hd.
    + intros k sigma; exact (IH k sigma _ _ (Hr k sigma) (Hv k sigma)).
  - destruct Hab, Hbc; split; [eapply IH1 | eapply IH2]; eassumption.
  - intros r; eapply IH; [apply Hab | apply Hbc].
  - eapply IH; eassumption.
  - destruct Hab as (-> & -> & -> & Ht & Hu); destruct Hbc as (-> & -> & -> & Ht' & Hu').
    repeat split; intros s; [eapply IHt; [apply Ht | apply Ht'] | eapply IHu; [apply Hu | apply Hu']].
  - destruct Hab as (-> & Hd & Hr); destruct Hbc as (sg & tau & -> & Hs & Hv).
    exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite (Hs i); symmetry; apply Hd.
    + intros k sigma; exact (IH k sigma _ _ (Hr k sigma) (Hv k sigma)).
Qed.

Lemma rsup_le_r g a : forall b c, rsup g a b -> rle b c -> rsup g a c.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' c t IHt u IHu
                 | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | b1 b2 | f0 | b0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |]
      [t2 | A2 rho2 delta2 e2 | t2 rho2 delta2 | c1 c2 | f2 | x0 | r2 r2' cb t3 u3 | A2 rho2 delta2 |] Hab Hbc;
    cbn in Hab, Hbc |- *; try easy;
    try (repeat match goal with H : RNf _ = RNf _ |- _ => injection H as H end; subst; reflexivity).
  - destruct Hbc as (-> & Hd & -> & Hr); destruct Hab as (-> & sg & tau & -> & Hs & Hv).
    split; [reflexivity |]; exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite <- (Hs i); unfold dcomp; symmetry; apply dsubst_seq; exact Hd.
    + intros k sigma; apply (IH k sigma _ _ (Hv k sigma)).
      exact (proj1 (fuel_mono (S g) (S g) (le_n _)) _ _ _ _ _ Hr Hd sigma).
  - destruct Hbc as (-> & Hd & Hr); destruct Hab as (sg & tau & -> & Hs & Hv).
    exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite <- (Hs i); unfold dcomp; symmetry; apply dsubst_seq; exact Hd.
    + intros k sigma; apply (IH k sigma _ _ (Hv k sigma)).
      exact (proj1 (fuel_mono (S g) (S g) (le_n _)) _ _ _ _ _ Hr Hd sigma).
  - destruct Hab, Hbc; split; [eapply IH1 | eapply IH2]; eassumption.
  - intros r; eapply IH; [apply Hab | apply Hbc].
  - eapply IH; eassumption.
  - destruct Hbc as (-> & -> & -> & Ht & Hu); destruct Hab as (-> & -> & -> & Ht' & Hu').
    repeat split; intros s; [eapply IHt; [apply Ht' | apply Ht] | eapply IHu; [apply Hu' | apply Hu]].
  - destruct Hbc as (-> & Hd & Hr); destruct Hab as (sg & tau & -> & Hs & Hv).
    exists sg, tau; split; [reflexivity | split].
    + intros i; rewrite <- (Hs i); unfold dcomp; symmetry; apply dsubst_seq; exact Hd.
    + intros k sigma; apply (IH k sigma _ _ (Hv k sigma)).
      exact (proj1 (fuel_mono (S g) (S g) (le_n _)) _ _ _ _ _ Hr Hd sigma).
Qed.

Lemma rsup_sim_r g a : forall b c, rsup g a b -> rsim c b -> rsup g a c.
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' c t IHt u IHu
                 | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | b1 b2 | f0 | b0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |]
      [t2 | A2 rho2 delta2 e2 | t2 rho2 delta2 | c1 c2 | f2 | x0 | r2 r2' cb t3 u3 | A2 rho2 delta2 |] Hab Hbc;
    cbn in Hab, Hbc |- *; try easy;
    try (repeat match goal with H : RNf _ = RNf _ |- _ => injection H as H end; subst; reflexivity).
  - destruct Hab as (-> & sg & tau & -> & Hs & Hv); destruct Hbc as (-> & xi & tau0 & -> & Hd & Hr).
    split; [reflexivity |]; exists (fun k => tm_ren xi (tm_dsubst tau0 (sg k))), (dcomp tau0 tau).
    split; [apply ty_ren_dsubst_subst | split; [exact (seq_dcomp_trans _ _ _ _ _ Hd Hs) |]].
    intros k sigma; apply (IH k sigma _ _ (Hv k sigma)).
    exact (proj1 (eval_sim (S g)) (sg k) xi tau0 _ _ _ _ Hr Hd sigma).
  - destruct Hab as (sg & tau & -> & Hs & Hv); destruct Hbc as (xi & tau0 & -> & Hd & Hr).
    exists (fun k => tm_ren xi (tm_dsubst tau0 (sg k))), (dcomp tau0 tau).
    split; [apply tm_ren_dsubst_up | split; [exact (seq_dcomp_trans _ _ _ _ _ Hd Hs) |]].
    intros k sigma; apply (IH k sigma _ _ (Hv k sigma)).
    exact (proj1 (eval_sim (S g)) (sg k) xi tau0 _ _ _ _ Hr Hd sigma).
  - destruct Hab, Hbc; split; [eapply IH1 | eapply IH2]; eassumption.
  - intros r; eapply IH; [apply Hab | apply Hbc].
  - eapply IH; eassumption.
  - destruct Hbc as (-> & -> & -> & Ht & Hu); destruct Hab as (-> & -> & -> & Ht' & Hu').
    repeat split; intros s; [eapply IHt; [apply Ht' | apply Ht] | eapply IHu; [apply Hu' | apply Hu]].
  - destruct Hab as (sg & tau & -> & Hs & Hv); destruct Hbc as (xi & tau0 & -> & Hd & Hr).
    exists (fun k => tm_ren xi (tm_dsubst tau0 (sg k))), (dcomp tau0 tau).
    split; [apply ty_ren_dsubst_subst | split; [exact (seq_dcomp_trans _ _ _ _ _ Hd Hs) |]].
    intros k sigma; apply (IH k sigma _ _ (Hv k sigma)).
    exact (proj1 (eval_sim (S g)) (sg k) xi tau0 _ _ _ _ Hr Hd sigma).
Qed.

(** * Renaming of readings *)

Lemma rsup_ren g zeta a : forall b, rsup g a b -> rsup g (rd_ren zeta a) (rd_ren zeta b).
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a IH | r r' c t IHt u IHu
                 | A rho IH delta |];
    intros [t0 | A0 rho0 delta0 e0 | t0 rho0 delta0 | b1 b2 | f0 | b0 | r0 r0' c0 t1 u1 | A0 rho0 delta0 |] H;
    cbn in H |- *; try easy; try (subst; reflexivity).
  - destruct H as (-> & sg & tau & -> & Hd & Hr); split; [reflexivity |].
    exists sg, tau; split; [reflexivity | split; [exact Hd |]].
    intros k sigma; apply (rsup_le_r _ _ (rd_ren zeta (eval (S g) (sg k) rho0 delta0 sigma))); [apply IH, Hr |].
    apply (proj1 (eval_vren (S g) (sg k) zeta rho0 delta0 sigma)).
  - destruct H as (sg & tau & -> & Hd & Hr); exists sg, tau; split; [reflexivity | split; [exact Hd |]].
    intros k sigma; apply (rsup_le_r _ _ (rd_ren zeta (eval (S g) (sg k) rho0 delta0 sigma))); [apply IH, Hr |].
    apply (proj1 (eval_vren (S g) (sg k) zeta rho0 delta0 sigma)).
  - destruct H; split; [apply IH1 | apply IH2]; assumption.
  - intros r; apply IH, H.
  - apply IH, H.
  - destruct H as (-> & -> & -> & Ht & Hu); repeat split; intros s; [apply IHt, Ht | apply IHu, Hu].
  - destruct H as (sg & tau & -> & Hd & Hr); exists sg, tau; split; [reflexivity | split; [exact Hd |]].
    intros k sigma; apply (rsup_le_r _ _ (rd_ren zeta (eval (S g) (sg k) rho0 delta0 sigma))); [apply IH, Hr |].
    apply (proj1 (eval_vren (S g) (sg k) zeta rho0 delta0 sigma)).
Qed.

(** * Environments *)

(** Pointwise order of environments, as the identity substitution. *)
Lemma env_sup_vars g rho delta rho' : (forall k, vsup g (rho' k) (rho k)) -> env_sup g var rho delta rho'.
Proof. intros H k sigma; apply H. Qed.

Lemma env_sup_seq g sg rho delta delta' rho' :
  env_sup g sg rho delta rho' -> seq delta delta' -> env_sup g sg rho delta' rho'.
Proof.
  intros H Hd k sigma; apply (rsup_le_r _ _ _ _ (H k sigma)).
  apply (proj1 (eval_ext (S g) (sg k) rho rho delta delta' (env_req_refl _) Hd sigma)).
Qed.

(** Under the stage [s], by naturality of evaluation, for a regular
    environment. *)
Lemma env_sup_venv g s sg rho delta rho' :
  erel rho rho -> env_sup g sg rho delta rho' ->
  env_sup g sg (venv s rho) (dcomp s delta) (venv s rho').
Proof.
  intros Hrr H k sigma; apply (rsup_le_r _ _ _ _ (H k (dcomp sigma s))).
  exact (proj2 (rrel_req _ _ (rrel_sym _ _ (eval_nat (S g) (sg k) rho delta s Hrr sigma sigma (seq_refl _))))).
Qed.

Lemma env_sup_up g sg rho delta rho' x x' :
  env_sup g sg rho delta rho' -> vsup g x' x -> env_sup g (up sg) (econs x rho) delta (econs x' rho').
Proof.
  intros H Hx [| k] sigma.
  - exact (Hx sigma).
  - change (rsup g (rho' k sigma) (eval (S g) (tm_ren S (sg k)) (econs x rho) delta sigma)).
    apply (rsup_sim_r _ _ (eval (S g) (sg k) rho delta sigma)); [apply H |].
    exact (eval_ren_sim (S g) (sg k) S (econs x rho) delta sigma).
Qed.

(** Under the binder of a dimension, at a stage [D] that [dshift]
    takes back to [δ]. *)
Lemma env_sup_dlift g sg rho delta D rho' :
  env_sup g sg rho delta rho' -> seq (dcomp D dshift) delta -> env_sup g (dlift sg) rho D rho'.
Proof.
  intros H Hd k sigma; apply (rsup_sim_r _ _ (eval (S g) (sg k) rho (dcomp D dshift) sigma)).
  - apply (env_sup_seq _ _ _ _ _ _ H (seq_sym _ _ Hd)).
  - exact (eval_dsubst_sim (S g) (sg k) dshift rho D sigma).
Qed.

Lemma env_sup_renv g zeta sg rho delta rho' :
  env_sup g sg rho delta rho' -> env_sup g sg (renv zeta rho) delta (renv zeta rho').
Proof.
  intros H k sigma; apply (rsup_le_r _ _ (rd_ren zeta (eval (S g) (sg k) rho delta sigma))).
  - apply rsup_ren, H.
  - apply (proj1 (eval_vren (S g) (sg k) zeta rho delta sigma)).
Qed.

(** Under dimension substitutions. *)
Lemma env_sup_dsubst g tau sg rho D rho' :
  env_sup g sg rho (dcomp D tau) rho' -> env_sup g (fun k => tm_dsubst tau (sg k)) rho D rho'.
Proof.
  intros H k sigma; apply (rsup_sim_r _ _ (eval (S g) (sg k) rho (dcomp D tau) sigma)); [apply H |].
  exact (eval_dsubst_sim (S g) (sg k) tau rho D sigma).
Qed.

(** * Normal forms, composition at [bool], the tube and codes *)

Lemma rnfo_sup g a b x : rsup g a b -> rnfo a = Some x -> rnfo b = Some x.
Proof.
  destruct a; intros H E; cbn in E; try discriminate; destruct b; cbn in H; try contradiction;
    subst; exact E.
Qed.

Lemma rsup_stuck g r r' a t t' b b' :
  vsup g t t' -> rsup g b b' -> rsup g (rstuck r r' a t b) (rstuck r r' a t' b').
Proof.
  intros Ht Hb; apply rsup_of_rle; unfold rstuck.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I].
  destruct (rsys _ _) as [T |] eqn:ET; [| exact I].
  assert (Hf : forall e x, rnfo (t (dup (face_mgu e))) = Some x ->
                 rnfo (t' (dup (face_mgu e))) = Some x)
    by (intros e x; apply rnfo_sup with g, Ht).
  rewrite (rnfo_sup _ _ _ _ Hb Eb), (rsys_le _ _ _ _ Hf ET).
  erewrite forallb_in_ext; [apply rle_refl |].
  intros e Hin; pose proof (rsys_some _ _ _ ET e Hin) as Hn.
  destruct (rnfo (t (dup (face_mgu e)))) eqn:E; [| contradiction].
  now rewrite (Hf _ _ E).
Qed.

Lemma vsup_tube g t t' : vsup g t t' -> vsup g (vtube t) (vtube t').
Proof. intros H sigma s; apply H. Qed.

Lemma rsup_ne_inv g A' rho' delta' e b :
  rsup g (RNe A' rho' delta' e) b ->
  exists A rho delta sg tau, b = RNe A rho delta e /\
    A = ty_subst sg (ty_dsubst tau A') /\ env_sup g sg rho delta rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct b as [| A rho delta e' | | | | | | |]; cbn; try contradiction.
  intros (-> & sg & tau & HA & Hd & Hr); exists A, rho, delta, sg, tau; auto.
Qed.

Lemma rsup_code_inv g A' rho' delta' b :
  rsup g (RCode A' rho' delta') b ->
  exists A rho delta sg tau, b = RCode A rho delta /\
    A = ty_subst sg (ty_dsubst tau A') /\ env_sup g sg rho delta rho' /\ seq (dcomp delta tau) delta'.
Proof.
  destruct b as [| | | | | | | A rho delta |]; cbn; try contradiction.
  intros (sg & tau & HA & Hd & Hr); exists A, rho, delta, sg, tau; auto.
Qed.

(** * Examples *)

(** A closure returning its environment's variable [1], under an
    environment holding [true] at [0], is below the closure returning
    [true], [true] substituted for the variable. *)
Example rsup_lam_true g rho delta :
  rsup g (RLam (var 1) (econs vtrue rho) delta) (RLam ttrue rho delta).
Proof.
  exists (scons ttrue var), dvar; split; [reflexivity | split; [apply dcomp_id_r |]].
  intros [| k] sigma; [reflexivity | apply rsup_refl].
Qed.
