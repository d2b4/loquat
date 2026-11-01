(** The neutral [unglue] and [unglue] where the cofibration holds, in
    C2-Plain's completeness model, toward reflection and gluing at Glue
    types (NbeGlueGlueRefl.v). Off its cofibration, [unglue] of a
    computation that reads a neutral at a Glue closure reads the
    neutral [unglue] at the closure's base, the cofibration written by
    its faces, so that equal Glue closures give the same neutral. Where
    the cofibration holds, [unglue] evaluates the equivalence's open
    term [f] with one fuel less, which is cofinal with [f] applied
    ([capply]); and the clause of [gteq] that relates [f]'s
    applications after every renaming relates them after none.

    Source: Written here, following C2's NbeNeUnglue.v (CartesianGlue)
    for the fragment, without its path material: C2's [unglue] applies
    the first projection of the equivalence's value, C2-Plain's
    evaluates [f] at its stage, so the cofinality goes through
    EvalStage.v's [eval_stage]. Domain.v's [vunglue] reads a neutral
    off the cofibration as Sterling and Angiuli, Normalization for
    Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 7 (p. 9),
    write the neutral [unglue].

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.NbeGlueGlue, CartesianGlue_Plain.EvalStage,
    CartesianInterval.Decision, CartesianInterval.FacesCanon, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision FacesCanon.
From Loquat.CartesianGlue_Plain Require Import EvalStage.
From Loquat.CartesianGlue_Plain Require Export NbeGlueGlue.
Import ListNotations.

(** * The neutral [unglue] *)

Lemma rcof_unglue f g : rcof f g -> rcof (fun m => vunglue (f m)) (fun m => vunglue (g m)).
Proof.
  intros (H1 & H2); split; intros m;
    [destruct (H1 m) as (m' & H) | destruct (H2 m) as (m' & H)];
    exists m'; apply rle_unglue, H.
Qed.

(** Off the cofibration at the stage, [unglue] reads, up to the fuel,
    Domain.v's [vunglue] of the computation. *)
Lemma rcof_cunglue_off a f rho delta c sigma : cmono c ->
  decide [] (csubst (dcomp sigma delta) a) = false ->
  rcof (fun m => cunglue a f rho delta c m sigma) (fun m => vunglue (c m sigma)).
Proof.
  intros Mc E; split; intros [| m].
  - exists 0; exact I.
  - exists (S m); unfold cunglue; simpl; rewrite E; apply rle_refl.
  - exists 1; unfold cunglue; simpl; rewrite E; apply rle_unglue, Mc; lia.
  - exists (S (S m)); unfold cunglue; simpl; rewrite E; apply rle_unglue, Mc; lia.
Qed.

(** [unglue] of a neutral read at a Glue closure off its cofibration is
    the neutral [unglue] read at its base. *)
Lemma cneu_unglue a T f B rho delta c sigma e u sigma' :
  decide [] (csubst delta a) = false ->
  cneu (TGlue a T f B) rho delta c sigma e ->
  rcof (fun m => u m sigma') (fun m => vunglue (c m sigma)) ->
  cneu B rho delta u sigma' (unglue (ccanon (csubst delta a)) abort e).
Proof.
  intros E N Hu.
  destruct (cneu_head _ _ _ _ _ _ N) as (A1 & rho1 & delta1 & Hh & G1 & T1 & R1).
  destruct (cteq_glue_inv _ _ _ _ _ _ _ _ _ E T1) as (a1 & T1' & f1 & B1 & Eh & E1).
  rewrite Hh in Eh; subst A1.
  destruct (proj1 (cteq_glue_off _ _ _ _ _ _ _ _ _ _ _ _ E E1) T1) as (_ & D & TB & _).
  exists B1, rho1, delta1; split; [exact G1 | split; [exact TB |]].
  rewrite (ccanon_agree _ _ _ _ D).
  refine (rcof_trans _ _ _ Hu _).
  pose proof (rcof_unglue _ _ R1) as R; simpl in R; rewrite E1 in R; exact R.
Qed.

(** * [unglue] where the cofibration holds *)

(** [f] evaluated at the stage [σ] with [x] for its variable. *)
Lemma req_apply_stage t c rho delta n k sigma : cereg rho -> creg c ->
  req (eval n t (cat (ccons c rho) k) delta sigma)
    (eval n t (econs (vshift sigma (c k)) (venv sigma (cat rho k))) (dcomp sigma delta) dvar).
Proof.
  intros G Rc; eapply req_trans.
  - apply rrel_req, eval_stage; intros [| j]; [apply (proj2 Rc) | apply (proj2 (G j))].
  - split; apply (proj1 (fuel_mono n n (le_n n))); try apply seq_refl;
      intros [| j] s; apply rle_refl.
Qed.

Lemma ccof_unglue_on a f rho delta c : decide [] (csubst delta a) = true ->
  cereg rho -> creg c -> ccof (cunglue a f rho delta c) (capply (qfun f) rho delta c).
Proof.
  intros E G Rc.
  assert (L : forall k k', k <= k' -> env_le (cat (ccons c rho) k) (cat (ccons c rho) k'))
    by (intros k k' Hl [| j]; [apply (proj1 Rc) | apply (proj1 (G j))]; exact Hl).
  split; intros [| m].
  - exists 0; intros s; exact I.
  - exists (S m); intros s; unfold cunglue, capply, ceval; cbn [vunglue_at].
    rewrite (decide_dcomp _ _ _ E).
    destruct f as [| | | | | | t1 t2 | | | | | | | | |]; try (simpl; reflexivity).
    destruct t1; try (simpl; reflexivity); cbn [qfun].
    eapply rle_trans; [apply (proj2 (req_apply_stage _ _ _ _ m (S m) s G Rc)) |].
    apply eval_le; [lia | apply env_le_refl].
  - exists 0; intros s; exact I.
  - exists (S (S m)); intros s; unfold cunglue, capply, ceval; cbn [vunglue_at].
    rewrite (decide_dcomp _ _ _ E).
    destruct f as [| | | | | | t1 t2 | | | | | | | | |]; try (simpl; reflexivity).
    destruct t1; try (simpl; reflexivity); cbn [qfun].
    eapply rle_trans; [| apply (proj1 (req_apply_stage _ _ _ _ (S m) (S (S m)) s G Rc))].
    apply eval_le; [lia | apply L; lia].
Qed.

(** Where the cofibration holds, [unglue]s relate when the
    equivalence's function sends their arguments to related results. *)
Lemma cper_unglue_on a f B rho delta x x' : decide [] (csubst delta a) = true ->
  cereg rho -> creg x -> creg x' ->
  cper B rho delta (capply (qfun f) rho delta x) (capply (qfun f) rho delta x') ->
  cper B rho delta (cung a f rho delta x) (cung a f rho delta x').
Proof.
  intros E G Rx Rx' P.
  refine (cper_cle B rho rho delta _ _ _ _ G G (cenv_cof_refl _) _ _ _ _ P);
    [apply ccof_sym, ccof_unglue_on | apply ccof_sym, ccof_unglue_on
    | apply creg_unglue | apply creg_unglue]; assumption.
Qed.

(** Where the cofibration holds at a later stage, the [unglue]s shifted
    to it relate when the equivalence's function there sends related
    computations at [T] to related ones at [B]. *)
Lemma cper_cung_shift_on a T f B rho delta c c' sigma : cereg rho -> creg c -> creg c' ->
  decide [] (csubst (dcomp sigma delta) a) = true ->
  (forall x x', cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_shift sigma rho) (dcomp sigma delta)
       (capply (qfun f) (cenv_shift sigma rho) (dcomp sigma delta) x)
       (capply (qfun f) (cenv_shift sigma rho) (dcomp sigma delta) x')) ->
  cper T (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c') ->
  cper B (cenv_shift sigma rho) (dcomp sigma delta)
    (comp_shift sigma (cung a f rho delta c)) (comp_shift sigma (cung a f rho delta c')).
Proof.
  intros G Rc Rc' Es F P; pose proof (cereg_shift sigma _ G) as Gs.
  refine (cper_ext _ _ _ _ _ _ _ _ _ Gs Gs (ceenv_refl _) (seq_refl _)
    (comp_eq_sym _ _ (comp_eq_unglue_shift _ _ _ _ _ _ G Rc))
    (comp_eq_sym _ _ (comp_eq_unglue_shift _ _ _ _ _ _ G Rc')) _ _ _);
    [apply creg_shift, creg_unglue; assumption | apply creg_shift, creg_unglue; assumption |].
  apply cper_unglue_on; [exact Es | exact Gs | apply creg_shift, Rc | apply creg_shift, Rc' |].
  exact (F _ _ P).
Qed.

Lemma ceenv_ren_id rho : ceenv (cenv_ren (fun n => n) rho) rho.
Proof. intros k m s; apply rd_ren_id. Qed.

(** The clause of [gteq] that relates [f]'s applications after every
    renaming, at the identity renaming. *)
Lemma fun_at_shift a T f B rho delta : cereg rho ->
  (forall xi sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
     cper T (cenv_at xi sigma rho) (dcomp sigma delta) x x' ->
     cper B (cenv_at xi sigma rho) (dcomp sigma delta)
       (capply (qfun f) (cenv_at xi sigma rho) (dcomp sigma delta) x)
       (capply (qfun f) (cenv_at xi sigma rho) (dcomp sigma delta) x')) ->
  forall sigma, decide [] (csubst (dcomp sigma delta) a) = true -> forall x x',
    cper T (cenv_shift sigma rho) (dcomp sigma delta) x x' ->
    cper B (cenv_shift sigma rho) (dcomp sigma delta)
      (capply (qfun f) (cenv_shift sigma rho) (dcomp sigma delta) x)
      (capply (qfun f) (cenv_shift sigma rho) (dcomp sigma delta) x').
Proof.
  intros G F sigma Es x x' P; destruct (cper_reg _ _ _ _ _ P) as (Rx & Rx').
  assert (Gs : cereg (cenv_shift sigma rho)) by cregs.
  assert (Gi : cereg (cenv_at (fun n => n) sigma rho)) by (unfold cenv_at; cregs).
  pose proof (ceenv_ren_id (cenv_shift sigma rho)) as Ei.
  refine (cper_ext _ _ _ _ _ _ _ _ _ Gi Gs Ei (seq_refl _) _ _ _ _
            (F (fun n => n) sigma Es x x' _));
    [apply comp_eq_apply; [exact Ei | apply seq_refl | apply comp_eq_refl]
    | apply comp_eq_apply; [exact Ei | apply seq_refl | apply comp_eq_refl]
    | apply creg_apply; assumption | apply creg_apply; assumption |].
  exact (cper_ext _ _ _ _ _ _ _ _ _ Gs Gi (ceenv_sym _ _ Ei) (seq_refl _)
           (comp_eq_refl _) (comp_eq_refl _) Rx Rx' P).
Qed.

(** * Glue closures where the cofibration holds, and later stages *)

Lemma cneu_glue_on a T f B rho delta c sigma e : decide [] (csubst delta a) = true ->
  cneu (TGlue a T f B) rho delta c sigma e -> cneu T rho delta c sigma e.
Proof.
  intros E (A1 & rho1 & delta1 & G & Te & R); exists A1, rho1, delta1.
  split; [exact G | split; [exact (cteq_glue_on _ _ _ _ _ _ _ _ _ E Te) | exact R]].
Qed.

Lemma cagree_glue_on a T f B rho delta c sigma x : decide [] (csubst delta a) = true ->
  cagree (TGlue a T f B) rho delta c sigma x -> cagree T rho delta c sigma x.
Proof.
  intros E [H | (e & N & N')]; [left; exact H | right; exists e; split];
    eapply cneu_glue_on; eassumption.
Qed.

Lemma decide_comp_on a tau s delta : decide [] (csubst (dcomp tau (dcomp s delta)) a) = true ->
  decide [] (csubst (dcomp (dcomp tau s) delta) a) = true.
Proof. rewrite decide_assoc; exact (fun H => H). Qed.

(** A closure at the stage [τ ∘ s] is one shifted by [s], then [τ]. *)
Lemma cper_shift_comp A rho delta tau s x x' y y' : cereg rho ->
  comp_eq x y -> comp_eq x' y' -> creg y -> creg y' ->
  cper A (cenv_shift (dcomp tau s) rho) (dcomp (dcomp tau s) delta) x x' ->
  cper A (cenv_shift tau (cenv_shift s rho)) (dcomp tau (dcomp s delta)) y y'.
Proof.
  intros G Ex Ex' Ry Ry'; apply cper_ext; try assumption; [cregs | cregs | |].
  - apply ceenv_sym, ceenv_shift_comp, G.
  - apply dcomp_assoc.
Qed.

Lemma cneu_shift_comp A rho delta tau s c e : cereg rho ->
  cneu A (cenv_shift (dcomp tau s) rho) (dcomp (dcomp tau s) delta) c (dcomp tau s) e ->
  cneu A (cenv_shift tau (cenv_shift s rho)) (dcomp tau (dcomp s delta)) (comp_shift s c) tau e.
Proof.
  intros G N; refine (cneu_ext _ _ _ _ _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_comp tau s rho G))
    (dcomp_assoc _ _ _) N); cregs.
Qed.

Lemma cagree_shift_comp A rho delta tau s c x : cereg rho ->
  cagree A (cenv_shift (dcomp tau s) rho) (dcomp (dcomp tau s) delta) c (dcomp tau s) x ->
  cagree A (cenv_shift tau (cenv_shift s rho)) (dcomp tau (dcomp s delta)) (comp_shift s c) tau x.
Proof.
  intros G H; refine (cagree_ext _ _ _ _ _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_comp tau s rho G))
    (dcomp_assoc _ _ _) H); cregs.
Qed.
