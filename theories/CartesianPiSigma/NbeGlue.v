(** Reflection, gluing and readback in C1c's completeness model, stated
    at one type, with their cases at [bool]: [crefl_at A], computations
    that at each stage read the same neutral at closures equal to the
    expected one, or are related from that stage on, are related;
    [cglue_at A], a computation that at each stage agrees with one
    related to a fixed related computation is related to it; [crb_at A],
    related computations read back alike; and [cdef_at A], related
    computations are defined at each stage at some fuel. The neutral
    readings and the agreement of readings they use are defined here
    too; the cases at [Σ] are in NbeGlueSigma.v.

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.5 (p. 47): the candidate space of completeness, in
    which neutrals reflected at equal types are related and related
    values reify alike, proved at function types from the same at their
    components. Departures:
    - A neutral path applied at a dimension variable is a neutral at the
      stages that keep the variable, and its type's endpoint, read at
      the neutral's own closure, at the stages that send it to [0] or
      [1]. So reflection takes computations that are neutral stage by
      stage, and the endpoints need a gluing law, which compares the
      reading at each stage with a computation related to a fixed one;
      the fixed side keeps the readings of later stages coherent, as
      the second projection, which reads the first at later stages,
      needs.
    - Two neutral readings agree when they are the same neutral at
      closures equal to the expected one, not only when they are equal:
      the second projection of a neutral pair reads its family at the
      pair's first projection, and two agreeing pairs have related, not
      equal, first projections.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeCtx, CartesianPiSigma.NbePerRen,
    CartesianPiSigma.NbeCofinal, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianPiSigma Require Export NbeCtx NbePerRen NbeCofinal.

(** * Neutral readings, agreement and readback *)

(** Two families of readings, indexed by the fuel, are cofinal: each is
    below some reading of the other. *)
Definition rcof (f g : nat -> rd) : Prop :=
  (forall m, exists m', rle (f m) (g m')) /\ (forall m, exists m', rle (g m) (f m')).

(** [c] reads at the stage [σ], up to the fuel, the neutral [e]
    reflected at a closure equal to [(A, ρ, δ)]. *)
Definition cneu (A : ty) (rho : cenv) (delta : stage) (c : comp) (sigma : stage) (e : tm)
  : Prop :=
  exists A1 rho1 delta1, cereg rho1 /\ cteq A rho delta A1 rho1 delta1 /\
    rcof (fun m => c m sigma) (fun m => rreflect A1 (cat rho1 m) delta1 e).

(** At the stage [σ], [c] agrees with [x] read at the identity stage:
    their readings are cofinal, or they read the same neutral at
    closures equal to [(A, ρ, δ)]. *)
Definition cagree (A : ty) (rho : cenv) (delta : stage) (c : comp) (sigma : stage) (x : comp)
  : Prop :=
  rcof (fun m => c m sigma) (fun m => x m dvar) \/
  exists e, cneu A rho delta c sigma e /\ cneu A rho delta x dvar e.

(** [c] reads back to [t] at the closure [(A, ρ, δ)], at some fuel. *)
Definition crb (A : ty) (rho : cenv) (delta : stage) (c : comp) (t : tm) : Prop :=
  exists m, readback m A (cat rho m) delta (c m) = Some t.

(** * The statements at one type *)

(** Reflection: computations that at each stage read the same neutral
    at closures equal to the expected one, or are related from that
    stage on, are related. *)
Definition crefl_at (A : ty) : Prop := forall rho delta c c',
  cereg rho -> cteq A rho delta A rho delta -> creg c -> creg c' ->
  (forall sigma,
     (exists e, cneu A (cenv_shift sigma rho) (dcomp sigma delta) c sigma e /\
                cneu A (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e) \/
     cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c)
       (comp_shift sigma c')) ->
  cper A rho delta c c'.

(** Gluing: a computation that at each stage agrees with one related to
    a fixed related computation from that stage on is related to it. *)
Definition cglue_at (A : ty) : Prop := forall rho delta c d,
  cereg rho -> cteq A rho delta A rho delta -> creg c -> cper A rho delta d d ->
  (forall sigma, exists x,
     cper A (cenv_shift sigma rho) (dcomp sigma delta) x (comp_shift sigma d) /\
     cagree A (cenv_shift sigma rho) (dcomp sigma delta) c sigma x) ->
  cper A rho delta c d.

(** Readback: related computations read back alike, each at its own
    closure. *)
Definition crb_at (A : ty) : Prop := forall rho delta A' rho' delta' c c',
  cereg rho -> cereg rho' -> cteq A rho delta A' rho' delta' -> cper A rho delta c c' ->
  exists t, crb A rho delta c t /\ crb A' rho' delta' c' t.

(** Eventual definedness: a related computation reads, at each stage,
    something other than [RBot] at some fuel. The gluing law at [Σ]
    needs it to tell a neutral pair from the other readings. *)
Definition cdef_at (A : ty) : Prop := forall rho delta c c',
  cereg rho -> cteq A rho delta A rho delta -> cper A rho delta c c' ->
  forall sigma, exists m, c m sigma <> RBot.

(** * At [bool] *)

Lemma cnf_below c d sigma sigma' t : cmono c ->
  (forall m, exists m', rle (d m sigma') (c m' sigma)) -> cnf d sigma' t -> cnf c sigma t.
Proof.
  intros Hc H (m & Hm). destruct (H m) as (m' & Hl).
  apply (cnf_mono _ _ m' _ Hc), (rnfo_le _ _ _ Hl), Hm, le_n.
Qed.

Lemma cnf_unshift c sigma t : creg c -> cnf (comp_shift sigma c) dvar t -> cnf c sigma t.
Proof.
  intros (_ & Hc) (m & Hm); exists m; intros m' Hl.
  rewrite <- (Hm m' Hl); symmetry; apply rnfo_rrel, Hc, dcomp_id_l.
Qed.

Lemma cneu_bool rho delta c sigma e : cmono c -> cneu TBool rho delta c sigma e -> cnf c sigma e.
Proof.
  intros Hc (A1 & rho1 & delta1 & _ & T & _ & H).
  destruct A1; simpl in T; try contradiction.
  destruct (H 0) as (m & Hm); simpl in Hm.
  apply (cnf_mono _ _ m _ Hc); rewrite Hm; reflexivity.
Qed.

Lemma crefl_bool : crefl_at TBool.
Proof.
  intros rho delta c c' _ _ Rc Rc' H.
  split; [exact Rc | split; [exact Rc' |]]; intros sigma.
  destruct (H sigma) as [(e & N & N') | (_ & _ & P)].
  - exists e; split; eapply cneu_bool; eauto; [apply Rc | apply Rc'].
  - destruct (P dvar) as (t & Ht & Ht').
    exists t; split; apply cnf_unshift; assumption.
Qed.

Lemma cglue_bool : cglue_at TBool.
Proof.
  intros rho delta c d _ _ Rc Hd H.
  split; [exact Rc | split; [apply (cper_reg _ _ _ _ _ Hd) |]]; intros sigma.
  destruct (H sigma) as (x & (Rx & _ & Px) & Ax).
  destruct (Px dvar) as (t & Hx & Hd').
  exists t; split; [| apply cnf_unshift; [apply (cper_reg _ _ _ _ _ Hd) | exact Hd']].
  destruct Ax as [(_ & Ax) | (e & N & Nx)].
  - exact (cnf_below _ _ _ _ _ (proj1 Rc) Ax Hx).
  - rewrite (cnf_unique _ _ _ _ Hx (cneu_bool _ _ _ _ _ (proj1 Rx) Nx)).
    exact (cneu_bool _ _ _ _ _ (proj1 Rc) N).
Qed.

Lemma crb_bool : crb_at TBool.
Proof.
  intros rho delta A' rho' delta' c c' _ _ T (_ & _ & P).
  destruct A'; simpl in T; try contradiction.
  destruct (P dvar) as (t & (m & Hm) & (m' & Hm')).
  exists t; split; [exists (S m) | exists (S m')]; simpl; [apply Hm | apply Hm']; lia.
Qed.

Lemma cdef_bool : cdef_at TBool.
Proof.
  intros rho delta c c' _ _ (_ & _ & P) sigma.
  destruct (P sigma) as (t & (m & Hm) & _). exists m; intros E.
  specialize (Hm m (le_n m)); rewrite E in Hm; discriminate.
Qed.

(** * Agreement of readings and of neutral readings *)

Lemma cenv_cof_refl rho : cenv_cof rho rho.
Proof. split; apply cenv_le_refl. Qed.

Lemma rcof_env f g :
  rcof f g -> cenv_cof (fun k m => rd_env (f m) k) (fun k m => rd_env (g m) k).
Proof.
  intros (H1 & H2); split; intros m;
    [destruct (H1 m) as (m' & H) | destruct (H2 m) as (m' & H)];
    exists m'; intros k s; apply rd_env_rle, H.
Qed.

Lemma rcof_shift_id c sigma : creg c ->
  rcof (fun m => c m sigma) (fun m => comp_shift sigma c m dvar).
Proof.
  intros (_ & H); split; intros m; exists m;
    [apply (proj1 (rrel_req _ _ (H m _ _ (seq_sym _ _ (dcomp_id_l sigma)))))
    | apply (proj2 (rrel_req _ _ (H m _ _ (seq_sym _ _ (dcomp_id_l sigma)))))].
Qed.

Lemma rcof_fst f g : rcof f g -> rcof (fun m => vfst (f m)) (fun m => vfst (g m)).
Proof.
  intros (H1 & H2); split; intros m;
    [destruct (H1 m) as (m' & H) | destruct (H2 m) as (m' & H)];
    exists m'; apply rle_fst, H.
Qed.

Lemma cneu_ext A rho rho' delta delta' c sigma e :
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  cneu A rho delta c sigma e -> cneu A rho' delta' c sigma e.
Proof.
  intros G G' E D (A1 & rho1 & delta1 & G1 & T & R).
  exists A1, rho1, delta1; split; [exact G1 | split; [| exact R]].
  exact (cteq_ext _ _ _ _ _ _ _ _ _ _ G G' G1 G1 E D (ceenv_refl _) (seq_refl _) T).
Qed.

Lemma rcof_refl f : rcof f f.
Proof. split; intros m; exists m; apply rle_refl. Qed.

Lemma comp_eq_shift_id c : creg c -> comp_eq (comp_shift dvar c) c.
Proof. intros (_ & H) m s; apply rrel_req, H, dcomp_id_r. Qed.

Lemma cagree_ext A rho rho' delta delta' c sigma x :
  cereg rho -> cereg rho' -> ceenv rho rho' -> seq delta delta' ->
  cagree A rho delta c sigma x -> cagree A rho' delta' c sigma x.
Proof.
  intros G G' E D [H | (e & N & N')]; [left; exact H | right; exists e; split];
    [exact (cneu_ext _ _ _ _ _ _ _ _ G G' E D N) | exact (cneu_ext _ _ _ _ _ _ _ _ G G' E D N')].
Qed.

(** A computation that reads a neutral at some fuel reads, at every
    fuel, nothing or that neutral, at a pointwise equal stage. *)
Lemma ne_shape c sigma m1 A rho delta e : cmono c -> c m1 sigma = RNe A rho delta e ->
  forall m, c m sigma = RBot \/
    exists rho' delta', c m sigma = RNe A rho' delta' e /\ seq delta' delta.
Proof.
  intros Mc E m. destruct (Nat.le_ge_cases m m1) as [Hl | Hl].
  - pose proof (Mc _ _ Hl sigma) as H; rewrite E in H.
    destruct (c m sigma) as [| A' rho' delta' e' | | | |]; simpl in H;
      try contradiction; try discriminate.
    + destruct H as (-> & Hd & -> & _); right; exists rho', delta'; split; [reflexivity | exact Hd].
    + left; reflexivity.
  - pose proof (Mc _ _ Hl sigma) as H; rewrite E in H.
    destruct (rle_ne_inv _ _ _ _ _ H) as (rho' & delta' & E' & Hd).
    right; exists rho', delta'; split; [exact E' | apply seq_sym, Hd].
Qed.

Lemma rcof_ne_self c sigma m1 A rho delta e : cmono c -> c m1 sigma = RNe A rho delta e ->
  rcof (fun m => c m sigma) (fun m => RNe A (cat (cne_env c sigma) m) delta e).
Proof.
  intros Mc E; split; intros m.
  - exists m; destruct (ne_shape _ _ _ _ _ _ _ Mc E m) as [E' | (rho' & delta' & E' & Hd)];
      unfold cat, cne_env; rewrite E'; simpl; [exact I |].
    repeat split; [exact Hd | intros k s; apply rle_refl].
  - exists (Nat.max m m1).
    destruct (ne_shape _ _ _ _ _ _ _ Mc E (Nat.max m m1)) as [E' | (rho' & delta' & E' & Hd)].
    + pose proof (Mc _ _ (Nat.le_max_r m m1) sigma) as H; rewrite E, E' in H; simpl in H;
        contradiction.
    + rewrite E'; simpl; repeat split; [intros i; symmetry; apply Hd |].
      intros k s.
      pose proof (rd_env_rle _ _ k s (Mc _ _ (Nat.le_max_l m m1) sigma)) as H.
      rewrite E' in H; exact H.
Qed.
