(** Reflection, gluing and readback in C3's completeness model, stated
    at one type: [crefl_at A], computations that at each stage read the
    same neutral, other than [true] and [false], at closures equal to
    the expected one, or are related from that stage on, are related;
    [cglue_at A], a computation that at each stage agrees with one
    related to a fixed related computation is related to it; [crb_at A],
    related computations read back alike; and [cdef_at A], related
    computations are defined at each stage at some fuel. The neutral
    readings and the agreement of readings they use are defined here
    too; the cases at [bool] are in NbeGlueBool.v, those at [Σ] in
    NbeGlueSigma.v.

    Source: Written here, following C2's NbeGlue.v (CartesianGlue),
    with readback's monotonicity one conjunct deeper in Fuel.v, for
    [s1ind], and through it C1c's NbeGlue.v (CartesianPiSigma), with the
    laws that let a neutral reading be taken at the head of its
    closure ([ty_head], NbePer.v): reflection at a Glue type whose
    cofibration holds is reflection at its [T], and readback there is
    readback at [T] with one fuel more. C1c's file
    follows Abel, Normalization by Evaluation:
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

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeCtx, CartesianCircle.NbePerRen,
    CartesianCircle.NbeCofinal, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export NbeCtx NbePerRen NbeCofinal.
Import ListNotations.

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

(** Reflection: computations that at each stage read the same neutral,
    other than [true] and [false], at closures equal to the expected
    one, or are related from that stage on, are related. *)
Definition crefl_at (A : ty) : Prop := forall rho delta c c',
  cereg rho -> cteq A rho delta A rho delta -> creg c -> creg c' ->
  (forall sigma,
     (exists e, ~ (e = ttrue \/ e = tfalse) /\
                cneu A (cenv_shift sigma rho) (dcomp sigma delta) c sigma e /\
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

(** * Reflection at the head of a type *)

(** Reflection reads a Glue type whose cofibration holds as its [T],
    so it reflects at the head of the type. *)
Lemma rreflect_head A rho delta e : rreflect A rho delta e = rreflect (ty_head A delta) rho delta e.
Proof.
  induction A; simpl; try reflexivity.
  destruct (decide [] (csubst delta c)) eqn:E; [exact IHA1 | simpl; rewrite E; reflexivity].
Qed.

Lemma cteq_bool_head rho delta A1 rho1 delta1 :
  cteq TBool rho delta A1 rho1 delta1 -> ty_head A1 delta1 = TBool.
Proof. simpl; destruct (ty_head A1 delta1); try contradiction; reflexivity. Qed.

Lemma readback_up n m A rho rho' delta v v' x : n <= m -> env_le rho rho' -> vle v v' ->
  readback n A rho delta v = Some x -> readback m A rho' delta v' = Some x.
Proof.
  intros Hl Hr Hv; apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono n m Hl)))))))).
  - exact Hr.
  - apply seq_refl.
  - exact Hv.
Qed.

(** Readback at a Glue type whose cofibration holds is readback at its
    [T], with one fuel more. *)
Lemma crb_head A rho delta c t : cereg rho -> creg c ->
  crb (ty_head A delta) rho delta c t -> crb A rho delta c t.
Proof.
  intros G Rc; induction A; simpl; try exact (fun H => H).
  destruct (decide [] (csubst delta c0)) eqn:E; [| exact (fun H => H)].
  intros H; destruct (IHA1 H) as (m & Hm); exists (S m); simpl; rewrite E.
  apply (readback_up m m _ (cat rho m) _ _ (c m)); [lia | intros k; apply (proj1 (G k)); lia
    | apply (proj1 Rc); lia | exact Hm].
Qed.

(** Readback need only be shown at right closures that are their own
    head. *)
Lemma crb_at_head A :
  (forall rho delta A' rho' delta' c c', ty_head A' delta' = A' ->
     cereg rho -> cereg rho' -> cteq A rho delta A' rho' delta' -> cper A rho delta c c' ->
     exists t, crb A rho delta c t /\ crb A' rho' delta' c' t) ->
  crb_at A.
Proof.
  intros H rho delta A' rho' delta' c c' Gr Gr' T P.
  destruct (H rho delta (ty_head A' delta') rho' delta' c c' (ty_head_idem _ _) Gr Gr'
              (proj1 (cteq_head_r _ _ _ _ _ _) T) P) as (t & H1 & H2).
  exists t; split; [exact H1 | exact (crb_head _ _ _ _ _ Gr' (proj2 (cper_reg _ _ _ _ _ P)) H2)].
Qed.

(** * Agreement of readings and of neutral readings *)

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

(** A neutral reading is a reflection at a closure that is its own
    head. *)
Lemma cneu_head A rho delta c sigma e : cneu A rho delta c sigma e ->
  exists A1 rho1 delta1, ty_head A1 delta1 = A1 /\ cereg rho1 /\
    cteq A rho delta A1 rho1 delta1 /\
    rcof (fun m => c m sigma) (fun m => rreflect A1 (cat rho1 m) delta1 e).
Proof.
  intros (A1 & rho1 & delta1 & G & T & H1 & H2).
  exists (ty_head A1 delta1), rho1, delta1; split; [apply ty_head_idem |].
  split; [exact G | split; [exact (proj1 (cteq_head_r _ _ _ _ _ _) T) |]].
  split; intros m; [destruct (H1 m) as (m' & H) | destruct (H2 m) as (m' & H)];
    exists m'; rewrite <- rreflect_head; exact H.
Qed.

(** A computation that reads a neutral at some fuel reads, at every
    fuel, nothing or that neutral, at a pointwise equal stage. *)
Lemma ne_shape c sigma m1 A rho delta e : cmono c -> c m1 sigma = RNe A rho delta e ->
  forall m, c m sigma = RBot \/
    exists rho' delta', c m sigma = RNe A rho' delta' e /\ seq delta' delta.
Proof.
  intros Mc E m. destruct (Nat.le_ge_cases m m1) as [Hl | Hl].
  - pose proof (Mc _ _ Hl sigma) as H; rewrite E in H.
    destruct (c m sigma) as [| A' rho' delta' e' | | | | | |]; simpl in H;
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
