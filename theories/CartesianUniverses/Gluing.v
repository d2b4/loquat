(** A Kripke gluing relation between C4's terms, judged under no
    cofibration hypotheses, and the computations of their evaluation
    (Computations.v), toward the soundness of normalization by
    evaluation. As C4-SNe's Computability.v it is indexed by the reading
    of the type, here a closure [(A, ρ, δ)] of the completeness model
    (NbePer.v), since a type [TEl a] has no head of its own, and it
    recurs on a level. Here: the relations, their unfolding, and their
    monotonicity in the level.

    [gl n A ρ δ Γ u c]: [u] is glued, at the closure, to the computation
    [c]. [gty n A ρ δ Γ T]: the type [T] is glued to the closure. Each
    asks its clause at every stage, and holds there a type related to the
    closure ([tyof]): the closure reads as a normal type that the type is
    related to (NfOf.v) and that it reads as in the environment of its
    context ([nbety]). The clauses of [gl] at Π, Σ and path closures name
    no syntactic type, so eliminations need no inversion of type
    equality, and two types related to one closure are equal by the
    uniqueness of NfOfUnique.v.

    Source: Written here, following C3's Gluing.v (CartesianCircle) for
    its clauses and C4-SNe's Computability.v (CartesianUniverses_SNe)
    for the indexing by the type's reading. Departures from them:
    - Closures and values are computations, a value at each fuel, as in
      the completeness model: at one fuel a closure may not read at all,
      when its environment is out of fuel at a variable it decodes,
      and [tyof] asks that it read.
    - A Π closure's clause is contravariant in the relation. Stepping
      down one level at each clause, as C4-SNe's fragment without Π can,
      would leave the relation not monotone in the level, which the
      fundamental lemma needs to go under a binder. So each clause
      quantifies over all lower levels, as step-indexed relations do,
      and monotonicity needs no induction. C4-SNe's level 0, of which
      everything holds, goes: every level asks each clause what it can
      ask without a lower level.
    - No equation is stated at the normal type, since a normal Glue
      type's chain is not well typed: normal forms are by the relation of
      NfOf.v, by the decision of 2026-11-05 in docs/process/decisions.md.
    - A code's clause holds its decoding's [gty], at a lower level.
    Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingS1, CartesianUniverses.NfOf,
    CartesianUniverses.NbePer, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingS1.
From Loquat.CartesianUniverses Require Import NfOf NbePer.
Import ListNotations.

(** * The relations *)

(** A reading that [bool]'s elimination reads as a constant or a
    neutral: a normal form, or out of fuel. *)
Definition rnormal (a : rd) : Prop := match a with RNf _ | RBot => True | _ => False end.

(** [c] reads at the identity stage as normal forms, each of them one of
    [u] at [T]. *)
Definition gnf (Gamma : list ty) (T : ty) (u : tm) (c : comp) : Prop :=
  forall m, rnormal (c m dvar) /\ forall t, rnfo (c m dvar) = Some t -> nf_of Gamma T u t.

(** [T] is related to the normal type that [(A, ρ, δ)] reads as, and
    reads as it in the environment of [Γ]. *)
Definition tyof (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty) : Prop :=
  exists N, (exists m, readback_ty m A (cat rho m) delta = Some N) /\
    nfty_of Gamma T N /\ nbety Gamma T N.

(** The relations of one level, and of the levels below it. *)
Record glevel : Type := {
  gtm : ty -> cenv -> stage -> list ty -> tm -> comp -> Prop;
  gtp : ty -> cenv -> stage -> list ty -> ty -> Prop
}.

Section Step.
  Variables (n : nat) (L : nat -> glevel).

  (** At the identity stage, [u] of type [T] is glued to [c]. *)
  Definition gtm_at (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty)
      (u : tm) (c : comp) : Prop :=
    match A with
    | TBool => gnf Gamma TBool u c
    | TS1 => forall m, gs1 Gamma u (c m dvar)
    | TU l =>
        (forall m t, readback m (TU l) (cat rho m) delta (c m) = Some t -> nf_of Gamma (TU l) u t) /\
        (forall A' delta', ccode c dvar A' delta' ->
           forall k, k < n -> gtp (L k) A' (ccode_env c dvar) delta' Gamma (TEl u)) /\
        (forall e, ccne c dvar e -> nfty_of Gamma (TEl u) (TEl (unlift e)))
    | TPi A1 A2 =>
        forall k, k < n -> forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
        forall b x, creg x -> gtm (L k) A1 (cenv_ren xi rho) delta Delta b x ->
        gtm (L k) A2 (ccons x (cenv_ren xi rho)) delta Delta (app (tm_ren xi u) b)
          (capp (cren xi c) x)
    | TSigma A1 A2 =>
        forall k, k < n ->
        gtm (L k) A1 rho delta Gamma (fst u) (cfst c) /\
        gtm (L k) A2 (ccons (cfst c) rho) delta Gamma (snd u) (csnd c)
    | TPath A1 _ _ =>
        forall k, k < n -> forall r, gtm (L k) A1 rho (dscons r delta) Gamma (papp u r) (cpapp c r)
    | TGlue a T1 f B =>
        if decide [] (csubst delta a)
        then forall k, k < n -> gtm (L k) T1 rho delta Gamma u c
        else exists a' T' f' B', ty_eq [] Gamma T (TGlue a' T' f' B') /\
             forall k, k < n ->
             gtm (L k) B rho delta Gamma (unglue a' f' u) (cunglue a rho delta (ceval f rho delta) c)
    | TEl t =>
        (forall A' delta', ccode (ceval t rho delta) dvar A' delta' ->
           forall k, k < n ->
           gtm (L k) A' (ccode_env (ceval t rho delta) dvar) delta' Gamma u c) /\
        (forall e, ccne (ceval t rho delta) dvar e -> gnf Gamma T u c)
    end.

  (** At the identity stage, the type [T] is glued to the closure. *)
  Definition gtp_at (A : ty) (rho : cenv) (delta : stage) (Gamma : list ty) (T : ty) : Prop :=
    match A with
    | TBool | TS1 | TU _ => True
    | TPi A1 A2 =>
        exists T1 T2, ty_eq [] Gamma T (TPi T1 T2) /\
        forall k, k < n -> forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
        gtp (L k) A1 (cenv_ren xi rho) delta Delta (ty_ren xi T1) /\
        forall b x, creg x -> gtm (L k) A1 (cenv_ren xi rho) delta Delta b x ->
        gtp (L k) A2 (ccons x (cenv_ren xi rho)) delta Delta (ty_subst1 b (ty_ren (up_ren xi) T2))
    | TSigma A1 A2 =>
        exists T1 T2, ty_eq [] Gamma T (TSigma T1 T2) /\
        forall k, k < n -> forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
        gtp (L k) A1 (cenv_ren xi rho) delta Delta (ty_ren xi T1) /\
        forall b x, creg x -> gtm (L k) A1 (cenv_ren xi rho) delta Delta b x ->
        gtp (L k) A2 (ccons x (cenv_ren xi rho)) delta Delta (ty_subst1 b (ty_ren (up_ren xi) T2))
    | TPath A1 a0 a1 =>
        exists T1 t0 t1, ty_eq [] Gamma T (TPath T1 t0 t1) /\
        forall k, k < n ->
        (forall r, gtp (L k) A1 rho (dscons r delta) Gamma (ty_dsubst1 r T1)) /\
        gtm (L k) A1 rho (dscons d0 delta) Gamma t0 (ceval a0 rho delta) /\
        gtm (L k) A1 rho (dscons d1 delta) Gamma t1 (ceval a1 rho delta)
    | TGlue a T1 f B =>
        if decide [] (csubst delta a)
        then forall k, k < n -> gtp (L k) T1 rho delta Gamma T
        else exists a' T' f' B', ty_eq [] Gamma T (TGlue a' T' f' B') /\
             forall k, k < n ->
             gtp (L k) B rho delta Gamma B' /\
             forall sigma, decide [] (csubst (dcomp sigma delta) a) = true ->
             gtp (L k) T1 (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma)
               (ty_dsubst sigma T') /\
             gtm (L k) (equiv T1 B) (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma)
               (tm_dsubst sigma f') (ceval f (cenv_shift sigma rho) (dcomp sigma delta))
    | TEl t =>
        forall A' delta', ccode (ceval t rho delta) dvar A' delta' ->
        forall k, k < n -> gtp (L k) A' (ccode_env (ceval t rho delta) dvar) delta' Gamma T
    end.
End Step.

Definition gstep (n : nat) (L : nat -> glevel) : glevel := {|
  gtm := fun A rho delta Gamma u c =>
    exists T, has_ty [] Gamma u T /\ forall sigma,
      tyof A (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma) (ty_dsubst sigma T) /\
      gtm_at n L A (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma)
        (ty_dsubst sigma T) (tm_dsubst sigma u) (comp_shift sigma c);
  gtp := fun A rho delta Gamma T =>
    forall sigma,
      tyof A (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma) (ty_dsubst sigma T) /\
      gtp_at n L A (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma) (ty_dsubst sigma T)
|}.

(** The levels below [n], each by [gstep]. *)
Fixpoint gbelow (n : nat) : nat -> glevel :=
  match n with
  | 0 => fun _ => {| gtm := fun _ _ _ _ _ _ => True; gtp := fun _ _ _ _ _ => True |}
  | S n => fun k => if Nat.eqb k n then gstep n (gbelow n) else gbelow n k
  end.

Definition glevel_at (n : nat) : glevel := gstep n (gbelow n).
Definition gl (n : nat) := gtm (glevel_at n).
Definition gty (n : nat) := gtp (glevel_at n).

(** * Unfolding *)

Lemma gbelow_at n k : k < n -> gbelow n k = glevel_at k.
Proof.
  induction n as [| n IH]; intros Hk; [inversion Hk |].
  cbn [gbelow]; destruct (Nat.eqb_spec k n) as [-> | Hne]; [reflexivity |].
  apply IH; lia.
Qed.

(** A clause reads only levels below [n]: the levels may change there,
    and [n] may fall. *)
Lemma gtm_at_below n n' L L' A rho delta Gamma T u c : n' <= n ->
  (forall k, k < n' -> L k = L' k) ->
  gtm_at n L A rho delta Gamma T u c -> gtm_at n' L' A rho delta Gamma T u c.
Proof.
  intros Hn HL; assert (Hl : forall k, k < n' -> k < n) by (intros; lia).
  destruct A as [| A1 A2 | A1 A2 | A1 a0 a1 | a T1 f B | | l | t]; cbn [gtm_at].
  all: try exact (fun H => H).
  - intros H k Hk; rewrite <- (HL k Hk); exact (H k (Hl k Hk)).
  - intros H k Hk; rewrite <- (HL k Hk); exact (H k (Hl k Hk)).
  - intros H k Hk; rewrite <- (HL k Hk); exact (H k (Hl k Hk)).
  - destruct (decide [] (csubst delta a)).
    + intros H k Hk; rewrite <- (HL k Hk); exact (H k (Hl k Hk)).
    + intros (a' & T' & f' & B' & E & H); exists a', T', f', B'; split; [exact E |].
      intros k Hk; rewrite <- (HL k Hk); exact (H k (Hl k Hk)).
  - intros (H1 & H2 & H3); split; [exact H1 | split; [| exact H3]].
    intros A' delta' Hc k Hk; rewrite <- (HL k Hk); exact (H2 _ _ Hc k (Hl k Hk)).
  - intros [H1 H2]; split; [| exact H2].
    intros A' delta' Hc k Hk; rewrite <- (HL k Hk); exact (H1 _ _ Hc k (Hl k Hk)).
Qed.

Lemma gtp_at_below n n' L L' A rho delta Gamma T : n' <= n ->
  (forall k, k < n' -> L k = L' k) ->
  gtp_at n L A rho delta Gamma T -> gtp_at n' L' A rho delta Gamma T.
Proof.
  intros Hn HL; assert (Hl : forall k, k < n' -> k < n) by (intros; lia).
  destruct A as [| A1 A2 | A1 A2 | A1 a0 a1 | a T1 f B | | l | t]; cbn [gtp_at].
  all: try exact (fun H => H).
  - intros (T1 & T2 & E & H); exists T1, T2; split; [exact E |].
    intros k Hk; rewrite <- (HL k Hk); exact (H k (Hl k Hk)).
  - intros (T1 & T2 & E & H); exists T1, T2; split; [exact E |].
    intros k Hk; rewrite <- (HL k Hk); exact (H k (Hl k Hk)).
  - intros (T1 & t0 & t1 & E & H); exists T1, t0, t1; split; [exact E |].
    intros k Hk; rewrite <- (HL k Hk); exact (H k (Hl k Hk)).
  - destruct (decide [] (csubst delta a)).
    + intros H k Hk; rewrite <- (HL k Hk); exact (H k (Hl k Hk)).
    + intros (a' & T' & f' & B' & E & H); exists a', T', f', B'; split; [exact E |].
      intros k Hk; rewrite <- (HL k Hk); exact (H k (Hl k Hk)).
  - intros H A' delta' Hc k Hk; rewrite <- (HL k Hk); exact (H _ _ Hc k (Hl k Hk)).
Qed.

Theorem gl_iff n A rho delta Gamma u c :
  gl n A rho delta Gamma u c <->
  exists T, has_ty [] Gamma u T /\ forall sigma,
    tyof A (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma) (ty_dsubst sigma T) /\
    gtm_at n glevel_at A (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma)
      (ty_dsubst sigma T) (tm_dsubst sigma u) (comp_shift sigma c).
Proof.
  split; intros (T & Hu & H); exists T; (split; [exact Hu |]); intros sigma;
    destruct (H sigma) as [HT Hb]; (split; [exact HT |]);
    refine (gtm_at_below _ _ _ _ _ _ _ _ _ _ _ (le_n _) _ Hb); intros k Hk.
  - apply gbelow_at, Hk.
  - symmetry; apply gbelow_at, Hk.
Qed.

Theorem gty_iff n A rho delta Gamma T :
  gty n A rho delta Gamma T <->
  forall sigma,
    tyof A (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma) (ty_dsubst sigma T) /\
    gtp_at n glevel_at A (cenv_shift sigma rho) (dcomp sigma delta) (dctx sigma Gamma)
      (ty_dsubst sigma T).
Proof.
  split; intros H sigma; destruct (H sigma) as [HT Hb]; (split; [exact HT |]);
    refine (gtp_at_below _ _ _ _ _ _ _ _ _ (le_n _) _ Hb); intros k Hk.
  - apply gbelow_at, Hk.
  - symmetry; apply gbelow_at, Hk.
Qed.

(** * Monotonicity in the level *)

Theorem gl_mono n n' A rho delta Gamma u c : n' <= n ->
  gl n A rho delta Gamma u c -> gl n' A rho delta Gamma u c.
Proof.
  intros Hn H; apply gl_iff in H; apply gl_iff.
  destruct H as (T & Hu & H); exists T; split; [exact Hu |]; intros sigma.
  destruct (H sigma) as [HT Hb]; split; [exact HT |].
  exact (gtm_at_below _ _ _ _ _ _ _ _ _ _ _ Hn (fun _ _ => eq_refl) Hb).
Qed.

Theorem gty_mono n n' A rho delta Gamma T : n' <= n ->
  gty n A rho delta Gamma T -> gty n' A rho delta Gamma T.
Proof.
  intros Hn H; apply (proj2 (gty_iff _ _ _ _ _ _)); intros sigma.
  destruct (proj1 (gty_iff _ _ _ _ _ _) H sigma) as [HT Hb]; split; [exact HT |].
  exact (gtp_at_below _ _ _ _ _ _ _ _ _ Hn (fun _ _ => eq_refl) Hb).
Qed.

(** * Examples *)

(** At [bool], [true] is glued to a computation that reads as it, at
    every level. *)
Example gl_true n : gl n TBool (fun _ _ _ => RBot) dvar [] ttrue (fun _ _ => RNf ttrue).
Proof.
  apply gl_iff; exists TBool; split; [apply T_true, C_nil |]; intros sigma; split.
  - exists TBool; split; [exists 1; reflexivity | split; [apply nt_bool, C_nil | exists 1; reflexivity]].
  - intros m; split; [exact I |]; intros t Ht; injection Ht as <-; exact nf_of_true.
Qed.

(** The type [bool] is glued to its own closure, at every level. *)
Example gty_bool n : gty n TBool (fun _ _ _ => RBot) dvar [] TBool.
Proof.
  apply (proj2 (gty_iff _ _ _ _ _ _)); intros sigma; split; [| exact I].
  exists TBool; split; [exists 1; reflexivity | split; [apply nt_bool, C_nil | exists 1; reflexivity]].
Qed.
