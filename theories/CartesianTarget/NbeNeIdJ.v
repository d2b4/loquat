(** The identity types' eliminator at a neutral scrutinee in C5's
    completeness model: from a fuel at which the scrutinee reads a
    neutral at an identity type, and the endpoints' type, the motive
    and the base case read back under the variables [vidJ] reflects,
    [idJ] reads the neutral [idJ] reflected at the motive under the
    pair of the left endpoint and the scrutinee, and so is a neutral of
    any closure equal to that one. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeNeSumrec.v for [sumrec] at
    a neutral scrutinee. C4 has no [idJ].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Import Typing NbeNeIf.

(** * A scrutinee reading a neutral at an identity type *)

Lemma eval_idJ n A C c u rho delta sigma :
  eval (S n) (idJ A C c u) rho delta sigma =
  vidJ n A C c (venv sigma rho) (dcomp sigma delta) (vshift sigma (eval n u rho delta)).
Proof. reflexivity. Qed.

(** The singleton's variable [vidJ] reflects for the motive: over the
    right endpoint [va1] weakened, at the endpoints' type at the
    stage. *)
Definition vsing (n : nat) (A : ty) (rho : nat -> val) (delta : stage) (va1 : val) : val :=
  vreflect n (singleton (ty_ren S (ty_dsubst delta A)) (var 0)) (econs (vren S va1) (renv S rho)) dvar
    (var 0).

Lemma vidJ_ne n A C c rho delta x A0 a0 a1 rho1 delta1 e TA TC tc :
  x dvar = RNe (TId A0 a0 a1) rho1 delta1 e ->
  readback_ty n A rho delta = Some TA ->
  readback_ty n C (econs (vsing n A rho delta (eval n a1 rho1 delta1)) (renv S rho)) delta = Some TC ->
  readback n C (econs (eval n (pair (var 0) (trefl (var 0))) (econs (eval n a1 rho1 delta1) rho) dvar) rho)
    delta (eval n c rho delta) = Some tc ->
  vidJ (S n) A C c rho delta x =
  reflect n C (econs (fun s => RPair (eval n a0 rho1 delta1 s) (x s)) rho) delta (idJ TA TC tc e).
Proof.
  intros E E0 E1 E2; cbn [vidJ]; rewrite E.
  unfold vsing, vreflect in E1; rewrite E0, E1, E2; reflexivity.
Qed.

(** The pair of a computation [a] and the scrutinee [x], fuel by fuel. *)
Definition cjpair (a x : comp) : comp := fun m s => RPair (a m s) (x m s).

Lemma creg_cjpair a x : creg a -> creg x -> creg (cjpair a x).
Proof.
  intros (Ma & Va) (Mx & Vx); split.
  - intros m m' Hm s; split; [exact (Ma m m' Hm s) | exact (Mx m m' Hm s)].
  - intros m s s' Hs; split; [exact (Va m s s' Hs) | exact (Vx m s s' Hs)].
Qed.

Section Ne.

Variables (A C : ty) (c u : tm) (rho : cenv) (delta sigma : stage) (A0 : ty) (a0 a1 : tm) (N : cenv)
  (delta1 : stage) (e : tm) (TA TC : ty) (tc : tm).

Local Notation rs := (cenv_shift sigma rho).
Local Notation rS := (cenv_ren S (cenv_shift sigma rho)).
Local Notation ds := (dcomp sigma delta).

(** The singleton's variable, fuel by fuel. *)
Local Notation cs := (fun m => vsing m A (cat rs m) ds (ceval a1 N delta1 m)).

Hypotheses (G : cereg rho) (GN : cereg N)
  (Hb : exists m0, forall m, m0 <= m -> exists delta',
     ceval u rho delta m (dcomp dvar sigma) = RNe (TId A0 a0 a1) (cat N m) delta' e /\ seq delta' delta1)
  (H0 : crbty A rs ds TA)
  (H1 : crbty C (ccons cs rS) ds TC)
  (H2 : crb C (ccons (ceval (pair (var 0) (trefl (var 0))) (ccons (ceval a1 N delta1) rs) dvar) rs) ds
          (ceval c rs ds) tc).

(** From a fuel at which the scrutinee reads the neutral at the stage
    and the endpoints' type, the motive and the base case read back,
    [idJ] reads the neutral [idJ] reflected at the motive under the
    pair of the left endpoint, evaluated in the neutral's environment
    at that fuel, and the scrutinee. That environment lies between
    [N]'s at the fuel and at the next. *)
Lemma ceval_idJ_ne : exists m0, forall n, m0 <= n -> exists rho' delta'',
  env_le (cat N (S n)) rho' /\ env_le rho' (cat N (S (S n))) /\ seq delta'' delta1 /\
  ceval (idJ A C c u) rho delta (S (S n)) sigma
  = reflect n C (econs (fun s => RPair (eval n a0 rho' delta'' s)
                                   (vshift sigma (eval (S n) u (cat rho (S (S n))) delta) s))
                  (venv sigma (cat rho (S (S n))))) ds (idJ TA TC tc e).
Proof.
  destruct Hb as (m0 & Hb'); destruct H0 as (k0 & E0); destruct H1 as (k1 & E1);
    destruct H2 as (k2 & E2).
  pose proof (cereg_mono _ G) as Mr. pose proof (cereg_mono _ GN) as MN.
  exists (Nat.max m0 (Nat.max k0 (Nat.max k1 k2))); intros n Hn.
  destruct (Hb' (S n) ltac:(lia)) as (d' & Eb & Hd).
  destruct (Hb' (S (S n)) ltac:(lia)) as (d2 & Eb2 & _).
  pose proof (eval_le (S n) (S n) u (cat rho (S n)) (cat rho (S (S n))) delta
    (dcomp dvar sigma) ltac:(lia) (cat_le rho (S n) (S (S n)) G ltac:(lia))) as L.
  pose proof (eval_le (S n) (S (S n)) u (cat rho (S (S n))) (cat rho (S (S n))) delta
    (dcomp dvar sigma) ltac:(lia) (env_le_refl _)) as L2.
  unfold ceval in Eb, Eb2; rewrite Eb in L; rewrite Eb2 in L2.
  destruct (eval (S n) u (cat rho (S (S n))) delta (dcomp dvar sigma))
    as [| A' rho' delta'' e' | | | | | | | | | |] eqn:Ex; simpl in L; try contradiction.
  destruct L as (<- & Hd' & <- & Le); simpl in L2; destruct L2 as (_ & _ & _ & Le2).
  assert (Hs : seq delta1 delta'') by (intros i; rewrite <- Hd'; symmetry; apply Hd).
  assert (HN : forall k, k <= S n -> env_le (cat N k) rho').
  { intros k Hk j s; eapply rle_trans; [apply (MN j k (S n)); lia | apply Le]. }
  assert (HR : forall k, k <= S n -> forall j, vle (cat rs k j) (venv sigma (cat rho (S (S n))) j))
    by (intros k Hk j s; apply Mr; lia).
  assert (HRS : forall k, k <= S n -> forall j, vle (cat rS k j) (renv S (venv sigma (cat rho (S (S n)))) j))
    by (intros k Hk j s; apply rle_ren, Mr; lia).
  assert (Ha1 : forall k, k <= n -> vle (ceval a1 N delta1 k) (eval n a1 rho' delta'')).
  { intros k Hk; apply (proj1 (fuel_mono k n Hk)); [apply HN; lia | exact Hs]. }
  exists rho', delta''; split; [apply HN; lia | split; [exact Le2 | split; [intros i; symmetry; apply Hs |]]].
  unfold ceval; rewrite eval_idJ.
  apply (vidJ_ne _ _ _ _ _ _ _ A0 a0 a1 rho' delta''); [exact Ex | | |].
  - revert E0; apply readback_ty_le; [lia | | apply seq_refl].
    intros j; apply HR; lia.
  - revert E1; apply readback_ty_le; [lia | | apply seq_refl].
    intros [| j]; [| apply HRS; lia].
    intros s; unfold vsing; apply vreflect_le; [lia | | apply seq_refl].
    intros [| j]; [intros s'; apply rle_ren, Ha1; lia | apply HRS; lia].
  - revert E2; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j]; [| apply HR; lia].
      intros s; apply eval_le; [lia |]; intros [| j]; [apply Ha1; lia | apply HR; lia].
    + intros s; apply eval_le; [lia |]; intros j; apply HR; lia.
Qed.

(** The pair [idJ] reflects its motive under, as a computation. *)
Local Notation cp := (cjpair (ceval a0 N delta1) (comp_shift sigma (ceval u rho delta))).

(** So at that stage [idJ] reads, up to the fuel, the neutral [idJ]
    reflected at the motive under the pair of the left endpoint and the
    scrutinee shifted to the stage. *)
Lemma rcof_idJ_ne :
  rcof (fun m => ceval (idJ A C c u) rho delta m sigma)
    (fun m => reflect m C (cat (ccons cp rs) m) ds (idJ TA TC tc e)).
Proof.
  destruct ceval_idJ_ne as (m0 & E).
  pose proof (cereg_mono _ G) as Mr. pose proof (cereg_mono _ GN) as MN.
  split; intros m.
  - destruct (E (Nat.max m m0) ltac:(lia)) as (rho' & d'' & _ & L2 & Hs & Em).
    exists (S (S (Nat.max m m0))).
    eapply rle_trans; [apply (cmono_eval _ _ _ Mr m (S (S (Nat.max m m0)))); lia |].
    rewrite Em; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [| apply rle_refl].
    split; [apply (proj1 (fuel_mono (Nat.max m m0) (S (S (Nat.max m m0))) ltac:(lia))); [exact L2 | exact Hs] |].
    apply eval_le; [lia | apply env_le_refl].
  - destruct (E (Nat.max m m0) ltac:(lia)) as (rho' & d'' & L1 & _ & Hs & Em).
    exists (S (S (Nat.max m m0))).
    rewrite Em; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s.
    + split.
      * apply (proj1 (fuel_mono m (Nat.max m m0) ltac:(lia))); [| intros i; symmetry; apply Hs].
        intros k s'; eapply rle_trans; [apply (MN k m (S (Nat.max m m0))); lia | apply L1].
      * apply eval_le; [lia | apply cat_le; [exact G | lia]].
    + apply Mr; lia.
Qed.

(** And that closure is equal to [(A', ρ', δ')] at the level [k]. *)
Lemma cneu_idJ k A' rho' delta' :
  cteq k A' rho' delta' C (ccons cp rs) ds ->
  cneu k (uels k) A' rho' delta' (ceval (idJ A C c u) rho delta) sigma (idJ TA TC tc e).
Proof.
  intros (R1 & T).
  exists C, (ccons cp rs), ds, R1.
  split; [apply cereg_ccons; [| apply cereg_shift, G] |].
  - apply creg_cjpair; [apply creg_eval, GN | apply creg_shift, creg_eval, G].
  - exact (Logic.conj T rcof_idJ_ne).
Qed.

End Ne.
(** * Examples *)

(** The pair of two constant computations reads their pair. *)
Example cjpair_const a x m s : cjpair (fun _ _ => a) (fun _ _ => x) m s = RPair a x.
Proof. reflexivity. Qed.
