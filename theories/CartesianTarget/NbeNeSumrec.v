(** Sums' eliminator at a neutral scrutinee in C5's completeness
    model: where the scrutinee reads, at a stage, a neutral at a sum,
    an evaluated [sumrec] reads the neutral [sumrec] of the readbacks
    of the motive and of the branches, under variables reflected at
    the sum and at its summands in the neutral's environment,
    reflected at the motive under the scrutinee. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeNeIfStuck.v for [if] at a
    neutral scrutinee, whose neutral is a normal form where [sumrec]'s
    is a neutral at a sum ([RNe]) with an environment of its own, and
    NbeNePair.v for the projections of such a neutral. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Import NbeSemSumrecInj NbeNeIf NbeSemSum.

(** * A scrutinee reading a neutral at a sum *)

(** A computation that reads a neutral at some fuel reads it from
    there on, in the environment its readings give. *)
Lemma cne_reads c s m0 A rho0 delta1 e : cmono c -> c m0 s = RNe A rho0 delta1 e ->
  forall m, m0 <= m -> exists delta', c m s = RNe A (cat (cne_env c s) m) delta' e /\ seq delta' delta1.
Proof.
  intros Mc E m Hm; destruct (ne_shape _ _ _ _ _ _ _ Mc E m) as [E' | (rho' & delta' & E' & Hd)].
  - pose proof (Mc _ _ Hm s) as H; rewrite E, E' in H; simpl in H; contradiction.
  - exists delta'; split; [| exact Hd]; unfold cat, cne_env; rewrite E'; reflexivity.
Qed.

Lemma vsumrec_ne n C l r rho delta x A B rho1 delta1 e TC tl tr :
  x dvar = RNe (TSum A B) rho1 delta1 e ->
  readback_ty n C (econs (vreflect n (TSum A B) (renv S rho1) delta1 (var 0)) (renv S rho)) delta = Some TC ->
  readback n C (econs (fun s => RInl (vreflect n A (renv S rho1) delta1 (var 0) s)) (renv S rho)) delta
    (eval n l (econs (vreflect n A (renv S rho1) delta1 (var 0)) (renv S rho)) delta) = Some tl ->
  readback n C (econs (fun s => RInr (vreflect n B (renv S rho1) delta1 (var 0) s)) (renv S rho)) delta
    (eval n r (econs (vreflect n B (renv S rho1) delta1 (var 0)) (renv S rho)) delta) = Some tr ->
  vsumrec (S n) C l r rho delta x = reflect n C (econs x rho) delta (sumrec TC tl tr e).
Proof.
  intros E E0 E1 E2; cbn [vsumrec]; rewrite E.
  unfold vreflect in E0, E1, E2; cbv beta in E1, E2; rewrite E0, E1, E2; reflexivity.
Qed.

Section Ne.

Variables (C : ty) (l r u : tm) (rho : cenv) (delta sigma : stage) (A B : ty) (N : cenv)
  (delta1 : stage) (e : tm) (TC : ty) (tl tr : tm).

(** The neutral's variables reflected at the sum and at its summands. *)
Local Notation xv T := (creflect T (cenv_ren S N) delta1 (var 0)).
Local Notation rS := (cenv_ren S (cenv_shift sigma rho)).

Hypotheses (G : cereg rho) (GN : cereg N)
  (Hb : exists m0, forall m, m0 <= m -> exists delta',
     ceval u rho delta m (dcomp dvar sigma) = RNe (TSum A B) (cat N m) delta' e /\ seq delta' delta1)
  (H0 : crbty C (ccons (xv (TSum A B)) rS) (dcomp sigma delta) TC)
  (H1 : crb C (ccons (cinjl (xv A)) rS) (dcomp sigma delta) (ceval l (ccons (xv A) rS) (dcomp sigma delta)) tl)
  (H2 : crb C (ccons (cinjr (xv B)) rS) (dcomp sigma delta) (ceval r (ccons (xv B) rS) (dcomp sigma delta)) tr).

(** From a fuel at which the scrutinee reads the neutral at the stage
    and the motive and branches read back, [sumrec] reads the neutral
    [sumrec] reflected at the motive under the scrutinee. *)
Lemma ceval_sumrec_ne : exists m0, forall n, m0 <= n ->
  ceval (sumrec C l r u) rho delta (S (S n)) sigma
  = reflect n C (econs (vshift sigma (eval (S n) u (cat rho (S (S n))) delta))
                  (venv sigma (cat rho (S (S n))))) (dcomp sigma delta) (sumrec TC tl tr e).
Proof.
  destruct Hb as (m0 & Hb'); destruct H0 as (k0 & E0); destruct H1 as (k1 & E1);
    destruct H2 as (k2 & E2).
  pose proof (cereg_mono _ G) as Mr. pose proof (cereg_mono _ GN) as MN.
  exists (Nat.max m0 (Nat.max k0 (Nat.max k1 k2))); intros n Hn.
  destruct (Hb' (S n) ltac:(lia)) as (d' & Eb & Hd).
  pose proof (eval_le (S n) (S n) u (cat rho (S n)) (cat rho (S (S n))) delta
    (dcomp dvar sigma) ltac:(lia) (cat_le rho (S n) (S (S n)) G ltac:(lia))) as L.
  unfold ceval in Eb; rewrite Eb in L.
  destruct (eval (S n) u (cat rho (S (S n))) delta (dcomp dvar sigma))
    as [| A' rho' delta'' e' | | | | | | | | | |] eqn:Ex; simpl in L; try contradiction.
  destruct L as (<- & Hd' & <- & Le).
  assert (Hs : seq delta1 delta'') by (intros i; rewrite <- Hd'; symmetry; apply Hd).
  assert (HX : forall T k, k <= n -> vle (xv T k) (vreflect n T (renv S rho') delta'' (var 0))).
  { intros T k Hk s; apply reflect_le; [lia | | apply dcomp_seq; [apply seq_refl | exact Hs]].
    intros j s'; apply rle_ren; eapply rle_trans; [apply (MN j k (S n)); lia | apply Le]. }
  assert (HR : forall k, k <= S n -> forall j, vle (cat rS k j) (renv S (venv sigma (cat rho (S (S n)))) j))
    by (intros k Hk j s; apply rle_ren, Mr; lia).
  unfold ceval; rewrite eval_sumrec; apply (vsumrec_ne _ _ _ _ _ _ _ A B rho' delta''); [exact Ex | | |].
  - revert E0; apply readback_ty_le; [lia | | apply seq_refl].
    intros [| j]; [apply HX; lia | apply HR; lia].
  - revert E1; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j]; [intros s; apply (HX A k1 ltac:(lia) s) | apply HR; lia].
    + intros s; apply eval_le; [lia |]; intros [| j]; [apply HX; lia | apply HR; lia].
  - revert E2; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j]; [intros s; apply (HX B k2 ltac:(lia) s) | apply HR; lia].
    + intros s; apply eval_le; [lia |]; intros [| j]; [apply HX; lia | apply HR; lia].
Qed.

(** So at that stage [sumrec] reads, up to the fuel, the neutral
    [sumrec] reflected at the motive under the scrutinee shifted to the
    stage. *)
Lemma rcof_sumrec_ne :
  rcof (fun m => ceval (sumrec C l r u) rho delta m sigma)
    (fun m => reflect m C (cat (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho)) m)
       (dcomp sigma delta) (sumrec TC tl tr e)).
Proof.
  destruct ceval_sumrec_ne as (m0 & E).
  pose proof (cereg_mono _ G) as Mr.
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ Mr m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [| apply rle_refl]; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [apply eval_le; [lia | apply cat_le; [exact G | lia]] |].
    apply Mr; lia.
Qed.

(** And that closure is equal to [(A', ρ', δ')] at the level [k]. *)
Lemma cneu_sumrec k A' rho' delta' :
  cteq k A' rho' delta' C (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho))
    (dcomp sigma delta) ->
  cneu k (uels k) A' rho' delta' (ceval (sumrec C l r u) rho delta) sigma (sumrec TC tl tr e).
Proof.
  intros (R1 & T).
  exists C, (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho)), (dcomp sigma delta), R1.
  split; [apply cereg_ccons; [apply creg_shift, creg_eval, G | apply cereg_shift, G] |].
  exact (Logic.conj T rcof_sumrec_ne).
Qed.

End Ne.

(** * Examples *)

(** A constant neutral at a sum reads it from every fuel on. *)
Example cne_reads_const A rho0 delta1 e s :
  forall m, exists delta', (fun (_ : nat) (_ : stage) => RNe A rho0 delta1 e) m s
    = RNe A (cat (cne_env (fun _ _ => RNe A rho0 delta1 e) s) m) delta' e /\ seq delta' delta1.
Proof.
  intros m; apply (cne_reads _ s 0 A rho0 delta1 e); [intros a b _ t; apply rle_refl | reflexivity | lia].
Qed.
