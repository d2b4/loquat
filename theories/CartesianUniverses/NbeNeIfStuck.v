(** The readings of [if] at a neutral scrutinee in C4's completeness
    model: at a stage where the scrutinee reads a neutral, an evaluated
    [if] reads the neutral [if] of the readbacks of its motive and
    branches, reflected at the motive's instance at the scrutinee. Split
    from NbeNeIf.v by subject, to keep that file within the line guideline.

    Source: Written here, following C3's NbeNeIf.v (CartesianCircle), as
    NbeNeIf.v does, with that file's departures: C4's reflection takes a
    fuel, so a neutral [if] is reflected with one fuel less than its
    branches read back, and C4's neutral readings ([cneu], NbeReflect.v)
    are taken at a derivation, read here from closures equal at a level.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNeIf, CartesianUniverses.NbeBeta,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.Fuel,
    CartesianUniverses.FuelOrder, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbeNeIf.
From Loquat.CartesianUniverses Require Import NbeBeta NbeShiftLaws Fuel FuelOrder.

(** * A scrutinee reading a neutral *)

(** From a fuel at which the scrutinee reads the neutral [e] at the
    stage and the motive and branches read back, [if] reads the neutral
    [if] reflected at the motive under the scrutinee. *)
Lemma ceval_if_ne C u v1 v2 rho delta sigma e TC t1 t2 : cereg rho ->
  ~ (e = ttrue \/ e = tfalse) ->
  (exists m0, forall m, m0 <= m -> ceval u rho delta m (dcomp dvar sigma) = RNf e) ->
  crbty C (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta) TC ->
  crb C (ccons (fun _ => vtrue) (cenv_shift sigma rho)) (dcomp sigma delta)
    (comp_shift sigma (ceval v1 rho delta)) t1 ->
  crb C (ccons (fun _ => vfalse) (cenv_shift sigma rho)) (dcomp sigma delta)
    (comp_shift sigma (ceval v2 rho delta)) t2 ->
  exists m0, forall n, m0 <= n ->
    ceval (tif C u v1 v2) rho delta (S (S n)) sigma
    = reflect n C (econs (vshift sigma (eval (S n) u (cat rho (S (S n))) delta))
                    (venv sigma (cat rho (S (S n))))) (dcomp sigma delta) (tif TC e t1 t2).
Proof.
  intros G He (m0 & Hb) (k0 & E0) (k1 & E1) (k2 & E2).
  pose proof (cereg_mono _ G) as Mr.
  exists (Nat.max m0 (Nat.max k0 (Nat.max k1 k2))); intros n Hn.
  unfold ceval; rewrite eval_if; apply vif_ne; [exact He | | | |].
  - pose proof (eval_le (S n) (S n) u (cat rho (S n)) (cat rho (S (S n))) delta
      (dcomp dvar sigma) ltac:(lia) (cat_le rho (S n) (S (S n)) G ltac:(lia))) as L.
    unfold ceval in Hb; rewrite Hb in L by lia; exact L.
  - revert E0; apply readback_ty_le; [lia | | apply seq_refl].
    intros [| j] s; [apply rle_refl |]; apply rle_ren, Mr; lia.
  - revert E1; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j] s; [apply rle_refl |]; apply Mr; lia.
    + apply vle_shift; intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]].
  - revert E2; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j] s; [apply rle_refl |]; apply Mr; lia.
    + apply vle_shift; intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** So at that stage [if] reads, up to the fuel, the neutral [if]
    reflected at the motive under the scrutinee shifted to the stage. *)
Lemma rcof_if_ne C u v1 v2 rho delta sigma e TC t1 t2 : cereg rho ->
  ~ (e = ttrue \/ e = tfalse) ->
  (exists m0, forall m, m0 <= m -> ceval u rho delta m (dcomp dvar sigma) = RNf e) ->
  crbty C (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta) TC ->
  crb C (ccons (fun _ => vtrue) (cenv_shift sigma rho)) (dcomp sigma delta)
    (comp_shift sigma (ceval v1 rho delta)) t1 ->
  crb C (ccons (fun _ => vfalse) (cenv_shift sigma rho)) (dcomp sigma delta)
    (comp_shift sigma (ceval v2 rho delta)) t2 ->
  rcof (fun m => ceval (tif C u v1 v2) rho delta m sigma)
    (fun m => reflect m C (cat (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho)) m)
       (dcomp sigma delta) (tif TC e t1 t2)).
Proof.
  intros G He Hb H0 H1 H2.
  destruct (ceval_if_ne _ _ _ _ _ _ _ _ _ _ _ G He Hb H0 H1 H2) as (m0 & E).
  pose proof (cereg_mono _ G) as Mr.
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ Mr m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [| apply rle_refl]; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [apply eval_le; [lia | apply cat_le; [exact G | lia]] |].
    apply Mr; lia.
Qed.

(** And that closure is equal to [(A, ρ', δ')] at the level [l]. *)
Lemma cneu_if l A rho' delta' C u v1 v2 rho delta sigma e TC t1 t2 : cereg rho ->
  ~ (e = ttrue \/ e = tfalse) ->
  (exists m0, forall m, m0 <= m -> ceval u rho delta m (dcomp dvar sigma) = RNf e) ->
  crbty C (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta) TC ->
  crb C (ccons (fun _ => vtrue) (cenv_shift sigma rho)) (dcomp sigma delta)
    (comp_shift sigma (ceval v1 rho delta)) t1 ->
  crb C (ccons (fun _ => vfalse) (cenv_shift sigma rho)) (dcomp sigma delta)
    (comp_shift sigma (ceval v2 rho delta)) t2 ->
  cteq l A rho' delta' C (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho))
    (dcomp sigma delta) ->
  cneu l (uels l) A rho' delta' (ceval (tif C u v1 v2) rho delta) sigma (tif TC e t1 t2).
Proof.
  intros G He Hb H0 H1 H2 (R1 & T).
  exists C, (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho)), (dcomp sigma delta), R1.
  split; [apply cereg_ccons; [apply creg_shift, creg_eval, G | apply cereg_shift, G] |].
  exact (conj T (rcof_if_ne _ _ _ _ _ _ _ _ _ _ _ G He Hb H0 H1 H2)).
Qed.

(** * Examples *)

(** A reading is cofinal with itself, as a neutral [if]'s is with its reflection. *)
Example rcof_if_self C u v1 v2 rho delta sigma :
  rcof (fun m => ceval (tif C u v1 v2) rho delta m sigma) (fun m => ceval (tif C u v1 v2) rho delta m sigma).
Proof. apply rcof_refl. Qed.
