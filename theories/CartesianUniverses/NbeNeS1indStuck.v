(** The readings of [s1ind] at a normal form that selects no branch in
    C4's completeness model: where the scrutinee reads such a normal
    form, an evaluated [s1ind] reads the neutral [s1ind] of the readbacks
    of its motive and branches, reflected at the motive under the
    scrutinee. Split from NbeNeS1ind.v by subject, to keep that file
    within the line guideline.

    Source: Written here, following C3's NbeNeS1ind.v (CartesianCircle),
    as NbeNeS1ind.v does; the branch at [loop] is read back applied at a
    fresh dimension, as [vs1ind] reads it. Departures, as in C4's
    NbeNeIfStuck.v: C4's reflection takes a fuel, so a neutral [s1ind] is
    reflected with one fuel less than its branches read back, and C4's
    neutral readings ([cneu], NbeReflect.v) are taken at a derivation,
    read here from closures equal at a level.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeNeS1ind, CartesianUniverses.NbeBeta,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.Fuel,
    CartesianUniverses.FuelOrder, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbeNeS1ind.
From Loquat.CartesianUniverses Require Import NbeBeta NbeShiftLaws Fuel FuelOrder.

(** * A scrutinee reading a normal form that selects no branch *)

(** The branch at [loop] applied at the fresh dimension [0], as
    [vs1ind] reads it back. *)
Definition cloop (w : comp) : comp := fun m s => vpapp m (w m (dcomp s dshift)) (s 0).

(** From a fuel at which the scrutinee reads [e] at the stage and the
    motive and branches read back, [s1ind] reads the neutral [s1ind]
    reflected at the motive under the scrutinee. *)
Lemma ceval_s1ind_ne C b l x rho delta sigma e TC tb tl : cereg rho -> ~ s1sel e ->
  crnf (comp_shift sigma (ceval x rho delta)) e ->
  crbty C (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta) TC ->
  crb C (ccons (fun _ => vbase) (cenv_shift sigma rho)) (dcomp sigma delta)
    (comp_shift sigma (ceval b rho delta)) tb ->
  crb C (ccons (fun _ => vloop0) (cenv_shift dshift (cenv_shift sigma rho)))
    (dcomp dshift (dcomp sigma delta)) (cloop (comp_shift sigma (ceval (plam l) rho delta))) tl ->
  exists m0, forall n, m0 <= n ->
    ceval (s1ind C b l x) rho delta (S (S n)) sigma
    = reflect n C (econs (vshift sigma (eval (S n) x (cat rho (S (S n))) delta))
                    (venv sigma (cat rho (S (S n))))) (dcomp sigma delta) (s1ind TC tb tl e).
Proof.
  intros G He Hx (k0 & E0) (k1 & E1) (k2 & E2).
  destruct (crnf_eval_pred _ _ _ _ _ G Hx) as (m0 & Hb).
  pose proof (cereg_mono _ G) as Mr.
  exists (Nat.max m0 (Nat.max k0 (Nat.max k1 k2))); intros n Hn.
  unfold ceval; rewrite eval_s1ind; apply vs1ind_ne; [exact He | apply Hb; lia | | |].
  - revert E0; apply readback_ty_le; [lia | | apply seq_refl].
    intros [| j] s; [apply rle_refl |]; apply rle_ren, Mr; lia.
  - revert E1; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j] s; [apply rle_refl |]; apply Mr; lia.
    + apply vle_shift; intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]].
  - revert E2; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j] s; [apply rle_refl |]; apply Mr; lia.
    + intros s; apply vpapp_le; [lia |].
      apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** So at that stage [s1ind] reads, up to the fuel, the neutral
    [s1ind] reflected at the motive under the scrutinee shifted to the
    stage. *)
Lemma rcof_s1ind_ne C b w x rho delta sigma e TC tb tl : cereg rho -> ~ s1sel e ->
  crnf (comp_shift sigma (ceval x rho delta)) e ->
  crbty C (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta) TC ->
  crb C (ccons (fun _ => vbase) (cenv_shift sigma rho)) (dcomp sigma delta)
    (comp_shift sigma (ceval b rho delta)) tb ->
  crb C (ccons (fun _ => vloop0) (cenv_shift dshift (cenv_shift sigma rho)))
    (dcomp dshift (dcomp sigma delta)) (cloop (comp_shift sigma (ceval (plam w) rho delta))) tl ->
  rcof (fun m => ceval (s1ind C b w x) rho delta m sigma)
    (fun m => reflect m C (cat (ccons (comp_shift sigma (ceval x rho delta)) (cenv_shift sigma rho)) m)
       (dcomp sigma delta) (s1ind TC tb tl e)).
Proof.
  intros G He Hx H0 H1 H2.
  destruct (ceval_s1ind_ne _ _ _ _ _ _ _ _ _ _ _ G He Hx H0 H1 H2) as (m0 & E).
  pose proof (cereg_mono _ G) as Mr.
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ Mr m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [| apply rle_refl]; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [apply eval_le; [lia | apply cat_le; [exact G | lia]] |].
    apply Mr; lia.
Qed.

(** And it is neutral there, at a closure equal to [(A, ρ', δ')] at the
    level [l]. *)
Lemma cneu_s1ind l A rho' delta' C b w x rho delta sigma e TC tb tl : cereg rho -> ~ s1sel e ->
  crnf (comp_shift sigma (ceval x rho delta)) e ->
  crbty C (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta) TC ->
  crb C (ccons (fun _ => vbase) (cenv_shift sigma rho)) (dcomp sigma delta)
    (comp_shift sigma (ceval b rho delta)) tb ->
  crb C (ccons (fun _ => vloop0) (cenv_shift dshift (cenv_shift sigma rho)))
    (dcomp dshift (dcomp sigma delta)) (cloop (comp_shift sigma (ceval (plam w) rho delta))) tl ->
  cteq l A rho' delta' C (ccons (comp_shift sigma (ceval x rho delta)) (cenv_shift sigma rho))
    (dcomp sigma delta) ->
  cneu l (uels l) A rho' delta' (ceval (s1ind C b w x) rho delta) sigma (s1ind TC tb tl e).
Proof.
  intros G He Hx H0 H1 H2 (R1 & T).
  exists C, (ccons (comp_shift sigma (ceval x rho delta)) (cenv_shift sigma rho)), (dcomp sigma delta), R1.
  split; [apply cereg_ccons; [apply creg_shift, creg_eval, G | apply cereg_shift, G] |].
  exact (conj T (rcof_s1ind_ne _ _ _ _ _ _ _ _ _ _ _ G He Hx H0 H1 H2)).
Qed.
