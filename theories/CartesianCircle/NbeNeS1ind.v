(** C3's [s1ind] on computations, at a stage where its scrutinee reads
    [base] or a normal form that selects no branch: at [base], [s1ind]
    reads, up to the fuel, what its branch at [base] reads, and so is
    related to that branch where the scrutinee reads [base] at every
    later stage; at [loop] at a variable, it reads its branch at [loop]
    applied there, and so is related to what it is related to at each
    later stage, as it reads [loop] or [base] there; at another normal
    form, it reads the neutral [s1ind]
    of the readbacks of its motive and branches, reflected at the motive
    under the scrutinee.

    Source: Written here, after C3's NbeNeIf.v, whose laws of [if] at
    [true], [false] and a neutral it restates for [s1ind] at [base] and
    a neutral, with C3's Evaluation.v ([vs1ind]); the branch at [loop]
    is read back applied at a fresh dimension, as [vs1ind] reads it.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeReify, CartesianCircle.S1indReadings,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianCircle Require Export NbeReify.
From Loquat.CartesianCircle Require Import S1indReadings.

(** * [s1ind] at one fuel *)

Lemma eval_s1ind n C b l x rho delta sigma :
  eval (S n) (s1ind C b l x) rho delta sigma =
  vs1ind n C (venv sigma rho) (dcomp sigma delta) (vshift sigma (eval n b rho delta))
    (vshift sigma (eval n (plam l) rho delta)) (vshift sigma (eval n x rho delta)).
Proof. reflexivity. Qed.

Lemma crnf_comp_eq c d t : comp_eq c d -> crnf c t -> crnf d t.
Proof.
  intros E (m0 & H); exists m0; intros m Hm; apply req_nf_inv; rewrite <- (H m Hm); apply E.
Qed.

(** From a fuel on, the scrutinee shifted to [σ] reads [e] at a lower
    fuel too, as [vs1ind] reads it. *)
Lemma crnf_eval_pred x rho delta sigma e : cereg rho ->
  crnf (comp_shift sigma (ceval x rho delta)) e ->
  exists m0, forall n, m0 <= n ->
    vshift sigma (eval (S n) x (cat rho (S (S n))) delta) dvar = RNf e.
Proof.
  intros G (m0 & H); exists m0; intros n Hn.
  pose proof (eval_le (S n) (S n) x (cat rho (S n)) (cat rho (S (S n))) delta
    (dcomp dvar sigma) ltac:(lia) (cat_le rho (S n) (S (S n)) G ltac:(lia))) as L.
  specialize (H (S n) ltac:(lia)); unfold comp_shift, ceval, vshift in H.
  rewrite H in L; exact L.
Qed.

(** * A scrutinee reading [base] *)

Lemma ceval_s1ind_base C b l x rho delta sigma : cereg rho ->
  crnf (comp_shift sigma (ceval x rho delta)) tbase ->
  exists m0, forall n, m0 <= n ->
    ceval (s1ind C b l x) rho delta (S (S n)) sigma
    = eval (S n) b (cat rho (S (S n))) delta (dcomp dvar sigma).
Proof.
  intros G H; destruct (crnf_eval_pred _ _ _ _ _ G H) as (m0 & E); exists m0; intros n Hn.
  unfold ceval; rewrite eval_s1ind; apply vs1ind_base, E, Hn.
Qed.

(** So at that stage [s1ind] reads, up to the fuel, what the branch
    reads. *)
Lemma rcof_s1ind_base C b l x rho delta sigma : cereg rho ->
  crnf (comp_shift sigma (ceval x rho delta)) tbase ->
  rcof (fun m => ceval (s1ind C b l x) rho delta m sigma)
    (fun m => ceval b rho delta m (dcomp dvar sigma)).
Proof.
  intros G H; destruct (ceval_s1ind_base C b l x rho delta sigma G H) as (m0 & E).
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ (cenv_mono_reg _ G) m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; unfold ceval; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; unfold ceval; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** A computation related to itself is related to an [s1ind] whose
    scrutinee reads [base] at every stage. *)
Lemma cper_s1ind_base A rhoA deltaA C b l x rho delta :
  cereg rhoA -> cteq A rhoA deltaA A rhoA deltaA -> cereg rho ->
  (forall sigma, crnf (comp_shift sigma (ceval x rho delta)) tbase) ->
  cper A rhoA deltaA (ceval b rho delta) (ceval b rho delta) ->
  cper A rhoA deltaA (ceval (s1ind C b l x) rho delta) (ceval b rho delta).
Proof.
  intros GA TA G Hb Hd.
  apply (cglue A rhoA deltaA _ _ GA TA (creg_eval _ _ _ G) Hd); intros s.
  exists (comp_shift s (ceval b rho delta)); split; [apply cper_shift; assumption |].
  left; apply rcof_s1ind_base; [exact G | apply Hb].
Qed.

(** The same at a stage, where the scrutinee reads [base] at every
    later stage, as [cs1] asks of a reading of [base]. *)
Lemma cper_s1ind_shift_base A rhoA deltaA C b l x rho delta sigma :
  cereg rhoA -> cteq A rhoA deltaA A rhoA deltaA -> cereg rho ->
  (forall s, crnf (comp_shift s (comp_shift sigma (ceval x rho delta))) tbase) ->
  cper A rhoA deltaA (comp_shift sigma (ceval b rho delta)) (comp_shift sigma (ceval b rho delta)) ->
  cper A rhoA deltaA (comp_shift sigma (ceval (s1ind C b l x) rho delta))
    (comp_shift sigma (ceval b rho delta)).
Proof.
  intros GA TA G Hb Hd.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  pose proof (fun y => comp_eq_eval_shift y rho delta sigma G) as E.
  assert (Rs : forall y, creg (comp_shift sigma (ceval y rho delta)))
    by (intros y; apply creg_shift, creg_eval, G).
  refine (cper_ext _ _ _ _ _ _ _ _ _ GA GA (ceenv_refl _) (seq_refl _)
            (comp_eq_sym _ _ (E _)) (comp_eq_sym _ _ (E _)) (Rs _) (Rs _) _).
  apply (cper_s1ind_base _ _ _ _ _ _ _ _ _ GA TA Gs).
  - intros s; apply (crnf_comp_eq _ _ _ (comp_eq_shift s _ _ (E x))), Hb.
  - exact (cper_ext _ _ _ _ _ _ _ _ _ GA GA (ceenv_refl _) (seq_refl _) (E _) (E _)
             (creg_eval _ _ _ Gs) (creg_eval _ _ _ Gs) Hd).
Qed.

(** * A scrutinee reading [loop] *)

(** From a fuel at which the scrutinee reads [loop] at [k], [s1ind]
    reads its branch at [loop] applied at [k]. *)
Lemma ceval_s1ind_loop C b l x rho delta sigma k : cereg rho ->
  crnf (comp_shift sigma (ceval x rho delta)) (tloop (dvar k)) ->
  exists m0, forall n, m0 <= n ->
    ceval (s1ind C b l x) rho delta (S (S n)) sigma
    = vpapp n (eval (S n) (plam l) (cat rho (S (S n))) delta (dcomp dvar sigma)) (dvar k).
Proof.
  intros G H; destruct (crnf_eval_pred _ _ _ _ _ G H) as (m0 & E); exists m0; intros n Hn.
  unfold ceval; rewrite eval_s1ind; apply vs1ind_loop, E, Hn.
Qed.

Lemma rcof_s1ind_loop C b l x rho delta sigma k : cereg rho ->
  crnf (comp_shift sigma (ceval x rho delta)) (tloop (dvar k)) ->
  rcof (fun m => ceval (s1ind C b l x) rho delta m sigma)
    (fun m => cpapp (comp_shift sigma (ceval (plam l) rho delta)) (dvar k) m dvar).
Proof.
  intros G H; destruct (ceval_s1ind_loop C b l x rho delta sigma k G H) as (m0 & E).
  pose proof (fun m m' Hm => proj1 (proj2 (proj2 (proj2 (fuel_mono m m' Hm))))) as Fp.
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ (cenv_mono_reg _ G) m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; cbv [cpapp comp_shift vshift]; cbn [dsubst]; apply Fp; [lia |].
    unfold ceval; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; cbv [cpapp comp_shift vshift]; cbn [dsubst]; apply Fp; [lia |].
    unfold ceval; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** A computation related to itself is related to an [s1ind] whose
    scrutinee reads [loop] at [j] from the stage [σ] on, if at each
    later stage it is related to the branch at [loop] applied at [j]'s
    image where that is a variable, and to the branch at [base]
    elsewhere. *)
Lemma cper_s1ind_shift_loop A rhoA deltaA C b l x rho delta sigma j D :
  cereg rhoA -> cteq A rhoA deltaA A rhoA deltaA -> cereg rho -> cper A rhoA deltaA D D ->
  (forall s, crnf (comp_shift s (comp_shift sigma (ceval x rho delta))) (s1nf (s j))) ->
  (forall s k, s j = dvar k -> cper A (cenv_shift s rhoA) (dcomp s deltaA)
     (cpapp (comp_shift (dcomp s sigma) (ceval (plam l) rho delta)) (dvar k)) (comp_shift s D)) ->
  (forall s, s1nf (s j) = tbase -> cper A (cenv_shift s rhoA) (dcomp s deltaA)
     (comp_shift (dcomp s sigma) (ceval b rho delta)) (comp_shift s D)) ->
  cper A rhoA deltaA (comp_shift sigma (ceval (s1ind C b l x) rho delta)) D.
Proof.
  intros GA TA G HD Hc Hv He.
  apply (cglue A rhoA deltaA _ _ GA TA (creg_shift _ _ (creg_eval _ _ _ G)) HD); intros s.
  pose proof (crnf_comp_eq _ _ _ (comp_eq_shift_comp s sigma _ (creg_eval _ _ _ G)) (Hc s)) as H.
  destruct (s j) as [| | k] eqn:Ej.
  1-2: exists (comp_shift (dcomp s sigma) (ceval b rho delta));
    split; [apply He; rewrite Ej; reflexivity | left; exact (rcof_s1ind_base _ _ _ _ _ _ _ G H)].
  exists (cpapp (comp_shift (dcomp s sigma) (ceval (plam l) rho delta)) (dvar k)).
  split; [exact (Hv s k Ej) | left; exact (rcof_s1ind_loop _ _ _ _ _ _ _ _ G H)].
Qed.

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
    = rreflect C (econs (vshift sigma (eval (S n) x (cat rho (S (S n))) delta))
                    (venv sigma (cat rho (S (S n))))) (dcomp sigma delta) (s1ind TC tb tl e).
Proof.
  intros G He Hx (k0 & E0) (k1 & E1) (k2 & E2).
  destruct (crnf_eval_pred _ _ _ _ _ G Hx) as (m0 & Hb).
  pose proof (cenv_mono_reg _ G) as Mr.
  exists (Nat.max m0 (Nat.max k0 (Nat.max k1 k2))); intros n Hn.
  unfold ceval; rewrite eval_s1ind; apply vs1ind_ne; [exact He | apply Hb; lia | | |].
  - revert E0; apply readback_ty_le; [lia | | apply seq_refl].
    intros [| j] s; [apply rle_refl |]; apply rle_ren, Mr; lia.
  - revert E1; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j] s; [apply rle_refl |]; apply Mr; lia.
    + apply vle_shift; intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]].
  - revert E2; apply readback_le; [lia | | apply seq_refl |].
    + intros [| j] s; [apply rle_refl |]; apply Mr; lia.
    + intros s; apply (proj1 (proj2 (proj2 (proj2 (fuel_mono k2 n ltac:(lia)))))).
      apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** So at that stage [s1ind] reads, up to the fuel, the neutral
    [s1ind] reflected at the motive under the scrutinee shifted to the
    stage. *)
Lemma cneu_s1ind A rho' delta' C b l x rho delta sigma e TC tb tl : cereg rho -> ~ s1sel e ->
  crnf (comp_shift sigma (ceval x rho delta)) e ->
  crbty C (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift sigma rho))) (dcomp sigma delta) TC ->
  crb C (ccons (fun _ => vbase) (cenv_shift sigma rho)) (dcomp sigma delta)
    (comp_shift sigma (ceval b rho delta)) tb ->
  crb C (ccons (fun _ => vloop0) (cenv_shift dshift (cenv_shift sigma rho)))
    (dcomp dshift (dcomp sigma delta)) (cloop (comp_shift sigma (ceval (plam l) rho delta))) tl ->
  cteq A rho' delta' C (ccons (comp_shift sigma (ceval x rho delta)) (cenv_shift sigma rho))
    (dcomp sigma delta) ->
  cneu A rho' delta' (ceval (s1ind C b l x) rho delta) sigma (s1ind TC tb tl e).
Proof.
  intros G He Hx H0 H1 H2 T.
  destruct (ceval_s1ind_ne _ _ _ _ _ _ _ _ _ _ _ G He Hx H0 H1 H2) as (m0 & E).
  pose proof (cenv_mono_reg _ G) as Mr.
  exists C, (ccons (comp_shift sigma (ceval x rho delta)) (cenv_shift sigma rho)), (dcomp sigma delta).
  split; [apply cereg_ccons; [apply creg_shift, creg_eval |]; cregs |]. split; [exact T |].
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ Mr m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; apply rle_reflect; [| apply seq_refl].
    intros [| j] s; [| apply rle_refl]; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; apply rle_reflect; [| apply seq_refl].
    intros [| j] s; [apply eval_le; [lia | apply cat_le; [exact G | lia]] |].
    apply Mr; lia.
Qed.
