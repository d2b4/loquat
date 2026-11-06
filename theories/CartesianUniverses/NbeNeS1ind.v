(** The readings of [s1ind] in C4's completeness model (C4's Norm,
    part (n3d8d4b1), docs/plans/c4-norm.md): at a stage where the
    scrutinee reads [base], an evaluated [s1ind] reads, up to the fuel,
    what its branch at [base] reads, and is glued to it where the
    scrutinee reads [base] at every later stage; at [loop] at a
    variable, it reads its branch at [loop] applied there, and so is
    glued to what it is related to at each later stage, as it reads
    [loop] or [base] there; at another normal form, it reads the
    neutral [s1ind] of the readbacks of its motive and branches,
    reflected at the motive under the scrutinee.

    Source: Written here, following C3's S1indReadings.v and
    NbeNeS1ind.v (CartesianCircle), their lemmas named above but for
    the reading at a stuck composition, which the rule [E_s1ind_com]
    waits on with C4's Kan predicate (part (n3d8d4b4)); unchanged but
    for C4's reflection and relations. C3's files restate C3's
    NbeNeIf.v for the circle, with C3's Evaluation.v ([vs1ind]); the
    branch at [loop] is read back applied at a fresh dimension, as
    [vs1ind] reads it. Departures, as in C4's NbeNeIf.v: C4's
    reflection takes a fuel, so a neutral [s1ind] is reflected with one
    fuel less than its branches read back; C4's neutral readings
    ([cneu], NbeReflect.v) are taken at a derivation, read here from
    closures equal at a level; gluing is NbeCperStat.v's [cper_glue];
    and C3's [crnf_comp_eq] is C4's [crnf_ext] (NbeExtReadings.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeCperStat, CartesianUniverses.NbeAgree,
    CartesianUniverses.NbeReflect, CartesianUniverses.NbeBeta,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeExtReadings,
    CartesianUniverses.Fuel, CartesianUniverses.FuelOrder, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbeCperStat NbeAgree NbeReflect.
From Loquat.CartesianUniverses Require Import NbeBeta NbeShiftLaws NbeExtReadings Fuel FuelOrder.

(** * The readings of [s1ind] at a normal form *)

Lemma vs1ind_base n C rho delta wb wl x :
  x dvar = RNf tbase -> vs1ind (S n) C rho delta wb wl x = wb dvar.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

Lemma vs1ind_loop n C rho delta wb wl x j :
  x dvar = RNf (tloop (dvar j)) -> vs1ind (S n) C rho delta wb wl x = vpapp n (wl dvar) (dvar j).
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

(** A normal form that selects a branch: [base], or [loop] at a
    dimension variable. *)
Definition s1sel (e : tm) : Prop := e = tbase \/ exists j, e = tloop (dvar j).

Lemma vs1ind_ne n C rho delta wb wl x e TC tb tl : ~ s1sel e ->
  x dvar = RNf e ->
  readback_ty n C (econs vvar0 (renv S rho)) delta = Some TC ->
  readback n C (econs vbase rho) delta wb = Some tb ->
  readback n C (econs vloop0 (venv dshift rho)) (dcomp dshift delta)
    (fun sigma => vpapp n (wl (dcomp sigma dshift)) (sigma 0)) = Some tl ->
  vs1ind (S n) C rho delta wb wl x = reflect n C (econs x rho) delta (s1ind TC tb tl e).
Proof.
  intros He E E1 E2 E3; simpl; rewrite E, E1, E2, E3.
  destruct e; try reflexivity; try (exfalso; apply He; left; reflexivity).
  destruct d; try reflexivity; exfalso; apply He; right; eexists; reflexivity.
Qed.

(** * [s1ind] at one fuel *)

Lemma eval_s1ind n C b l x rho delta sigma :
  eval (S n) (s1ind C b l x) rho delta sigma =
  vs1ind n C (venv sigma rho) (dcomp sigma delta) (vshift sigma (eval n b rho delta))
    (vshift sigma (eval n (plam l) rho delta)) (vshift sigma (eval n x rho delta)).
Proof. reflexivity. Qed.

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
  - eapply rle_trans; [apply (cmono_eval _ _ _ (cereg_mono _ G) m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; unfold ceval; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; unfold ceval; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** A computation related to itself is related to an [s1ind] whose
    scrutinee reads [base] at every stage. *)
Lemma cper_s1ind_base A rhoA deltaA C b l x rho delta : cereg rhoA -> cereg rho ->
  (forall sigma, crnf (comp_shift sigma (ceval x rho delta)) tbase) ->
  cper A rhoA deltaA (ceval b rho delta) (ceval b rho delta) ->
  cper A rhoA deltaA (ceval (s1ind C b l x) rho delta) (ceval b rho delta).
Proof.
  intros GA G Hb Hd; pose proof Hd as (l0 & R & D & _).
  apply (cper_glue l0 _ _ _ _ _ GA (ex_intro _ R D) (creg_eval _ _ _ G) Hd); intros s.
  exists (comp_shift s (ceval b rho delta)); split; [apply cper_shift; assumption |].
  left; apply rcof_s1ind_base; [exact G | apply Hb].
Qed.

(** The same at a stage, where the scrutinee reads [base] at every
    later stage, as [s1per] asks of a reading of [base]. *)
Lemma cper_s1ind_shift_base A rhoA deltaA C b l x rho delta sigma : cereg rhoA -> cereg rho ->
  (forall s, crnf (comp_shift s (comp_shift sigma (ceval x rho delta))) tbase) ->
  cper A rhoA deltaA (comp_shift sigma (ceval b rho delta)) (comp_shift sigma (ceval b rho delta)) ->
  cper A rhoA deltaA (comp_shift sigma (ceval (s1ind C b l x) rho delta))
    (comp_shift sigma (ceval b rho delta)).
Proof.
  intros GA G Hb Hd.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  pose proof (fun y => comp_eq_shift_eval sigma y rho delta G) as E.
  assert (Rs : forall y, creg (comp_shift sigma (ceval y rho delta)))
    by (intros y; apply creg_shift, creg_eval, G).
  apply (cper_ext _ _ _ _ _ _ _ GA (comp_eq_sym _ _ (E _)) (comp_eq_sym _ _ (E _)) (Rs _) (Rs _)).
  apply (cper_s1ind_base _ _ _ _ _ _ _ _ _ GA Gs).
  - intros s; apply (crnf_ext _ _ _ (comp_eq_shift s _ _ (E x))), Hb.
  - exact (cper_ext _ _ _ _ _ _ _ GA (E _) (E _) (creg_eval _ _ _ Gs) (creg_eval _ _ _ Gs) Hd).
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
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ (cereg_mono _ G) m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; cbv [cpapp comp_shift vshift]; cbn [dsubst]; apply vpapp_le; [lia |].
    unfold ceval; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; cbv [cpapp comp_shift vshift]; cbn [dsubst]; apply vpapp_le; [lia |].
    unfold ceval; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** A computation related to itself is related to an [s1ind] whose
    scrutinee reads [loop] at [j] from the stage [σ] on, if at each
    later stage it is related to the branch at [loop] applied at [j]'s
    image where that is a variable, and to the branch at [base]
    elsewhere. *)
Lemma cper_s1ind_shift_loop A rhoA deltaA C b l x rho delta sigma j D :
  cereg rhoA -> cereg rho -> cper A rhoA deltaA D D ->
  (forall s, crnf (comp_shift s (comp_shift sigma (ceval x rho delta))) (s1nf (s j))) ->
  (forall s k, s j = dvar k -> cper A (cenv_shift s rhoA) (dcomp s deltaA)
     (cpapp (comp_shift (dcomp s sigma) (ceval (plam l) rho delta)) (dvar k)) (comp_shift s D)) ->
  (forall s, s1nf (s j) = tbase -> cper A (cenv_shift s rhoA) (dcomp s deltaA)
     (comp_shift (dcomp s sigma) (ceval b rho delta)) (comp_shift s D)) ->
  cper A rhoA deltaA (comp_shift sigma (ceval (s1ind C b l x) rho delta)) D.
Proof.
  intros GA G HD Hc Hv He; pose proof HD as (l0 & R & DR & _).
  apply (cper_glue l0 _ _ _ _ _ GA (ex_intro _ R DR) (creg_shift _ _ (creg_eval _ _ _ G)) HD); intros s.
  pose proof (crnf_ext _ _ _ (comp_eq_shift_comp s sigma _ (creg_eval _ _ _ G)) (Hc s)) as H.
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
