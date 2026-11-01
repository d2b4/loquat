(** The readings of [if] in C4's completeness model (C4's Norm, part
    (n3d8d5a), docs/plans/c4-norm.md): at a stage where the scrutinee
    reads [true] or [false], an evaluated [if] reads, up to the fuel,
    what its branch reads, and is glued to it; at a stage where the
    scrutinee reads a neutral, it reads the neutral [if] of the
    readbacks of its motive and branches, reflected at the motive's
    instance at the scrutinee.

    Source: Written here, following C3's IfReadings.v and NbeNeIf.v
    (CartesianCircle), their lemmas named above, unchanged but for
    C4's reflection and relations. C3's files follow Abel,
    Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU München, §4.5 (p. 47), through C2's and
    C1c's, whose reflection reads an eliminated neutral as the neutral
    elimination of the readbacks of its arguments, here the motive read
    back under a fresh variable and the branches under [true] and
    [false] (Evaluation.v's [vif]). Departures: C4's reflection takes a
    fuel, so a neutral [if] is reflected with one fuel less than its
    branches read back; C4's neutral readings ([cneu], NbeReflect.v)
    are taken at a derivation, read here from closures equal at a
    level; and gluing at the branch is NbeCperStat.v's [cper_glue],
    whose closure is equal to itself at the level of the branch's
    relation.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeCperStat, CartesianUniverses.NbeAgree,
    CartesianUniverses.NbeReflect, CartesianUniverses.NbeBeta,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.Fuel,
    CartesianUniverses.FuelOrder, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Export NbeCperStat NbeAgree NbeReflect.
From Loquat.CartesianUniverses Require Import NbeBeta NbeShiftLaws Fuel FuelOrder.

(** * The readings of [if] at a normal form *)

Lemma vif_true n C rho delta b w1 w2 :
  b dvar = RNf ttrue -> vif (S n) C rho delta b w1 w2 = w1 dvar.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

Lemma vif_false n C rho delta b w1 w2 :
  b dvar = RNf tfalse -> vif (S n) C rho delta b w1 w2 = w2 dvar.
Proof. intros E; simpl; rewrite E; reflexivity. Qed.

Lemma vif_ne n C rho delta b w1 w2 e TC t1 t2 : ~ (e = ttrue \/ e = tfalse) ->
  b dvar = RNf e ->
  readback_ty n C (econs vvar0 (renv S rho)) delta = Some TC ->
  readback n C (econs vtrue rho) delta w1 = Some t1 ->
  readback n C (econs vfalse rho) delta w2 = Some t2 ->
  vif (S n) C rho delta b w1 w2 = reflect n C (econs b rho) delta (tif TC e t1 t2).
Proof.
  intros He E E1 E2 E3; simpl; rewrite E, E1, E2, E3.
  destruct e; try reflexivity; exfalso; tauto.
Qed.

(** * [if] at one fuel *)

Lemma eval_if n C u v1 v2 rho delta sigma :
  eval (S n) (tif C u v1 v2) rho delta sigma =
  vif n C (venv sigma rho) (dcomp sigma delta) (vshift sigma (eval n u rho delta))
    (vshift sigma (eval n v1 rho delta)) (vshift sigma (eval n v2 rho delta)).
Proof. reflexivity. Qed.

Lemma rnfo_nf a t : t = ttrue \/ t = tfalse -> rnfo a = Some t -> a = RNf t.
Proof.
  intros Ht E; destruct a; simpl in E; try discriminate; injection E as <-; try reflexivity;
    destruct Ht; discriminate.
Qed.

(** * A scrutinee reading [true] or [false] *)

(** From a fuel at which the scrutinee reads [true] (or [false]) at the
    stage, [if] reads its first (or second) branch with one fuel less. *)
Lemma ceval_if_branch C u v1 v2 rho delta sigma t v : cereg rho ->
  t = ttrue /\ v = v1 \/ t = tfalse /\ v = v2 ->
  cnf (ceval u rho delta) (dcomp dvar sigma) t ->
  exists m0, forall n, m0 <= n ->
    ceval (tif C u v1 v2) rho delta (S (S n)) sigma
    = eval (S n) v (cat rho (S (S n))) delta (dcomp dvar sigma).
Proof.
  intros G Hv (m0 & H); exists m0; intros n Hn; unfold ceval; rewrite eval_if.
  assert (Eb : eval (S n) u (cat rho (S (S n))) delta (dcomp dvar sigma) = RNf t).
  { apply rnfo_nf; [tauto |].
    eapply rnfo_le; [| exact (H (S n) ltac:(lia))].
    apply eval_le; [lia | apply cat_le; [exact G | lia]]. }
  destruct Hv as [(-> & ->) | (-> & ->)]; [apply vif_true | apply vif_false]; exact Eb.
Qed.

(** So at that stage [if] reads, up to the fuel, what the branch reads. *)
Lemma rcof_if_branch C u v1 v2 rho delta sigma t v : cereg rho ->
  t = ttrue /\ v = v1 \/ t = tfalse /\ v = v2 ->
  cnf (ceval u rho delta) (dcomp dvar sigma) t ->
  rcof (fun m => ceval (tif C u v1 v2) rho delta m sigma)
    (fun m => ceval v rho delta m (dcomp dvar sigma)).
Proof.
  intros G Hv H; destruct (ceval_if_branch C _ _ _ _ _ _ _ _ G Hv H) as (m0 & E).
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ (cereg_mono _ G) m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; unfold ceval; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; unfold ceval; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** At a constant scrutinee the fuel is uniform in the stage, so [if]
    is cofinal with its branch. *)
Lemma ccof_if_const C v1 v2 rho delta t v : cereg rho ->
  t = ttrue /\ v = v1 \/ t = tfalse /\ v = v2 ->
  ccof (ceval (tif C t v1 v2) rho delta) (ceval v rho delta).
Proof.
  intros G Hv; destruct (creg_eval v _ delta G) as (_ & R).
  assert (E : forall n sigma, ceval (tif C t v1 v2) rho delta (S (S n)) sigma
                = eval (S n) v (cat rho (S (S n))) delta (dcomp dvar sigma))
    by (intros n sigma; destruct Hv as [(-> & ->) | (-> & ->)]; reflexivity).
  split; intros m; exists (S (S m)); intros sigma.
  - eapply rle_trans; [apply (cmono_eval _ _ _ (cereg_mono _ G) m (S (S m))); lia |].
    rewrite E; eapply rle_trans; [apply (eval_le (S m) (S (S m))); [lia | apply env_le_refl] |].
    apply (proj1 (rrel_req _ _ (R (S (S m)) _ _ (dcomp_id_l sigma)))).
  - rewrite E; eapply rle_trans; [apply (proj2 (rrel_req _ _ (R m _ _ (dcomp_id_l sigma)))) |].
    apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** A computation related to itself is related to an [if] whose
    scrutinee reads, at every stage, the constant that selects it. *)
Lemma cper_if_branch A rhoA deltaA C u v1 v2 rho delta t v : cereg rhoA -> cereg rho ->
  t = ttrue /\ v = v1 \/ t = tfalse /\ v = v2 ->
  (forall sigma, cnf (ceval u rho delta) sigma t) ->
  cper A rhoA deltaA (ceval v rho delta) (ceval v rho delta) ->
  cper A rhoA deltaA (ceval (tif C u v1 v2) rho delta) (ceval v rho delta).
Proof.
  intros GA G Hv Hb Hd; pose proof Hd as (l & R & D & _).
  apply (cper_glue l _ _ _ _ _ GA (ex_intro _ R D) (creg_eval _ _ _ G) Hd); intros s.
  exists (comp_shift s (ceval v rho delta)); split; [apply cper_shift; assumption |].
  left; apply (rcof_if_branch _ _ _ _ _ _ _ t); [exact G | exact Hv | apply Hb].
Qed.

(** The same at a stage, for a stable scrutinee that reads the
    constant there. *)
Lemma cnf_comp_eq c d sigma t : comp_eq c d -> cnf c sigma t -> cnf d sigma t.
Proof. intros E (m & H); exists m; intros m' Hm; eapply rnfo_le; [apply (proj1 (E m' sigma)) | auto]. Qed.

Lemma cper_if_shift_branch A rhoA deltaA C u v1 v2 rho delta sigma t v :
  cereg rhoA -> cereg rho ->
  t = ttrue /\ v = v1 \/ t = tfalse /\ v = v2 ->
  cboolean (ceval u rho delta) -> cnf (ceval u rho delta) sigma t ->
  cper A rhoA deltaA (comp_shift sigma (ceval v rho delta)) (comp_shift sigma (ceval v rho delta)) ->
  cper A rhoA deltaA (comp_shift sigma (ceval (tif C u v1 v2) rho delta))
    (comp_shift sigma (ceval v rho delta)).
Proof.
  intros GA G Hv (_ & St) Hb Hd.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  assert (Ht : t = ttrue \/ t = tfalse) by tauto.
  pose proof (fun x => comp_eq_shift_eval sigma x rho delta G) as E.
  assert (Rs : forall x, creg (comp_shift sigma (ceval x rho delta)))
    by (intros x; apply creg_shift, creg_eval, G).
  apply (cper_ext _ _ _ _ _ _ _ GA (comp_eq_sym _ _ (E _)) (comp_eq_sym _ _ (E _)) (Rs _) (Rs _)).
  apply (cper_if_branch _ _ _ _ _ _ _ _ _ t _ GA Gs Hv).
  - intros s; apply (cnf_comp_eq _ _ _ _ (E u)), (St sigma s t Ht Hb).
  - exact (cper_ext _ _ _ _ _ _ _ GA (E _) (E _) (creg_eval _ _ _ Gs) (creg_eval _ _ _ Gs) Hd).
Qed.

(** A scrutinee that reads only normal forms reads [e] from some fuel
    on where its normal form is [e]. *)
Lemma cnf_rnf c sigma e : creg c -> (forall m s, rnfs (c m s)) -> cnf c sigma e ->
  exists m0, forall m, m0 <= m -> c m (dcomp dvar sigma) = RNf e.
Proof.
  intros Rc B Hc; destruct (cnf_seq _ _ _ _ Rc (seq_sym _ _ (dcomp_id_l sigma)) Hc) as (m0 & H).
  exists m0; intros m Hm; specialize (H m Hm).
  destruct (B m (dcomp dvar sigma)) as [E | (t & E)]; rewrite E in H |- *; simpl in H;
    congruence.
Qed.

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
    reflected at the motive under the scrutinee shifted to the stage,
    a closure equal to [(A, ρ', δ')] at the level [l]. *)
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
  destruct (ceval_if_ne _ _ _ _ _ _ _ _ _ _ _ G He Hb H0 H1 H2) as (m0 & E).
  pose proof (cereg_mono _ G) as Mr.
  exists C, (ccons (comp_shift sigma (ceval u rho delta)) (cenv_shift sigma rho)), (dcomp sigma delta), R1.
  split; [apply cereg_ccons; [apply creg_shift, creg_eval, G | apply cereg_shift, G] |].
  split; [exact T |].
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ Mr m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [| apply rle_refl]; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; apply reflect_le; [lia | | apply seq_refl].
    intros [| j] s; [apply eval_le; [lia | apply cat_le; [exact G | lia]] |].
    apply Mr; lia.
Qed.

(** * Examples *)

(** An [if] at the constant [true] is cofinal with its first branch. *)
Example ccof_if_true C v1 v2 rho delta : cereg rho ->
  ccof (ceval (tif C ttrue v1 v2) rho delta) (ceval v1 rho delta).
Proof. intros G; apply ccof_if_const; [exact G | left; split; reflexivity]. Qed.
