(** Splits in C2's completeness model: an evaluated split reads, at
    each stage, the branch its first cofibration selects there, with
    one fuel less, so it is cofinal with its first branch where that
    cofibration holds, and it is related by gluing to a computation
    that each branch is related to from the stages where it is read.

    Source: Written here, following C1c's NbeSplit.v (CartesianPiSigma),
    unchanged but for its imports, since C2's completeness model keeps
    C1c's laws, with Glue cases, under the names its proofs use. C1c's
    file follows C1c's NbeNeIf.v, where an [if] reads its branch stage
    by stage, and the gluing law of NbeGlue.v, proved at every type in
    NbeReify.v. A cofibration that holds at a stage holds at every later
    one, but one that fails may hold later, so a split may read its
    second branch at a stage and its first at a later one; gluing asks
    agreement at each stage only.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianInterval.InstanceLaws,
    CartesianInterval.Decision, CartesianGlue.NbeReifyTy,
    CartesianGlue.NbeNeIf, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianGlue Require Export NbeReifyTy NbeNeIf.
Import ListNotations.

(** * Readings of an evaluated split *)

(** At a stage, a split reads the branch its first cofibration selects
    there, with one fuel less. *)
Lemma ceval_split_branch a t b u v rho delta sigma :
  (if decide [] (csubst (dcomp sigma delta) a) then t else u) = v ->
  forall n, ceval (tsplit a t b u) rho delta (S n) sigma = eval n v (cat rho (S n)) delta sigma.
Proof. intros <- n; unfold ceval; cbn [eval]; destruct (decide _ _); reflexivity. Qed.

(** A term that at a stage reads as another with one fuel less reads
    there, up to the fuel, what the other reads. *)
Lemma rcof_branch t v rho delta sigma : cereg rho ->
  (forall n, ceval t rho delta (S n) sigma = eval n v (cat rho (S n)) delta sigma) ->
  rcof (fun m => ceval t rho delta m sigma) (fun m => comp_shift sigma (ceval v rho delta) m dvar).
Proof.
  intros G E; destruct (creg_eval v _ delta G) as (_ & R).
  split; intros m; [exists m | exists (S m)]; cbv beta; unfold comp_shift, vshift.
  - destruct m as [| n]; [exact I |]; rewrite E.
    eapply rle_trans; [apply (eval_le n (S n)); [lia | apply env_le_refl] |].
    apply (proj2 (rrel_req _ _ (R (S n) _ _ (dcomp_id_l sigma)))).
  - rewrite E; eapply rle_trans; [apply (proj1 (rrel_req _ _ (R m _ _ (dcomp_id_l sigma)))) |].
    apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** So at that stage a split reads, up to the fuel, what the branch
    reads. *)
Lemma rcof_split_branch a t b u v rho delta sigma : cereg rho ->
  (if decide [] (csubst (dcomp sigma delta) a) then t else u) = v ->
  rcof (fun m => ceval (tsplit a t b u) rho delta m sigma)
    (fun m => comp_shift sigma (ceval v rho delta) m dvar).
Proof. intros G Hv; exact (rcof_branch _ _ _ _ _ G (ceval_split_branch a t b u v rho delta sigma Hv)). Qed.

(** Where the first cofibration holds, a split is cofinal with its first branch. *)
Lemma ccof_split_l a t b u rho delta : cereg rho -> entails [] (csubst delta a) ->
  ccof (ceval (tsplit a t b u) rho delta) (ceval t rho delta).
Proof.
  intros G Ha.
  assert (E : forall n sigma, ceval (tsplit a t b u) rho delta (S n) sigma
                = eval n t (cat rho (S n)) delta sigma).
  { intros n sigma; apply ceval_split_branch.
    rewrite (decide_complete _ _ (entails_nil_comp _ sigma _ Ha)); reflexivity. }
  split; intros m; [exists m | exists (S m)]; intros sigma.
  - destruct m as [| n]; [exact I |]; rewrite E; apply eval_le; [lia | apply env_le_refl].
  - rewrite E; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

(** * Gluing *)

(** A split is related to a computation that each branch is related
    to, from each stage on where the first cofibration selects it. *)
Lemma cper_split A rho delta a t b u rho0 d : cereg rho -> cereg rho0 ->
  cteq A rho delta A rho delta -> cper A rho delta d d ->
  (forall sigma, entails [] (csubst (dcomp sigma delta) a) ->
     cper A (cenv_shift sigma rho) (dcomp sigma delta)
       (comp_shift sigma (ceval t rho0 delta)) (comp_shift sigma d)) ->
  (forall sigma, ~ entails [] (csubst (dcomp sigma delta) a) ->
     cper A (cenv_shift sigma rho) (dcomp sigma delta)
       (comp_shift sigma (ceval u rho0 delta)) (comp_shift sigma d)) ->
  cper A rho delta (ceval (tsplit a t b u) rho0 delta) d.
Proof.
  intros G G0 T D Ht Hu; apply (cglue A rho delta _ d G T (creg_eval _ _ _ G0) D).
  intros sigma; destruct (entails_dec [] (csubst (dcomp sigma delta) a)) as [Ha | Ha].
  - exists (comp_shift sigma (ceval t rho0 delta)); split; [exact (Ht sigma Ha) |].
    left; apply rcof_split_branch; [exact G0 |].
    rewrite (decide_complete _ _ Ha); reflexivity.
  - exists (comp_shift sigma (ceval u rho0 delta)); split; [exact (Hu sigma Ha) |].
    left; apply rcof_split_branch; [exact G0 |].
    destruct (decide _ _) eqn:D'; [exact (False_ind _ (Ha (decide_sound _ _ D'))) | reflexivity].
Qed.

(** * Examples *)

(** A split whose first cofibration is [⊤] is cofinal with its first
    branch. *)
Example ccof_split_top t b u rho delta : cereg rho ->
  ccof (ceval (tsplit ctop t b u) rho delta) (ceval t rho delta).
Proof. intros G; apply ccof_split_l; [exact G | apply decide_sound; reflexivity]. Qed.
