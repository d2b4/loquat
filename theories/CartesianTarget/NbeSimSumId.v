(** Similarity in a direction (NbeSimDir.v) at C5's new types: the
    relations at the natural numbers, the empty type and the unit type
    hold of computations similar to related ones; similar computations
    read the same heads of sums and identity types, the same neutrals,
    and similar payloads and paths; and similar closures of sums and of
    identity types have similar parts, an identity type's path type
    among them. The laws NbePerMove.v asks at these types. A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeSimS1.v and NbeSimDir.v
    (CartesianUniverses) at [bool]; the heads and parts are new with
    C5's types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export NbeSimDir.

(** * The relations at the natural numbers, the empty and unit types *)

Lemma cnumeric_sim c d : csim c d -> cnumeric c <-> cnumeric d.
Proof.
  intros H; pose proof (fun sigma t => cnf_sim c d sigma t H) as E.
  split; intros (Hn & Hs & W); split; [| split | | split].
  - intros m sigma; apply (rnfs_sim _ _ (H m sigma)), Hn.
  - intros sigma s t Ht; destruct (Hs sigma s t (proj2 (E _ _) Ht)) as (t' & Ht' & N).
    exists t'; split; [apply E, Ht' | exact N].
  - apply (nwf_incl _ _ W); intros sigma t Ht; apply E, Ht.
  - intros m sigma; apply (rnfs_sim _ _ (H m sigma)), Hn.
  - intros sigma s t Ht; destruct (Hs sigma s t (proj1 (E _ _) Ht)) as (t' & Ht' & N).
    exists t'; split; [apply E, Ht' | exact N].
  - apply (nwf_incl _ _ W); intros sigma t Ht; apply E, Ht.
Qed.

Lemma nat_rel_sim c c' d d' : creg c -> creg c' -> creg d -> creg d' ->
  csim c d -> csim c' d' -> nat_rel c c' <-> nat_rel d d'.
Proof.
  intros Rc Rc' Rd Rd' H H'.
  pose proof (cnumeric_sim _ _ H) as B; pose proof (cnumeric_sim _ _ H') as B'.
  split; intros (_ & _ & Bc & Bc' & K); (split; [assumption | split; [assumption |]]);
    (split; [apply B; exact Bc | split; [apply B'; exact Bc' |]]);
    intros sigma; destruct (K sigma) as (t & Ht & Ht'); exists t;
    (split; [apply (cnf_sim _ _ _ _ H), Ht | apply (cnf_sim _ _ _ _ H'), Ht']).
Qed.

Lemma empty_rel_sim c c' d d' : creg c -> creg c' -> creg d -> creg d' ->
  csim c d -> csim c' d' -> empty_rel c c' <-> empty_rel d d'.
Proof.
  intros Rc Rc' Rd Rd' H H'.
  split; intros (_ & _ & Bc & Bc' & K); (split; [assumption | split; [assumption |]]);
    (split; [intros m sigma; apply (rnfs_sim _ _ (H m sigma)), Bc
            | split; [intros m sigma; apply (rnfs_sim _ _ (H' m sigma)), Bc' |]]);
    intros sigma; destruct (K sigma) as (t & Ht & Ht'); exists t;
    (split; [apply (cnf_sim _ _ _ _ H), Ht | apply (cnf_sim _ _ _ _ H'), Ht']).
Qed.

Lemma unit_rel_sim c c' d d' : creg c -> creg c' -> creg d -> creg d' ->
  csim c d -> csim c' d' -> unit_rel c c' <-> unit_rel d d'.
Proof.
  intros Rc Rc' Rd Rd' H H'.
  split; intros (_ & _ & K); (split; [assumption | split; [assumption |]]);
    intros sigma; destruct (K sigma) as (Ht & Ht');
    (split; [apply (cnf_sim _ _ _ _ H), Ht | apply (cnf_sim _ _ _ _ H'), Ht']).
Qed.

Lemma nat_rel_dsim b c c' d d' : nat_rel c c' -> dsim b d c -> dsim b d' c' ->
  creg d -> creg d' -> nat_rel d d'.
Proof.
  intros K H H' Rd Rd'; pose proof K as (Rc & Rc' & _); destruct b;
    [apply (nat_rel_sim d d' c c') | apply (nat_rel_sim c c' d d')]; assumption.
Qed.

Lemma empty_rel_dsim b c c' d d' : empty_rel c c' -> dsim b d c -> dsim b d' c' ->
  creg d -> creg d' -> empty_rel d d'.
Proof.
  intros K H H' Rd Rd'; pose proof K as (Rc & Rc' & _); destruct b;
    [apply (empty_rel_sim d d' c c') | apply (empty_rel_sim c c' d d')]; assumption.
Qed.

Lemma unit_rel_dsim b c c' d d' : unit_rel c c' -> dsim b d c -> dsim b d' c' ->
  creg d -> creg d' -> unit_rel d d'.
Proof.
  intros K H H' Rd Rd'; pose proof K as (Rc & Rc' & _); destruct b;
    [apply (unit_rel_sim d d' c c') | apply (unit_rel_sim c c' d d')]; assumption.
Qed.

(** * Heads and parts of sums and identity types *)

Lemma cinl_sim c d : csim c d -> cinl c <-> cinl d.
Proof.
  intros H; split; intros (m & X); exists m; pose proof (H m dvar) as S;
    destruct (c m dvar), (d m dvar); simpl in *; try discriminate; try contradiction; reflexivity.
Qed.

Lemma cinr_sim c d : csim c d -> cinr c <-> cinr d.
Proof.
  intros H; split; intros (m & X); exists m; pose proof (H m dvar) as S;
    destruct (c m dvar), (d m dvar); simpl in *; try discriminate; try contradiction; reflexivity.
Qed.

Lemma cidp_sim c d cf : csim c d -> cidp c cf <-> cidp d cf.
Proof.
  intros H; split; intros (m & p & X); pose proof (H m dvar) as S; rewrite X in S.
  - destruct (d m dvar) eqn:Ed; simpl in S; try contradiction; try discriminate.
    destruct S as [<- _]; exists m; eexists; exact Ed.
  - destruct (c m dvar) eqn:Ec; simpl in S; try contradiction; try discriminate.
    destruct S as [-> _]; exists m; eexists; exact Ec.
Qed.

Lemma cneut_sum_sim c d e : csim c d -> cneut_sum c e <-> cneut_sum d e.
Proof.
  intros H; split; intros (m & A & B & r & dl & X); pose proof (H m dvar) as S; rewrite X in S.
  - destruct (rsim_ne_inv _ _ _ _ _ S) as (A' & r' & d' & xi & tau & Hd & HA & _).
    destruct A'; try discriminate; exists m, A'1, A'2, r', d'; exact Hd.
  - destruct (rsim_ne_inv_r _ _ _ _ _ S) as (A' & r' & d' & xi & tau & Hd & HA & _); subst A'.
    exists m, (ty_ren xi (ty_dsubst tau A)), (ty_ren xi (ty_dsubst tau B)), r', d'; exact Hd.
Qed.

Lemma cneut_id_sim c d e : csim c d -> cneut_id c e <-> cneut_id d e.
Proof.
  intros H; split; intros (m & A & a0 & a1 & r & dl & X); pose proof (H m dvar) as S; rewrite X in S.
  - destruct (rsim_ne_inv _ _ _ _ _ S) as (A' & r' & d' & xi & tau & Hd & HA & _).
    destruct A'; try discriminate; exists m, A', t, t0, r', d'; exact Hd.
  - destruct (rsim_ne_inv_r _ _ _ _ _ S) as (A' & r' & d' & xi & tau & Hd & HA & _); subst A'.
    exists m, (ty_ren xi (ty_dsubst tau A)), (tm_ren xi (tm_dsubst tau a0)), (tm_ren xi (tm_dsubst tau a1)), r', d';
      exact Hd.
Qed.

Lemma csim_out c d : csim c d -> csim (cout c) (cout d).
Proof. intros H m; apply vsim_out, H. Qed.

Lemma csim_idpath c d : csim c d -> csim (cidpath c) (cidpath d).
Proof. intros H m; apply vsim_idpath, H. Qed.

Lemma dcinl b c d : dsim b c d -> cinl d -> cinl c.
Proof. destruct b; intros H X; apply (cinl_sim _ _ H), X. Qed.

Lemma dcinr b c d : dsim b c d -> cinr d -> cinr c.
Proof. destruct b; intros H X; apply (cinr_sim _ _ H), X. Qed.

Lemma dcidp b c d cf : dsim b c d -> cidp d cf -> cidp c cf.
Proof. destruct b; intros H X; apply (cidp_sim _ _ _ H), X. Qed.

Lemma dcneut_sum b c d e : dsim b c d -> cneut_sum d e -> cneut_sum c e.
Proof. destruct b; intros H X; apply (cneut_sum_sim _ _ _ H), X. Qed.

Lemma dcneut_id b c d e : dsim b c d -> cneut_id d e -> cneut_id c e.
Proof. destruct b; intros H X; apply (cneut_id_sim _ _ _ H), X. Qed.

Lemma dsim_out b c d : dsim b c d -> dsim b (cout c) (cout d).
Proof. destruct b; apply csim_out. Qed.

Lemma dsim_idpath b c d : dsim b c d -> dsim b (cidpath c) (cidpath d).
Proof. destruct b; apply csim_idpath. Qed.

(** * Closures of sums and identity types *)

(** An identity type's path type, whose type line is constant. *)
Lemma cclo_sim_id_path A a0 a1 rho delta A' a0' a1' rho' delta' :
  cclo_sim (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' ->
  cclo_sim (TPath (ty_dshift A) a0 a1) rho delta (TPath (ty_dshift A') a0' a1') rho' delta'.
Proof.
  intros H m; destruct (H m) as (z & tau & E & S & R); injection E as EA E0 E1.
  exists z, tau; split; [| split; [exact S | exact R]].
  subst; cbn [ty_ren ty_dsubst]; rewrite ty_dshift_sim; reflexivity.
Qed.

Lemma dclo_sum_l b A B rho delta A' B' rho' delta' :
  dclo b (TSum A B) rho delta (TSum A' B') rho' delta' -> dclo b A rho delta A' rho' delta'.
Proof. destruct b; apply cclo_sim_sum_l. Qed.

Lemma dclo_sum_r b A B rho delta A' B' rho' delta' :
  dclo b (TSum A B) rho delta (TSum A' B') rho' delta' -> dclo b B rho delta B' rho' delta'.
Proof. destruct b; apply cclo_sim_sum_r. Qed.

Lemma dclo_id_ty b A a0 a1 rho delta A' a0' a1' rho' delta' :
  dclo b (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' -> dclo b A rho delta A' rho' delta'.
Proof. destruct b; apply cclo_sim_id_ty. Qed.

Lemma dclo_id_path b A a0 a1 rho delta A' a0' a1' rho' delta' :
  dclo b (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' ->
  dclo b (TPath (ty_dshift A) a0 a1) rho delta (TPath (ty_dshift A') a0' a1') rho' delta'.
Proof. destruct b; apply cclo_sim_id_path. Qed.
