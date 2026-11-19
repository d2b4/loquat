(** The relations at C5's new types under cofinal equivalence, C5's
    Norm, part (n4l) (docs/plans/c5-norm.md): the relations at [nat],
    the empty type and the unit type, and the clauses [sum_at] and
    [id_at] of sums and identity types, hold of regular computations
    cofinally equivalent to related ones, as C4's [bool_rel_cof]
    (NbeCofReadings.v) holds at [bool]; and a pair's evaluated path is
    cofinally equivalent to its path's value ([ccof_eval_idpath]).

    Source: Written here, following C5's NbeExtSumId.v and the
    relations at [nat], the empty and unit types in NbeExtReadings.v,
    with cofinal equivalence ([ccof]) in place of pointwise equality
    ([comp_eq]); C4 has none of these types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export NbeCofReadings NbeExtSumId.

(** * Numerals, the empty type and the unit type *)

Lemma cnumeric_cof c d : creg c -> creg d -> ccof c d -> cnumeric c -> cnumeric d.
Proof.
  intros (Mc & _) (Md & _) [L L'] (Hn & Hs & W); split; [| split].
  - intros m sigma; destruct (L' m) as (m' & H); apply (rnfs_le (c m' sigma)); [apply H | apply Hn].
  - intros sigma s t H; destruct (Hs sigma s t (cnf_cle d c sigma t Mc L' H)) as (t' & Ht' & Q).
    exists t'; split; [apply (cnf_cle c); assumption | exact Q].
  - apply (nwf_incl _ _ W); intros sigma t H; exact (cnf_cle d c sigma t Mc L' H).
Qed.

Lemma nat_rel_cof c c' d d' : nat_rel c c' -> ccof c d -> ccof c' d' ->
  creg d -> creg d' -> nat_rel d d'.
Proof.
  intros (Rc & Rc' & Nc & Nc' & H) E E' Rd Rd'.
  split; [exact Rd | split; [exact Rd' | split; [apply (cnumeric_cof c); assumption |
    split; [apply (cnumeric_cof c'); assumption |]]]].
  intros sigma; destruct (H sigma) as (t & Ht & Ht').
  exists t; split; [apply (cnf_cle c); [apply Rd | apply E | exact Ht] | apply (cnf_cle c'); [apply Rd' | apply E' | exact Ht']].
Qed.

Lemma empty_rel_cof c c' d d' : empty_rel c c' -> ccof c d -> ccof c' d' ->
  creg d -> creg d' -> empty_rel d d'.
Proof.
  intros (Rc & Rc' & Nc & Nc' & H) E E' Rd Rd'.
  split; [exact Rd | split; [exact Rd' | split; [| split]]].
  - intros m sigma; destruct (proj2 E m) as (m' & Q); apply (rnfs_le (c m' sigma)); [apply Q | apply Nc].
  - intros m sigma; destruct (proj2 E' m) as (m' & Q); apply (rnfs_le (c' m' sigma)); [apply Q | apply Nc'].
  - intros sigma; destruct (H sigma) as (t & Ht & Ht').
    exists t; split; [apply (cnf_cle c); [apply Rd | apply (proj1 E) | exact Ht]
                    | apply (cnf_cle c'); [apply Rd' | apply (proj1 E') | exact Ht']].
Qed.

Lemma unit_rel_cof c c' d d' : unit_rel c c' -> ccof c d -> ccof c' d' ->
  creg d -> creg d' -> unit_rel d d'.
Proof.
  intros (_ & _ & H) E E' Rd Rd'; split; [exact Rd | split; [exact Rd' |]].
  intros sigma; destruct (H sigma) as [Ht Ht'].
  split; [apply (cnf_cle c); [apply Rd | apply E | exact Ht] | apply (cnf_cle c'); [apply Rd' | apply E' | exact Ht']].
Qed.

(** * Evaluation *)

Lemma ccof_eval_seq t rho rho' delta delta' : cereg rho -> cereg rho' -> cenv_cof rho rho' ->
  seq delta delta' -> ccof (ceval t rho delta) (ceval t rho' delta').
Proof.
  intros G G' E S; apply (ccof_trans _ (ceval t rho' delta)); [exact (ccof_eval t rho rho' delta G G' E) |].
  apply ccof_comp_eq, comp_eq_eval; [intros k; apply comp_eq_refl | exact S].
Qed.

(** * Payloads and paths *)

Lemma cle_out c d : cle c d -> cle (cout c) (cout d).
Proof.
  intros L m; destruct (L m) as (m' & Q); exists m'; intros sigma.
  apply (ord_out rle_order); intros s; apply Q.
Qed.

Lemma cle_idpath c d : cle c d -> cle (cidpath c) (cidpath d).
Proof.
  intros L m; destruct (L m) as (m' & Q); exists m'; intros sigma.
  apply (ord_idpath rle_order); intros s; apply Q.
Qed.

Lemma ccof_out c d : ccof c d -> ccof (cout c) (cout d).
Proof. intros [L L']; split; apply cle_out; assumption. Qed.

Lemma ccof_idpath c d : ccof c d -> ccof (cidpath c) (cidpath d).
Proof. intros [L L']; split; apply cle_idpath; assumption. Qed.

(** A pair's path is cofinal with the path's value. *)
Lemma ccof_eval_idpath a p rho delta : cereg rho ->
  ccof (cidpath (ceval (idpair a p) rho delta)) (ceval p rho delta).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    exact (eval_le k (S k) p (cat rho (S k)) (cat rho (S k)) delta sigma (le_S _ _ (le_n _)) (env_le_refl _)).
  - exists (S m); intros sigma.
    exact (eval_le m m p (cat rho m) (cat rho (S m)) delta sigma (le_n _) (cat_le _ _ _ G (le_S _ _ (le_n _)))).
Qed.

(** * Heads *)

Lemma cinl_cle c d : cle c d -> cinl c -> cinl d.
Proof.
  intros L (m & H); destruct (L m) as (m' & Q); exists m'; pose proof (Q dvar) as Q0.
  destruct (c m dvar); cbn [is_rinl] in H; try discriminate.
  destruct (d m' dvar); simpl in Q0; try contradiction; reflexivity.
Qed.

Lemma cinr_cle c d : cle c d -> cinr c -> cinr d.
Proof.
  intros L (m & H); destruct (L m) as (m' & Q); exists m'; pose proof (Q dvar) as Q0.
  destruct (c m dvar); cbn [is_rinr] in H; try discriminate.
  destruct (d m' dvar); simpl in Q0; try contradiction; reflexivity.
Qed.

Lemma cidp_cle c d cf : cle c d -> cidp c cf -> cidp d cf.
Proof.
  intros L (m & p & H); destruct (L m) as (m' & Q); pose proof (Q dvar) as Q0; rewrite H in Q0.
  destruct (d m' dvar) eqn:Hd; simpl in Q0; try contradiction.
  destruct Q0 as (<- & _); exists m', r; exact Hd.
Qed.

Lemma cneut_sum_cle c d e : cle c d -> cneut_sum c e -> cneut_sum d e.
Proof.
  intros L (m & A & B & rho & delta & H); destruct (L m) as (m' & Q); pose proof (Q dvar) as Q0;
    rewrite H in Q0.
  destruct (d m' dvar) eqn:Hd; simpl in Q0; try contradiction.
  destruct Q0 as (<- & _ & <- & _); exists m', A, B, r, s; exact Hd.
Qed.

Lemma cneut_id_cle c d e : cle c d -> cneut_id c e -> cneut_id d e.
Proof.
  intros L (m & A & a0 & a1 & rho & delta & H); destruct (L m) as (m' & Q); pose proof (Q dvar) as Q0;
    rewrite H in Q0.
  destruct (d m' dvar) eqn:Hd; simpl in Q0; try contradiction.
  destruct Q0 as (<- & _ & <- & _); exists m', A, a0, a1, r, s; exact Hd.
Qed.

Lemma cstab_cof c d : ccof c d -> cstab c -> cstab d.
Proof.
  intros E H s; destruct (H s) as (Hl & Hr & Hi); split; [| split].
  - intros X; apply (cinl_cle (comp_shift s c)); [exact (proj1 (ccof_shift _ _ _ E)) | exact (Hl (cinl_cle _ _ (proj2 E) X))].
  - intros X; apply (cinr_cle (comp_shift s c)); [exact (proj1 (ccof_shift _ _ _ E)) | exact (Hr (cinr_cle _ _ (proj2 E) X))].
  - intros cf X; destruct (Hi cf (cidp_cle _ _ _ (proj2 E) X)) as (cf' & Hc & Hs).
    exists cf'; split; [exact (cidp_cle _ _ _ (proj1 (ccof_shift _ _ _ E)) Hc) | exact Hs].
Qed.

(** * The clauses *)

Lemma sum_at_cof RA RB c c' d d' :
  cresp ccof RA -> cresp ccof RB -> sum_at RA RB c c' -> ccof c d -> ccof c' d' ->
  creg d -> creg d' -> sum_at RA RB d d'.
Proof.
  intros XA XB (Sc & Sc' & H) E E' Rd Rd'.
  split; [exact (cstab_cof _ _ E Sc) | split; [exact (cstab_cof _ _ E' Sc') |]].
  destruct H as [(L & L' & Ha) | [(L & L' & Ha) | (e & N & N')]].
  - left; split; [exact (cinl_cle _ _ (proj1 E) L) | split; [exact (cinl_cle _ _ (proj1 E') L') |]].
    apply (XA _ _ _ _ Ha); [apply ccof_out, E | apply ccof_out, E' | apply creg_out, Rd | apply creg_out, Rd'].
  - right; left; split; [exact (cinr_cle _ _ (proj1 E) L) | split; [exact (cinr_cle _ _ (proj1 E') L') |]].
    apply (XB _ _ _ _ Ha); [apply ccof_out, E | apply ccof_out, E' | apply creg_out, Rd | apply creg_out, Rd'].
  - right; right; exists e; split; [exact (cneut_sum_cle _ _ _ (proj1 E) N) | exact (cneut_sum_cle _ _ _ (proj1 E') N')].
Qed.

Lemma id_at_cof RP c c' d d' :
  cresp ccof RP -> id_at RP c c' -> ccof c d -> ccof c' d' ->
  creg d -> creg d' -> id_at RP d d'.
Proof.
  intros XP (Sc & Sc' & H) E E' Rd Rd'.
  split; [exact (cstab_cof _ _ E Sc) | split; [exact (cstab_cof _ _ E' Sc') |]].
  destruct H as [(cf & cf' & L & L' & Hs & Ha) | (e & N & N')].
  - left; exists cf, cf'; split; [exact (cidp_cle _ _ _ (proj1 E) L) |
      split; [exact (cidp_cle _ _ _ (proj1 E') L') | split; [exact Hs |]]].
    apply (XP _ _ _ _ Ha); [apply ccof_idpath, E | apply ccof_idpath, E' | apply creg_idpath, Rd | apply creg_idpath, Rd'].
  - right; exists e; split; [exact (cneut_id_cle _ _ _ (proj1 E) N) | exact (cneut_id_cle _ _ _ (proj1 E') N')].
Qed.

(** * Examples *)

(** A computation related to itself at [nat] is related at [nat] to a
    regular computation cofinally equivalent to it. *)
Example nat_rel_cof_refl c d : nat_rel c c -> ccof c d -> creg d -> nat_rel c d.
Proof.
  intros H E Rd; pose proof H as (Rc & _).
  exact (nat_rel_cof _ _ _ _ H (ccof_refl c) E Rc Rd).
Qed.
