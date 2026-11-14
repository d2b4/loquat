(** C5's completeness model along computations and closures related up
    to a substitution of terms (NbeSbClo.v), in a direction: a
    derivation of [teq_] moves, with the same relation, to related
    closures, and that relation holds of regular computations related
    to related ones, given that the relations at the universes below
    the level are regular and do the same: NbePerMove.v's [teq_move] at
    the laws of NbeSbDir.v, and at C5's new types those of
    NbeSbSumId.v in a direction. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbePerSb.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Export NbePerMove NbeSbSumId NbeSbDir.

(** A relation respects it when it holds of regular computations related
    in either direction to related ones. *)
Definition csbx (R : crel) : Prop := dresp dsb R.

(** * The relations at the natural numbers, the empty and unit types in
    a direction *)

Lemma nat_rel_dsb b c c' d d' : nat_rel c c' -> dsb b d c -> dsb b d' c' ->
  creg d -> creg d' -> nat_rel d d'.
Proof.
  destruct b; intros K H H' _ _; [apply (nat_rel_sb d d' c c') | apply (nat_rel_sb c c' d d')]; assumption.
Qed.

Lemma empty_rel_dsb b c c' d d' : empty_rel c c' -> dsb b d c -> dsb b d' c' ->
  creg d -> creg d' -> empty_rel d d'.
Proof.
  destruct b; intros K H H' _ _; [apply (empty_rel_sb d d' c c') | apply (empty_rel_sb c c' d d')];
    assumption.
Qed.

Lemma unit_rel_dsb b c c' d d' : unit_rel c c' -> dsb b d c -> dsb b d' c' ->
  creg d -> creg d' -> unit_rel d d'.
Proof.
  destruct b; intros K H H' _ _; [apply (unit_rel_sb d d' c c') | apply (unit_rel_sb c c' d d')];
    assumption.
Qed.

(** * Sums and identity types in a direction *)

Lemma dcb_sum_l b A B rho delta A' B' rho' delta' :
  dcb b (TSum A B) rho delta (TSum A' B') rho' delta' -> dcb b A rho delta A' rho' delta'.
Proof. destruct b; apply cclo_sb_sum_l. Qed.

Lemma dcb_sum_r b A B rho delta A' B' rho' delta' :
  dcb b (TSum A B) rho delta (TSum A' B') rho' delta' -> dcb b B rho delta B' rho' delta'.
Proof. destruct b; apply cclo_sb_sum_r. Qed.

Lemma dcb_id_ty b A a0 a1 rho delta A' a0' a1' rho' delta' :
  dcb b (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' -> dcb b A rho delta A' rho' delta'.
Proof. destruct b; apply cclo_sb_id_ty. Qed.

Lemma dcb_id_path b A a0 a1 rho delta A' a0' a1' rho' delta' :
  dcb b (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' ->
  dcb b (TPath (ty_dshift A) a0 a1) rho delta (TPath (ty_dshift A') a0' a1') rho' delta'.
Proof. destruct b; apply cclo_sb_id_path. Qed.

Lemma dsb_cinl b c d : dsb b c d -> cinl d -> cinl c.
Proof. destruct b; intros H X; [apply (cinl_sb _ _ H) | apply (cinl_sb _ _ H)]; exact X. Qed.

Lemma dsb_cinr b c d : dsb b c d -> cinr d -> cinr c.
Proof. destruct b; intros H X; [apply (cinr_sb _ _ H) | apply (cinr_sb _ _ H)]; exact X. Qed.

Lemma dsb_cidp b c d cf : dsb b c d -> cidp d cf -> cidp c cf.
Proof. destruct b; intros H X; [apply (cidp_sb _ _ _ H) | apply (cidp_sb _ _ _ H)]; exact X. Qed.

Lemma dsb_cneut_sum b c d e : dsb b c d -> cneut_sum d e -> cneut_sum c e.
Proof. destruct b; intros H X; [apply (cneut_sum_sb _ _ _ H) | apply (cneut_sum_sb _ _ _ H)]; exact X. Qed.

Lemma dsb_cneut_id b c d e : dsb b c d -> cneut_id d e -> cneut_id c e.
Proof. destruct b; intros H X; [apply (cneut_id_sb _ _ _ H) | apply (cneut_id_sb _ _ _ H)]; exact X. Qed.

Lemma dsb_out b c d : dsb b c d -> dsb b (cout c) (cout d).
Proof. destruct b; apply csb_out. Qed.

Lemma dsb_idpath b c d : dsb b c d -> dsb b (cidpath c) (cidpath d).
Proof. destruct b; apply csb_idpath. Qed.

(** * The relation of a derivation *)

Section Sb.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.
Hypothesis U_sb : forall j, j < l -> csbx (U j).

Theorem teq_sb A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cereg rho -> cereg rho' ->
  (forall b X rX dX X' rX' dX', cereg rX -> cereg rX' ->
     dcb b X rX dX A rho delta -> dcb b X' rX' dX' A' rho' delta' ->
     teq_ l U X rX dX X' rX' dX' R) /\ csbx R.
Proof.
  exact (teq_move dsb dcb dsb_refl dsb_flip dsb_shift dsb_ren dsb_capp dsb_fst dsb_snd
    dsb_snd_at dsb_papp dcb_refl dcb_kripke dcb_shift dcb_ren dcb_head dcb_pi_dom dcb_pi_cod
    dcb_sigma_fst dcb_sigma_snd dcb_path_line dcb_path_ends dcb_glue_T dcb_glue_B dcb_glue_dec
    dcb_unglue dcb_glue_f dcb_glue_equiv dcb_el dcb_reflect dcb_ccons dsb_ccne dsb_cnf dsb_code dcb_code
    cheads_dsb dcb_cne dcb_lhead bool_rel_dsb s1_rel_dsb nat_rel_dsb empty_rel_dsb unit_rel_dsb
    dcb_sum_l dcb_sum_r dcb_id_ty dcb_id_path dsb_cinl dsb_cinr dsb_cidp dsb_cneut_sum dsb_cneut_id dsb_out dsb_idpath
    l U U_creg U_sb A rho delta A' rho' delta' R).
Qed.

End Sb.

(** * Examples *)

(** The payloads of a regular computation are related to themselves in
    either direction. *)
Example dsb_out_refl b c : creg c -> dsb b (cout c) (cout c).
Proof. intros C; apply dsb_out, dsb_refl, C. Qed.
