(** C5's completeness model along computations and closures related up
    to a substitution of terms (NbeSbClo.v), in a direction: a
    derivation of [teq_] moves, with the same relation, to related
    closures, and that relation holds of regular computations related
    to related ones, given that the relations at the universes below
    the level are regular and do the same: NbePerMove.v's [teq_move] at
    the laws of this relation, those at C5's new types from
    NbeSbSumId.v. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbePerSb.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Export NbePerMove NbeSbSumId.
From Loquat.CartesianTarget Require Import Equivalences.
Import ListNotations.

(** * The relation in a direction *)

Definition dsb (b : bool) (c d : comp) : Prop := if b then csb c d else csb d c.

Definition dcb (b : bool) (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  if b then cclo_sb A rho delta A' rho' delta' else cclo_sb A' rho' delta' A rho delta.

(** A relation respects it when it holds of regular computations related
    in either direction to related ones. *)
Definition csbx (R : crel) : Prop := dresp dsb R.

(** A type in an environment extended by related computations. *)
Lemma cclo_sb_ccons A x y rho delta : cereg rho -> csb x y ->
  cclo_sb A (ccons x rho) delta A (ccons y rho) delta.
Proof.
  intros G Hx; pose proof Hx as (Cx & Cy & H & H').
  split; [apply cereg_ccons; assumption | split; [apply cereg_ccons; assumption | split]]; intros m.
  - destruct (csb_sub _ _ m Hx) as (m1 & H1).
    exists var, dvar, (m + m1); split; [symmetry; apply ty_subst_id_dvar | split; [apply dcomp_id_r |]].
    intros k j s _; destruct (eval_var_cases j k (cat (ccons x rho) m) delta s) as [-> | ->]; [apply rsub_bot |].
    destruct k as [| k]; [apply H1; lia | apply rsub_of_rle, (proj1 (G k)); lia].
  - destruct (csb_sup _ _ m Hx) as (m1 & H1).
    exists var, dvar, (m + m1); split; [symmetry; apply ty_subst_id_dvar | split; [apply dcomp_id_r |]].
    intros [| k] s; [apply H1; lia | apply rsup_of_rle, (proj1 (G k)); lia].
Qed.

Lemma dsb_refl b c : creg c -> dsb b c c.
Proof. destruct b; apply csb_refl. Qed.

Lemma dsb_flip b c d : dsb b c d -> dsb (negb b) d c.
Proof. destruct b; exact (fun H => H). Qed.

Lemma dsb_shift b sigma c d : dsb b c d -> dsb b (comp_shift sigma c) (comp_shift sigma d).
Proof. destruct b; apply csb_shift. Qed.

Lemma dsb_ren b xi c d : dsb b c d -> dsb b (cren xi c) (cren xi d).
Proof. destruct b; apply csb_ren. Qed.

Lemma dsb_capp b f f' x x' : dsb b f f' -> dsb b x x' -> dsb b (capp f x) (capp f' x').
Proof. destruct b; apply csb_capp. Qed.

Lemma dsb_fst b c d : dsb b c d -> dsb b (cfst c) (cfst d).
Proof. destruct b; apply csb_fst. Qed.

Lemma dsb_snd b c d : dsb b c d -> dsb b (csnd c) (csnd d).
Proof. destruct b; apply csb_snd. Qed.

Lemma dsb_snd_at b c d a a' : dsb b c d -> dsb b a a' -> dsb b (csnd_at c a) (csnd_at d a').
Proof. destruct b; apply csb_snd_at. Qed.

Lemma dsb_papp b c d r : dsb b c d -> dsb b (cpapp c r) (cpapp d r).
Proof. destruct b; apply csb_papp. Qed.

(** * Closures in a direction *)

Lemma dcb_refl b A rho delta : cereg rho -> dcb b A rho delta A rho delta.
Proof. destruct b; apply cclo_sb_refl. Qed.

Lemma dcb_kripke b A rho delta A' rho' delta' xi sigma :
  dcb b A rho delta A' rho' delta' ->
  dcb b A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
    A' (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta').
Proof. destruct b; apply cclo_sb_kripke. Qed.

Lemma dcb_shift b A rho delta A' rho' delta' sigma :
  dcb b A rho delta A' rho' delta' ->
  dcb b A (cenv_shift sigma rho) (dcomp sigma delta) A' (cenv_shift sigma rho') (dcomp sigma delta').
Proof. destruct b; apply cclo_sb_shift. Qed.

Lemma dcb_ren b A rho delta A' rho' delta' xi :
  dcb b A rho delta A' rho' delta' ->
  dcb b A (cenv_ren xi rho) delta A' (cenv_ren xi rho') delta'.
Proof. destruct b; apply cclo_sb_ren. Qed.

Lemma dcb_head b A rho delta A' rho' delta' :
  dcb b A rho delta A' rho' delta' -> ty_same_head A A'.
Proof.
  destruct b; intros H; [exact (cclo_sb_head _ _ _ _ _ _ H) |].
  exact (ty_same_head_sym _ _ (cclo_sb_head _ _ _ _ _ _ H)).
Qed.

Lemma dcb_pi_dom b A B rho delta A' B' rho' delta' :
  dcb b (TPi A B) rho delta (TPi A' B') rho' delta' -> dcb b A rho delta A' rho' delta'.
Proof. destruct b; apply cclo_sb_pi_dom. Qed.

Lemma dcb_pi_cod b A B rho delta A' B' rho' delta' a a' :
  dcb b (TPi A B) rho delta (TPi A' B') rho' delta' -> dsb b a a' ->
  dcb b B (ccons a rho) delta B' (ccons a' rho') delta'.
Proof. destruct b; apply cclo_sb_pi_cod. Qed.

Lemma dcb_sigma_fst b A B rho delta A' B' rho' delta' :
  dcb b (TSigma A B) rho delta (TSigma A' B') rho' delta' -> dcb b A rho delta A' rho' delta'.
Proof. destruct b; apply cclo_sb_sigma_fst. Qed.

Lemma dcb_sigma_snd b A B rho delta A' B' rho' delta' a a' :
  dcb b (TSigma A B) rho delta (TSigma A' B') rho' delta' -> dsb b a a' ->
  dcb b B (ccons a rho) delta B' (ccons a' rho') delta'.
Proof. destruct b; apply cclo_sb_sigma_snd. Qed.

Lemma dcb_path_line b A a0 a1 rho delta A' a0' a1' rho' delta' r :
  dcb b (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  dcb b A rho (dscons r delta) A' rho' (dscons r delta').
Proof. destruct b; apply cclo_sb_path_line. Qed.

Lemma dcb_path_ends b A a0 a1 rho delta A' a0' a1' rho' delta' :
  dcb b (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' ->
  dsb b (ceval a0 rho delta) (ceval a0' rho' delta') /\
  dsb b (ceval a1 rho delta) (ceval a1' rho' delta').
Proof. destruct b; apply cclo_sb_path_ends. Qed.

Lemma dcb_glue_T b a T f B rho delta a' T' f' B' rho' delta' :
  dcb b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> dcb b T rho delta T' rho' delta'.
Proof. destruct b; apply cclo_sb_glue_T. Qed.

Lemma dcb_glue_B b a T f B rho delta a' T' f' B' rho' delta' :
  dcb b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> dcb b B rho delta B' rho' delta'.
Proof. destruct b; apply cclo_sb_glue_B. Qed.

Lemma dcb_glue_dec b a T f B rho delta a' T' f' B' rho' delta' :
  dcb b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  decide [] (csubst delta a) = decide [] (csubst delta' a') /\
  forall sigma, decide [] (csubst (dcomp sigma delta) a) = decide [] (csubst (dcomp sigma delta') a').
Proof.
  destruct b; intros H; [exact (cclo_sb_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ H) |].
  destruct (cclo_sb_glue_dec _ _ _ _ _ _ _ _ _ _ _ _ H) as (E & F).
  split; [symmetry; exact E | intros sigma; symmetry; apply F].
Qed.

Lemma dcb_unglue b a T f B rho delta a' T' f' B' rho' delta' c c' :
  dcb b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' -> dsb b c c' ->
  dsb b (cunglue a rho delta (ceval f rho delta) c) (cunglue a' rho' delta' (ceval f' rho' delta') c').
Proof. destruct b; apply cclo_sb_unglue. Qed.

Lemma dcb_glue_f b a T f B rho delta a' T' f' B' rho' delta' :
  dcb b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  dsb b (ceval f rho delta) (ceval f' rho' delta').
Proof. destruct b; apply cclo_sb_glue_f. Qed.

Lemma dcb_glue_equiv b a T f B rho delta a' T' f' B' rho' delta' :
  dcb b (TGlue a T f B) rho delta (TGlue a' T' f' B') rho' delta' ->
  dcb b (equiv T B) rho delta (equiv T' B') rho' delta'.
Proof. destruct b; apply cclo_sb_glue_equiv. Qed.

Lemma dcb_el b t rho delta t' rho' delta' :
  dcb b (TEl t) rho delta (TEl t') rho' delta' -> dsb b (ceval t rho delta) (ceval t' rho' delta').
Proof. destruct b; apply cclo_sb_el. Qed.

Lemma dcb_reflect b A rho delta A' rho' delta' e :
  dcb b A rho delta A' rho' delta' -> dsb b (creflect A rho delta e) (creflect A' rho' delta' e).
Proof. destruct b; apply cclo_sb_reflect. Qed.

Lemma dcb_ccons b A x y rho delta : cereg rho -> dsb b x y ->
  dcb b A (ccons x rho) delta A (ccons y rho) delta.
Proof. destruct b; apply cclo_sb_ccons. Qed.

(** * Readings in a direction *)

Lemma dsb_ccne b c d sigma e : dsb b c d -> ccne c sigma e <-> ccne d sigma e.
Proof. destruct b; intros H; [| symmetry]; apply csb_ccne, H. Qed.

Lemma dsb_cnf b c d sigma t : dsb b c d -> cnf c sigma t <-> cnf d sigma t.
Proof. destruct b; intros H; [| symmetry]; apply csb_cnf, H. Qed.

Lemma dsb_code b c d sigma A delta : dsb b c d -> ccode d sigma A delta ->
  exists A' delta', ccode c sigma A' delta'.
Proof.
  destruct b; intros H Hc;
    [destruct (csb_ccode_r _ _ _ _ _ H Hc) as (A' & d' & _ & _ & Hc' & _)
    | destruct (csb_ccode _ _ _ _ _ H Hc) as (A' & d' & _ & _ & Hc' & _)];
    exists A', d'; exact Hc'.
Qed.

Lemma dcb_code b c d sigma A delta A' delta' :
  creg c -> creg d -> dsb b c d -> ccode c sigma A delta -> ccode d sigma A' delta' ->
  dcb b A (ccode_env c sigma) delta A' (ccode_env d sigma) delta'.
Proof. destruct b; intros; [apply cclo_sb_code | apply (cclo_sb_code d c)]; assumption. Qed.

Lemma cheads_dsb b c d : dsb b c d -> cheads d -> cheads c.
Proof. destruct b; [apply cheads_sb | apply cheads_sb_r]. Qed.

Lemma dcb_cne b c d sigma m A rho delta e :
  creg c -> creg d -> dsb b c d -> c m sigma = RNe A rho delta e ->
  exists m' A' rho' delta', d m' sigma = RNe A' rho' delta' e /\
    dcb b A (cne_env c sigma) delta A' (cne_env d sigma) delta'.
Proof. destruct b; intros _ _; [apply cclo_sb_cne | apply cclo_sb_cne_r]. Qed.

Lemma dcb_lhead b A rho delta A' rho' delta' :
  dcb b A rho delta A' rho' delta' -> lhead A rho delta <-> lhead A' rho' delta'.
Proof. destruct b; intros H; [| symmetry]; apply lhead_sb, H. Qed.

Lemma bool_rel_dsb b c c' d d' : bool_rel c c' -> dsb b d c -> dsb b d' c' ->
  creg d -> creg d' -> bool_rel d d'.
Proof.
  destruct b; intros K H H' _ _; [apply (bool_rel_sb d d' c c') | apply (bool_rel_sb c c' d d')]; assumption.
Qed.

Lemma s1_rel_dsb b c c' d d' : s1_rel c c' -> dsb b d c -> dsb b d' c' ->
  creg d -> creg d' -> s1_rel d d'.
Proof.
  destruct b; intros K H H' _ _; [apply (s1_rel_sb d d' c c') | apply (s1_rel_sb c c' d d')]; assumption.
Qed.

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

Lemma dsb_cneut b c d e : dsb b c d -> cneut d e -> cneut c e.
Proof. destruct b; intros H X; [apply (cneut_sb _ _ _ H) | apply (cneut_sb _ _ _ H)]; exact X. Qed.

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
    dcb_sum_l dcb_sum_r dcb_id_ty dcb_id_path dsb_cinl dsb_cinr dsb_cidp dsb_cneut dsb_out dsb_idpath
    l U U_creg U_sb A rho delta A' rho' delta' R).
Qed.

End Sb.

(** * Examples *)

(** The relation in either direction of a regular computation with itself. *)
Example dsb_both c : creg c -> dsb true c c /\ dsb false c c.
Proof. intros C; split; apply dsb_refl, C. Qed.
