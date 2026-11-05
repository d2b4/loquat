(** The Kan predicate of C4's completeness model along environments
    related up to a substitution of terms ([ckan_at_esb]), and along the
    abstraction of a decoding at closures related by [cclo_sb]
    ([ckan_at_abs_sb]), as the clause at the decodings ([ukel],
    NbeKanClause.v) needs at those closures of [clsame]. Part
    (n3d8h3c4d) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C4's NbeKanSim.v; the abstraction
    forgets a substitution of terms ([ty_abs_subst]), and its slots
    are related at one fuel for all of them, since [eval_sub] and
    [eval_sup] ask that of an environment.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSbLevels, CartesianUniverses.NbeKanMove,
    CartesianUniverses.Abstraction, CartesianUniverses.NbeComEl,
    CartesianUniverses.SubstLaws, CartesianUniverses.Fuel, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Import Abstraction NbeComEl SubstLaws Fuel.
From Loquat.CartesianUniverses Require Export NbeSbLevels NbeKanMove.
Import ListNotations.

(** * Environments related up to a substitution *)

(** [esb ρ ρ']: regular environments related slot by slot, at one fuel
    for all slots. *)
Definition esb (rho rho' : cenv) : Prop :=
  cereg rho /\ cereg rho' /\
  (forall m, exists m', forall k, vsub m (rho k m) (rho' k m')) /\
  (forall m, exists m', forall k, vsup m (rho' k m) (rho k m')).

Definition desb (b : bool) (rho rho' : cenv) : Prop := if b then esb rho rho' else esb rho' rho.

Lemma desb_flip b rho rho' : desb b rho rho' -> desb (negb b) rho' rho.
Proof. destruct b; exact (fun H => H). Qed.

Lemma esb_shift tau rho rho' : esb rho rho' -> esb (cenv_shift tau rho) (cenv_shift tau rho').
Proof.
  intros (G & G' & H & H'); split; [apply cereg_shift, G | split; [apply cereg_shift, G' | split]];
    intros m; [destruct (H m) as (m1 & K) | destruct (H' m) as (m1 & K)]; exists m1; intros k sigma; apply K.
Qed.

Lemma desb_shift b tau rho rho' : desb b rho rho' -> desb b (cenv_shift tau rho) (cenv_shift tau rho').
Proof. destruct b; apply esb_shift. Qed.

(** Closures of one type at one stage, under environments so related. *)
Lemma cclo_sb_esb A rho rho' delta : esb rho rho' -> cclo_sb A rho delta A rho' delta.
Proof.
  intros (G & G' & H & H'); split; [exact G | split; [exact G' | split]]; intros m.
  - destruct (H m) as (m1 & K); exists var, dvar, m1.
    split; [symmetry; apply ty_subst_id_dvar | split; [apply dcomp_id_r |]].
    apply env_sub_vars, K.
  - destruct (H' m) as (m1 & K); exists var, dvar, m1.
    split; [symmetry; apply ty_subst_id_dvar | split; [apply dcomp_id_r |]].
    apply env_sup_vars, K.
Qed.

Lemma dcb_desb b A rho rho' delta : desb b rho rho' -> dcb b A rho delta A rho' delta.
Proof. destruct b; apply cclo_sb_esb. Qed.

(** A term evaluated under environments so related. *)
Lemma csb_eval_esb t rho rho' delta : esb rho rho' -> csb (ceval t rho delta) (ceval t rho' delta).
Proof.
  intros (G & G' & H & H'); apply csb_eval; [exact G | exact G' | |]; intros m;
    [destruct (H m) as (m1 & K) | destruct (H' m) as (m1 & K)]; exists var, dvar, m1;
    (split; [rewrite tm_dsubst_id, tm_subst_id; reflexivity | split; [apply dcomp_id_r |]]);
    [apply env_sub_vars, K | apply env_sup_vars, K].
Qed.

Lemma dsb_eval_desb b t rho rho' delta : desb b rho rho' -> dsb b (ceval t rho delta) (ceval t rho' delta).
Proof. destruct b; apply csb_eval_esb. Qed.

(** * Relations at environments so related *)

Lemma cper_desb b A rho rho2 delta c c' d d' : cereg rho -> cereg rho2 -> desb b rho2 rho ->
  creg c -> creg c' -> creg d -> creg d' -> dsb b d c -> dsb b d' c' ->
  cper A rho delta c c' -> cper A rho2 delta d d'.
Proof.
  intros G G2 S Cc Cc' Cd Cd' E E' (l & R & D & H).
  destruct (teq_sb_lvl _ _ _ _ _ _ _ _ D G G) as (M & X).
  exists l, R; split; [exact (M b _ _ _ _ _ _ G2 G2 (dcb_desb _ _ _ _ _ S) (dcb_desb _ _ _ _ _ S)) |].
  exact (X b _ _ _ _ H E E' Cd Cd').
Qed.

(** The left computation of a relation may move along [csb]. *)
Lemma cper_l_sb A rho delta c c2 d : cereg rho -> creg c2 -> csb c2 c ->
  cper A rho delta c d -> cper A rho delta c2 d.
Proof.
  intros G R2 H P; destruct (cper_reg _ _ _ _ _ P) as (_ & Rd); destruct P as (l & R & D & P).
  destruct (teq_sb_lvl _ _ _ _ _ _ _ _ D G G) as (_ & X).
  exists l, R; split; [exact D | exact (X true _ _ _ _ P H (dsb_refl true d Rd) R2 Rd)].
Qed.

Lemma cteq_desb b l A rho delta A' rho' delta' rho2 rho2' : cereg rho -> cereg rho' ->
  cereg rho2 -> cereg rho2' -> desb b rho2 rho -> desb b rho2' rho' ->
  cteq l A rho delta A' rho' delta' -> cteq l A rho2 delta A' rho2' delta'.
Proof.
  intros G G' G2 G2' S S' (R & D); exists R.
  exact (proj1 (teq_sb_lvl _ _ _ _ _ _ _ _ D G G') b _ _ _ _ _ _ G2 G2'
    (dcb_desb _ _ _ _ _ S) (dcb_desb _ _ _ _ _ S')).
Qed.

(** * The Kan predicate *)

Theorem ckan_at_esb b l A A' rho rho' delta rho2 rho2' :
  cereg rho -> cereg rho' -> cereg rho2 -> cereg rho2' ->
  desb b rho2 rho -> desb b rho2' rho' ->
  ckan_at l A A' rho rho' delta -> ckan_at l A A' rho2 rho2' delta.
Proof.
  exact (ckan_at_move desb dsb desb_flip desb_shift dsb_eval_desb dsb_shift cper_desb cteq_desb
    b l A A' rho rho' delta rho2 rho2').
Qed.

(** * Along the abstraction of a decoding *)

(** The decoding of a type substituted of terms and dimensions, at its
    stage, is that of the other closure, substituted of terms. *)
Lemma ty_dsubst_sb delta sg tau delta' A' :
  seq (dcomp delta tau) delta' ->
  ty_dsubst delta (ty_subst sg (ty_dsubst tau A'))
  = ty_subst (fun k => tm_dsubst delta (sg k)) (ty_dsubst delta' A').
Proof.
  intros Hd; rewrite ty_dsubst_subst, ty_dsubst_comp, (ty_dsubst_ext A' (fun n => dsubst delta (tau n)) delta' Hd).
  reflexivity.
Qed.

Lemma nth_parts_sb sg A j :
  nth j (ty_parts [] (ty_subst sg A)) abort = tm_subst sg (nth j (ty_parts [] A) abort).
Proof.
  pose proof (ty_parts_subst [] sg A) as P; cbn [upcs] in P; rewrite P.
  exact (map_nth (tm_subst sg) _ abort j).
Qed.

(** The abstraction's environments at closures related by [cclo_sb]. *)
Lemma esb_abs_env u v A rho delta A' rho' delta' : creg u -> creg v ->
  cclo_sb A rho delta A' rho' delta' ->
  esb (abs_env u v (ty_parts [] (ty_dsubst delta A)) rho) (abs_env u v (ty_parts [] (ty_dsubst delta' A')) rho').
Proof.
  intros Cu Cv (G & G' & H & H').
  split; [apply cereg_abs_env; assumption | split; [apply cereg_abs_env; assumption | split]]; intros m.
  - destruct (H m) as (sg & tau & m1 & -> & Sd & K).
    exists (m + m1); intros [| [| j]] sigma; cbn [abs_env ccons scons].
    + apply rsub_of_rle, (proj1 Cu); lia.
    + apply rsub_of_rle, (proj1 Cv); lia.
    + apply vsub_tube; intros s; unfold ceval; rewrite (ty_dsubst_sb delta sg tau delta' A' Sd); rewrite nth_parts_sb.
      apply (rsub_le_r _ _ _ (eval m (nth j (ty_parts [] (ty_dsubst delta' A')) abort) (cat rho' m1) dvar s)).
      * pose proof (proj1 (eval_sub m m (le_n _)) (nth j (ty_parts [] (ty_dsubst delta' A')) abort)
          (fun k => tm_dsubst delta (sg k)) dvar (cat rho m) (cat rho' m1) dvar dvar (erel_cat _ _ G)
          (env_sub_dsubst _ _ _ _ _ _ (env_sub_seq _ _ _ _ _ _ K (fun n => eq_sym (dcomp_id_l _ n))))
          (dcomp_id_r _) s) as X.
        rewrite tm_dsubst_id in X; exact X.
      * apply eval_le; [lia | apply env_le_cat; [exact G' | lia]].
  - destruct (H' m) as (sg & tau & m1 & -> & Sd & K).
    exists (m + S m + m1); intros [| [| j]] sigma; cbn [abs_env ccons scons].
    + apply rsup_of_rle, (proj1 Cu); lia.
    + apply rsup_of_rle, (proj1 Cv); lia.
    + apply vsup_tube; intros s; unfold ceval; rewrite (ty_dsubst_sb delta sg tau delta' A' Sd); rewrite nth_parts_sb.
      apply (rsup_le_r _ _ (eval (m + S m) (tm_subst (fun k => tm_dsubst delta (sg k))
          (nth j (ty_parts [] (ty_dsubst delta' A')) abort)) (cat rho m1) dvar s)).
      * pose proof (proj1 (eval_sup m m) (nth j (ty_parts [] (ty_dsubst delta' A')) abort)
          (fun k => tm_dsubst delta (sg k)) dvar (cat rho m1) (cat rho' m) dvar dvar (erel_cat _ _ G)
          (env_sup_dsubst _ _ _ _ _ _ (env_sup_seq _ _ _ _ _ _ K (fun n => eq_sym (dcomp_id_l _ n))))
          (dcomp_id_r _) s) as X.
        rewrite tm_dsubst_id in X; exact X.
      * apply eval_le; [lia | apply env_le_cat; [exact G | lia]].
Qed.

(** The Kan predicate along the abstraction of a decoding moves along
    closures related by [cclo_sb], in either direction. *)
Theorem ckan_at_abs_sb l A rho delta A' rho' delta' u v A2 rho2 :
  creg u -> creg v -> cereg rho2 -> cclo_sb A rho delta A' rho' delta' ->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta A)) A2 (abs_env u v (ty_parts [] (ty_dsubst delta A)) rho) rho2 dvar <->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta' A')) A2
    (abs_env u v (ty_parts [] (ty_dsubst delta' A')) rho') rho2 dvar.
Proof.
  intros Ru Rv G2 H.
  assert (T : ty_abs [] 2 (ty_dsubst delta A) = ty_abs [] 2 (ty_dsubst delta' A')).
  { destruct H as (_ & _ & H0 & _); destruct (H0 0) as (sg & tau & m1 & -> & Sd & _).
    rewrite (ty_dsubst_sb delta sg tau delta' A' Sd); apply ty_abs_subst. }
  rewrite T; pose proof (esb_abs_env _ _ _ _ _ _ _ _ Ru Rv H) as D; pose proof D as (GE & GE' & _).
  assert (D2 : forall b, desb b rho2 rho2).
  { intros b; assert (R2 : esb rho2 rho2).
    { split; [exact G2 | split; [exact G2 | split]]; intros m; exists m; intros k;
        [apply vsub_refl | apply vsup_refl]. }
    destruct b; exact R2. }
  split; intros K.
  - exact (ckan_at_esb false _ _ _ _ _ _ _ _ GE G2 GE' G2 D (D2 _) K).
  - exact (ckan_at_esb true _ _ _ _ _ _ _ _ GE' G2 GE G2 D (D2 _) K).
Qed.

(** * Examples *)

(** An environment with itself. *)
Example esb_refl rho : cereg rho -> esb rho rho.
Proof.
  intros G; split; [exact G | split; [exact G | split]]; intros m; exists m; intros k;
    [apply vsub_refl | apply vsup_refl].
Qed.
