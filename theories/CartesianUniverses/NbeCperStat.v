(** The statements of C4's completeness model at the relation of a
    closure, [cper] (C4's Norm, part (n3d8d5a), docs/plans/c4-norm.md):
    related computations shifted to a stage, reflection, gluing and
    readback, each from a closure equal to itself at a level, and the
    relation at [bool] at constants. The rules of [if] (NbeSemIf.v)
    use them.

    Source: Written here, following C3's NbeReify.v ([crefl], [cglue],
    [crb_rel] and [crbty_rel]), NbePerShift.v ([cper_shift], with [cper_shift_eval] beside it) and
    NbeSemMotive.v ([cper_bool_const], [cper_rnf]) (CartesianCircle).
    Departure: C3 states reflection, gluing and readback at [cper]
    directly; C4's are stated at a derivation of [teq] and its relation
    (NbeStatTeq.v's [teq_stat_levels]), so each is read here at a
    derivation from the closure, its relation moved to [cper] by
    [cper_iff], and the relation at a shifted closure by
    [teq_shift_lvl].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeSemDsubst.
From Loquat.CartesianUniverses Require Import NbeStatTeq NbeShiftLaws.

(** * Shifts *)

(** Related computations shifted to a stage are related at the shifted
    closure. *)
Lemma cper_shift A rho delta c c' sigma : cereg rho -> cper A rho delta c c' ->
  cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c').
Proof.
  intros G (l & R & D & H).
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D G G sigma) as (R' & D' & T).
  exists l, R'; split; [exact D' | exact (T _ _ H)].
Qed.

(** Related evaluations shifted to a stage are related there, as the
    evaluations at the shifted environments. *)
Lemma cper_shift_eval X E D t E1 D1 t' E2 D2 s : cereg E -> cereg E1 -> cereg E2 ->
  cper X E D (ceval t E1 D1) (ceval t' E2 D2) ->
  cper X (cenv_shift s E) (dcomp s D) (ceval t (cenv_shift s E1) (dcomp s D1)) (ceval t' (cenv_shift s E2) (dcomp s D2)).
Proof.
  intros G G1 G2 P.
  exact (cper_ext _ _ _ _ _ _ _ (cereg_shift s _ G) (comp_eq_shift_eval s t E1 D1 G1) (comp_eq_shift_eval s t' E2 D2 G2)
    (creg_eval _ _ _ (cereg_shift s _ G1)) (creg_eval _ _ _ (cereg_shift s _ G2)) (cper_shift _ _ _ _ _ s G P)).
Qed.

(** * Reflection and gluing *)

(** Reflection: computations that at each stage read a common neutral
    or are related there are related. *)
Lemma cper_reflect l A rho delta c c' : cereg rho -> cteq l A rho delta A rho delta ->
  creg c -> creg c' ->
  (forall sigma,
     (exists e, nterm e /\ cneu l (uels l) A (cenv_shift sigma rho) (dcomp sigma delta) c sigma e /\
                cneu l (uels l) A (cenv_shift sigma rho) (dcomp sigma delta) c' sigma e) \/
     cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c')) ->
  cper A rho delta c c'.
Proof.
  intros G (R & D) Rc Rc' H.
  apply (cper_iff _ _ _ _ _ _ _ _ _ _ G G D).
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D G G) as (Hr & _).
  apply (Hr _ _ Rc Rc'); intros sigma; destruct (H sigma) as [N | P]; [left; exact N | right].
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D G G sigma) as (R' & D' & _).
  pose proof (cereg_shift sigma _ G) as Gs.
  exists R'; split; [exact D' | exact (proj1 (cper_iff _ _ _ _ _ _ _ _ _ _ Gs Gs D') P)].
Qed.

(** Gluing: a computation that at each stage agrees with one related
    to the shift of [d] is related to [d]. *)
Lemma cper_glue l A rho delta c d : cereg rho -> cteq l A rho delta A rho delta -> creg c ->
  cper A rho delta d d ->
  (forall sigma, exists x,
     cper A (cenv_shift sigma rho) (dcomp sigma delta) x (comp_shift sigma d) /\
     cagree l (uels l) A (cenv_shift sigma rho) (dcomp sigma delta) c sigma x) ->
  cper A rho delta c d.
Proof.
  intros G (R & D) Rc Hd H.
  assert (I : forall x y, cper A rho delta x y <-> R x y)
    by (intros x y; exact (cper_iff _ _ _ _ _ _ _ _ x y G G D)).
  apply I; destruct (teq_stat_levels _ _ _ _ _ _ _ _ D G G) as (_ & Hg & _).
  apply (Hg _ _ Rc (proj1 (I _ _) Hd)); intros sigma; destruct (H sigma) as (x & Hx & Ha).
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D G G sigma) as (R' & D' & _).
  pose proof (cereg_shift sigma _ G) as Gs.
  exists x, R'; split; [exact D' | split; [| exact Ha]].
  exact (proj1 (cper_iff _ _ _ _ _ _ _ _ _ _ Gs Gs D') Hx).
Qed.

(** * Readback *)

(** Computations related at a closure equal to another read back alike,
    each at its own closure. *)
Lemma cper_crb l A rho delta A' rho' delta' c c' : cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta' -> cper A rho delta c c' ->
  exists t, crb A rho delta c t /\ crb A' rho' delta' c' t.
Proof.
  intros G G' (R & D) H.
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D G G') as (_ & _ & _ & Hb).
  apply (proj1 (Hb _ _ _ _ D G')), (cper_iff _ _ _ _ _ _ _ _ _ _ G G' D), H.
Qed.

(** Equal closures read back as one type. *)
Lemma cteq_crbty l A rho delta A' rho' delta' : cereg rho -> cereg rho' ->
  cteq l A rho delta A' rho' delta' -> crbty_at A rho delta A' rho' delta'.
Proof.
  intros G G' (R & D).
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D G G') as (_ & _ & _ & Hb).
  exact (proj2 (Hb _ _ _ _ D G')).
Qed.

(** * Booleans *)

Lemma cper_bool_iff rho delta c c' : cereg rho -> cper TBool rho delta c c' <-> bool_rel c c'.
Proof.
  intros G; exact (cper_iff 0 _ _ _ _ _ _ _ c c' G G (teq_bool _ _ rho delta rho delta _ (releq_refl _))).
Qed.

(** A computation reading only normal forms, and at every stage the
    constant [t], is related at [bool] to [t]. *)
Lemma cper_bool_const c t rho delta : t = ttrue \/ t = tfalse -> cereg rho -> creg c ->
  (forall m sigma, rnfs (c m sigma)) -> (forall sigma, cnf c sigma t) ->
  cper TBool rho delta c (ceval t rho delta).
Proof.
  intros Ht G Rc Bc Hc.
  destruct (proj1 (cper_bool_iff _ _ _ _ G) (cper_const t rho rho delta Ht G G))
    as (_ & R & _ & B & _).
  apply (cper_bool_iff _ _ _ _ G); split; [exact Rc | split; [exact R |]].
  split; [split; [exact Bc |] | split; [exact B | intros sigma; exists t; split; [exact (Hc sigma) |]]].
  - intros sigma s t' _ H; rewrite <- (cnf_unique _ _ _ _ (Hc sigma) H); apply Hc.
  - exists 1; intros [| m] Hm; [inversion Hm |]; destruct Ht as [-> | ->]; reflexivity.
Qed.

(** The constant reading of a normal form is related to itself at
    [bool]. *)
Lemma cper_rnf t rho delta : cereg rho -> cper TBool rho delta (fun _ _ => RNf t) (fun _ _ => RNf t).
Proof.
  intros G; apply (cper_bool_iff _ _ _ _ G).
  assert (R : creg (fun _ _ => RNf t))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf t)]).
  assert (N : forall sigma, cnf (fun _ _ => RNf t) sigma t) by (intros sigma; exists 0; reflexivity).
  assert (B : cboolean (fun _ _ => RNf t)).
  { split; [intros m sigma; right; exists t; reflexivity |].
    intros sigma s t' _ H; rewrite <- (cnf_unique _ _ _ _ (N sigma) H); apply N. }
  split; [exact R | split; [exact R | split; [exact B | split; [exact B |]]]].
  intros sigma; exists t; split; apply N.
Qed.

(** * Examples *)

(** [true] is related to itself at [bool], at every stage. *)
Example cper_true_shift rho delta sigma : cereg rho ->
  cper TBool (cenv_shift sigma rho) (dcomp sigma delta) (fun _ _ => RNf ttrue) (fun _ _ => RNf ttrue).
Proof. intros G; apply cper_rnf, cereg_shift, G. Qed.
