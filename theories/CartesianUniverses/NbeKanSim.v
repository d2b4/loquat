(** The Kan predicate of C4's completeness model is invariant under
    environments similar slot by slot, in either direction
    ([ckan_at_denv]), and the Kan predicate along the abstraction of a
    decoding moves along equal code closures ([ckan_at_abs_eq]) and
    similar ones ([ckan_at_abs_sim]), as the producers of the Kan
    clause at the decodings ([ukel], NbeKanClause.v) need at the
    similar and equal closures of [clsame] (C4's Norm, parts
    (n3d8h1d1b1) and (n3d8h1d1b2), docs/plans/c4-norm.md).

    Source: Written here, after C4's NbeKanCof.v, with the moves of
    NbeSimLevels.v's [teq_sim_lvl] at the identity renaming; C3
    (CartesianCircle) has no universes, and needs no such move.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanCof, CartesianUniverses.NbeKanMove,
    CartesianUniverses.NbeSimLevels,
    CartesianUniverses.NbeComEl, CartesianUniverses.Abstraction,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.ContextLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import Abstraction NbeSimLevels NbeComEl SyntaxLaws ContextLaws.
From Loquat.CartesianUniverses Require Export NbeKanCof NbeKanMove.
Import ListNotations.

(** * Environments similar slot by slot *)

(** [denv b ρ ρ']: each computation of [ρ] is similar to [ρ']'s in the
    direction [b]. *)
Definition denv (b : bool) (rho rho' : cenv) : Prop := forall k, dsim b (rho k) (rho' k).

Lemma denv_flip b rho rho' : denv b rho rho' -> denv (negb b) rho' rho.
Proof. intros H k; apply dsim_flip, H. Qed.

Lemma denv_shift b sigma rho rho' : denv b rho rho' -> denv b (cenv_shift sigma rho) (cenv_shift sigma rho').
Proof. intros H k; apply dsim_shift, H. Qed.

(** Closures of one type at one stage, under environments similar slot
    by slot, are similar at the identity renaming. *)
Lemma dclo_denv b A rho rho' delta : denv b rho rho' -> dclo b A rho delta A rho' delta.
Proof.
  assert (K : forall rho0 rho1, (forall k, csim (rho0 k) (rho1 k)) -> cclo_sim A rho0 delta A rho1 delta).
  { intros rho0 rho1 H m; exists (fun k => k), dvar.
    split; [rewrite ty_dsubst_id, ty_ren_id; reflexivity |].
    split; [intros i; reflexivity | intros k; apply H]. }
  intros H; destruct b; apply K, H.
Qed.

(** A term evaluated under environments similar slot by slot. *)
Lemma dsim_eval b t rho rho' delta : denv b rho rho' -> dsim b (ceval t rho delta) (ceval t rho' delta).
Proof.
  assert (K : forall rho0 rho1, (forall k, csim (rho0 k) (rho1 k)) ->
    csim (ceval t rho0 delta) (ceval t rho1 delta)).
  { intros rho0 rho1 H; apply csim_eval; intros m; exists (fun k => k), dvar.
    split; [rewrite tm_dsubst_id, tm_ren_id; reflexivity |].
    split; [intros i; reflexivity | intros k; apply H]. }
  intros H; destruct b; apply K, H.
Qed.

(** * Relations at environments similar slot by slot *)

Lemma cper_denv b A rho rho2 delta c c' d d' : cereg rho -> cereg rho2 -> denv b rho2 rho ->
  creg c -> creg c' -> creg d -> creg d' -> dsim b d c -> dsim b d' c' ->
  cper A rho delta c c' -> cper A rho2 delta d d'.
Proof.
  intros G G2 S Cc Cc' Cd Cd' E E' (l & R & D & H).
  destruct (teq_sim_lvl _ _ _ _ _ _ _ _ D G G) as (M & X).
  exists l, R; split; [exact (M b _ _ _ _ _ _ G2 G2 (dclo_denv _ _ _ _ _ S) (dclo_denv _ _ _ _ _ S)) |].
  exact (proj1 (csimx_iff _ _ _ _ _ _ X Cc Cc' Cd Cd' E E') H).
Qed.

Lemma cteq_denv b l A rho delta A' rho' delta' rho2 rho2' : cereg rho -> cereg rho' ->
  cereg rho2 -> cereg rho2' -> denv b rho2 rho -> denv b rho2' rho' ->
  cteq l A rho delta A' rho' delta' -> cteq l A rho2 delta A' rho2' delta'.
Proof.
  intros G G' G2 G2' S S' (R & D); exists R.
  exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G') b _ _ _ _ _ _ G2 G2'
    (dclo_denv _ _ _ _ _ S) (dclo_denv _ _ _ _ _ S')).
Qed.

(** * The Kan predicate *)

Theorem ckan_at_denv b l A A' rho rho' delta rho2 rho2' :
  cereg rho -> cereg rho' -> cereg rho2 -> cereg rho2' ->
  denv b rho2 rho -> denv b rho2' rho' ->
  ckan_at l A A' rho rho' delta -> ckan_at l A A' rho2 rho2' delta.
Proof.
  exact (ckan_at_move denv dsim denv_flip denv_shift dsim_eval dsim_shift cper_denv cteq_denv
    b l A A' rho rho' delta rho2 rho2').
Qed.

(** * Along the abstraction of a decoding at equal code closures *)

(** The paths along the line of equal computations are equal. *)
Lemma comp_eq_cvtube c d : comp_eq c d -> comp_eq (cvtube c) (cvtube d).
Proof. intros H m sigma; apply req_path; intros x; apply H. Qed.

Lemma ceenv_abs_env u v P R R1 : ceenv R R1 -> ceenv (abs_env u v P R) (abs_env u v P R1).
Proof.
  intros E; unfold abs_env; apply ceenv_ccons; [apply comp_eq_refl |].
  apply ceenv_ccons; [apply comp_eq_refl |].
  intros j; apply comp_eq_cvtube, (comp_eq_eval _ _ _ _ _ E (seq_refl _)).
Qed.

(** The Kan predicate along the abstraction of a decoding moves along
    equal code environments and pointwise equal stages. *)
Corollary ckan_at_abs_eq l A A' u v R R1 delta delta1 rho' : creg u -> creg v -> cereg R -> cereg R1 ->
  cereg rho' -> ceenv R R1 -> seq delta delta1 ->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta A)) A' (abs_env u v (ty_parts [] (ty_dsubst delta A)) R) rho' dvar ->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A)) A' (abs_env u v (ty_parts [] (ty_dsubst delta1 A)) R1) rho' dvar.
Proof.
  intros Ru Rv G G1 G' E Q K.
  rewrite <- (ty_dsubst_ext A _ _ Q).
  apply (ckan_at_ext _ _ _ _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Ru Rv G) G'
    (cereg_abs_env _ _ _ _ Ru Rv G1) G' (ceenv_abs_env _ _ _ _ _ E) (ceenv_refl _) (seq_refl _) K).
Qed.

(** * Along the abstraction of a decoding at similar code closures *)

(** At each fuel, the decoding of a closure is the decoding of a
    similar one renamed, through which the environments are similar. *)
Lemma cclo_sim_dsubst A rho delta A' rho' delta' : cclo_sim A rho delta A' rho' delta' ->
  forall m, exists xi, ty_dsubst delta A = ty_ren xi (ty_dsubst delta' A') /\
    env_sim xi (cat rho m) (cat rho' m).
Proof.
  intros H m; destruct (H m) as (xi & tau & -> & Q & S); exists xi; split; [| exact S].
  rewrite ty_dsubst_ren, ty_dsubst_comp; f_equal; apply ty_dsubst_ext, Q.
Qed.

(** The abstraction's environments at similar code closures are
    similar slot by slot: their parts are renamed fuel by fuel. *)
Lemma denv_abs_env_sim u v A rho delta A' rho' delta' : cclo_sim A rho delta A' rho' delta' ->
  denv true (abs_env u v (ty_parts [] (ty_dsubst delta A)) rho)
    (abs_env u v (ty_parts [] (ty_dsubst delta' A')) rho').
Proof.
  intros H [| [| j]]; [apply (dsim_refl true) | apply (dsim_refl true) |].
  intros m; apply vsim_tube; revert m; apply csim_eval; intros m.
  destruct (cclo_sim_dsubst _ _ _ _ _ _ H m) as (xi & E & S).
  pose proof (ty_parts_ren [] xi (ty_dsubst delta' A')) as P; cbn [upc] in P.
  exists xi, dvar; rewrite E, P, tm_dsubst_id.
  split; [exact (map_nth (tm_ren xi) _ abort j) |].
  split; [intros i; reflexivity | exact S].
Qed.

(** The Kan predicate along the abstraction of a decoding moves along
    similar code closures, in either direction. *)
Theorem ckan_at_abs_sim l A rho delta A' rho' delta' u v A2 rho2 :
  creg u -> creg v -> cereg rho -> cereg rho' -> cereg rho2 -> cclo_sim A rho delta A' rho' delta' ->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta A)) A2 (abs_env u v (ty_parts [] (ty_dsubst delta A)) rho) rho2 dvar <->
  ckan_at l (ty_abs [] 2 (ty_dsubst delta' A')) A2
    (abs_env u v (ty_parts [] (ty_dsubst delta' A')) rho') rho2 dvar.
Proof.
  intros Ru Rv G G' G2 H.
  assert (T : ty_abs [] 2 (ty_dsubst delta A) = ty_abs [] 2 (ty_dsubst delta' A')).
  { destruct (cclo_sim_dsubst _ _ _ _ _ _ H 0) as (xi & -> & _); apply ty_abs_ren. }
  rewrite T; pose proof (denv_abs_env_sim u v _ _ _ _ _ _ H) as D.
  assert (D2 : forall b, denv b rho2 rho2) by (intros b k; apply dsim_refl).
  pose proof (cereg_abs_env _ _ (ty_parts [] (ty_dsubst delta A)) _ Ru Rv G) as GE.
  pose proof (cereg_abs_env _ _ (ty_parts [] (ty_dsubst delta' A')) _ Ru Rv G') as GE'.
  split; intros K.
  - exact (ckan_at_denv false _ _ _ _ _ _ _ _ GE G2 GE' G2 (denv_flip _ _ _ D) (D2 _) K).
  - exact (ckan_at_denv true _ _ _ _ _ _ _ _ GE' G2 GE G2 D (D2 _) K).
Qed.

(** The same, for the predicate over the derivations of [teq], as the
    clause at the decodings states it. *)
Corollary ckan_rel_abs_sim l A rho delta A' rho' delta' u v A2 rho2 :
  creg u -> creg v -> cereg rho -> cereg rho' -> cereg rho2 -> cclo_sim A rho delta A' rho' delta' ->
  ckan_rel (teq l) (ty_abs [] 2 (ty_dsubst delta A)) A2
    (abs_env u v (ty_parts [] (ty_dsubst delta A)) rho) rho2 dvar <->
  ckan_rel (teq l) (ty_abs [] 2 (ty_dsubst delta' A')) A2
    (abs_env u v (ty_parts [] (ty_dsubst delta' A')) rho') rho2 dvar.
Proof.
  intros Ru Rv G G' G2 H.
  rewrite <- (ckan_rel_iff _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Ru Rv G) G2),
    <- (ckan_rel_iff _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Ru Rv G') G2).
  apply ckan_at_abs_sim; assumption.
Qed.
