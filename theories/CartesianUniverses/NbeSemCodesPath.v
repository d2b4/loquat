(** The codes of paths in C4's completeness model (C4's Norm, part
    (n3d8e5d), docs/plans/c4-norm.md): such a code reads back at a
    universe from the readback of its line's code at the fresh
    dimension and of its endpoints at the line's decoding
    (Evaluation.v's [readback_code]), and codes whose lines are equal
    at a universe, and whose endpoints are equal at the line's
    decodings at [0] and [1], are equal at the universe (Typing.v's
    [E_cpath]; NbeSemJudg.v states the judgments).
    Since part (n3d8g7c5b2b2b) the rules take the codes' Kan clauses
    as hypotheses ([csem_kan], NbeSemJudg.v).

    Source: Written here. C3 (CartesianCircle) has no universes; the
    readback follows NbeRbPath.v's [crbty_path_of], at [readback_code]
    in place of [readback_ty], and the rule follows NbeSemCodesPi.v's
    rules of the codes of [Π] and [Σ], at NbeSemPath.v's
    [csem_ty_lvl_path]. The readback of each side is read at the
    environment shifted by the identity stage, at which the line and the
    endpoints are again related, so no readback is moved across equal
    environments.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianUniverses.NbeSemCodesPi,
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeSemForm,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbePerLaws, CartesianUniverses.NbeAgree,
    CartesianUniverses.NbeSubst, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeSemCodesPi.
From Loquat.CartesianUniverses Require Import NbeSemPath NbeSemForm NbeSemDsubst NbeCperStat NbePerLaws
  NbeAgree NbeSubst.
Import ListNotations.

(** * The readback of codes of paths *)

Lemma eval_cpath n a a0 a1 rho delta :
  eval (S n) (cpath a a0 a1) rho delta = vcode (TPath (TEl a) a0 a1) rho delta.
Proof. reflexivity. Qed.

Lemma rb_cpath n l A a0 a1 rho delta : readback_code (S n) l (TPath A a0 a1) rho delta =
  match readback_code n l A (venv dshift rho) (dscons (dvar 0) (dcomp dshift delta)),
        readback n A rho (dscons d0 delta) (eval n a0 rho delta),
        readback n A rho (dscons d1 delta) (eval n a1 rho delta) with
  | Some a, Some t0, Some t1 => Some (cpath a t0 t1)
  | _, _, _ => None
  end.
Proof. reflexivity. Qed.

(** A code of paths reads back at a universe from its line's readback
    under the fresh dimension and its endpoints' at the line's decoding,
    at the environment shifted by the identity stage, which the code's
    decoding holds. *)
Lemma urb_cpath_of j a a0 a1 rho delta ta t0 t1 : cereg rho ->
  urb j (ceval a (cenv_shift dshift (cenv_shift dvar rho)) (dscons (dvar 0) (dcomp dshift (dcomp dvar delta))))
    ta ->
  crb (TEl a) (cenv_shift dvar rho) (dscons d0 (dcomp dvar delta)) (ceval a0 (cenv_shift dvar rho) (dcomp dvar delta))
    t0 ->
  crb (TEl a) (cenv_shift dvar rho) (dscons d1 (dcomp dvar delta)) (ceval a1 (cenv_shift dvar rho) (dcomp dvar delta))
    t1 ->
  urb j (ceval (cpath a a0 a1) rho delta) (cpath ta t0 t1).
Proof.
  intros G (ma & Ha) (k0 & E0) (k1 & E1); exists (S (S (S (Nat.max ma (Nat.max k0 k1))))).
  set (n := Nat.max ma (Nat.max k0 k1)).
  change (readback (S (S (S n))) (TU j) (fun _ => vbot) dvar
            (vcode (TPath (TEl a) a0 a1) (cat rho (S (S (S n)))) delta) = Some (cpath ta t0 t1)).
  cbn [readback]; unfold vcode; rewrite rb_cpath; cbn [readback_code].
  set (r := venv dvar (cat rho (S (S (S n))))).
  assert (Hr : forall m, m <= n -> env_le (venv dvar (cat rho m)) r)
    by (intros m Hm; apply env_le_venv; intros i; apply (cereg_mono _ G); lia).
  rewrite (readback_univ_any _ _ _ _ (fun _ => vbot) dvar).
  rewrite (readback_le ma n (TU j) _ _ _ _ _
             (eval n a (venv dshift r) (dscons (dvar 0) (dcomp dshift (dcomp dvar delta)))) _ ltac:(lia)
             (env_le_refl _) (seq_refl _)
             (fun s => eval_le ma n a _ _ _ s ltac:(lia) (env_le_venv _ _ _ (Hr ma ltac:(lia)))) Ha).
  rewrite (readback_le k0 (S n) (TEl a) _ _ _ _ _ (eval (S n) a0 r (dcomp dvar delta)) _ ltac:(lia)
             (Hr k0 ltac:(lia)) (seq_refl _) (fun s => eval_le k0 (S n) a0 _ _ _ s ltac:(lia) (Hr k0 ltac:(lia))) E0).
  rewrite (readback_le k1 (S n) (TEl a) _ _ _ _ _ (eval (S n) a1 r (dcomp dvar delta)) _ ltac:(lia)
             (Hr k1 ltac:(lia)) (seq_refl _) (fun s => eval_le k1 (S n) a1 _ _ _ s ltac:(lia) (Hr k1 ltac:(lia))) E1).
  reflexivity.
Qed.

(** * Readback at every stage and renaming *)

(** Terms that read back alike at a universe under every pair of
    related substitutions read back alike at every stage and renaming. *)
Lemma csem_urb_rel phi Gamma l t t' : csem_ctx phi Gamma ->
  (forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
     csub_per Gamma delta tau rho tau' rho' -> exists u,
     urb l (ceval (tm_subst tau t) rho delta) u /\ urb l (ceval (tm_subst tau' t') rho' delta) u) ->
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' ->
    urb_rel l (ceval (tm_subst tau t) rho delta) (ceval (tm_subst tau' t') rho' delta).
Proof.
  intros HG H delta tau rho tau' rho' Hs G G' E xi sigma.
  destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G1 & G1' & E1).
  destruct (H _ _ _ _ _ Hs' G1 G1' E1) as (u & U & U'); exists u; split.
  - eapply urb_eq; [apply (cmono_at xi sigma), creg_eval, G | apply comp_eq_sym, comp_eq_eval_kripke, G | exact U].
  - eapply urb_eq; [apply (cmono_at xi sigma), creg_eval, G' | apply comp_eq_sym, comp_eq_eval_kripke, G' | exact U'].
Qed.

(** Codes of paths whose lines are equal at a universe and whose
    endpoints are equal at the lines' decodings read back alike. *)
Lemma urb_cpath phi Gamma l a a' a0 a0' a1 a1' :
  csem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) a a' (TU l) ->
  csem_tm_eq phi Gamma a0 a0' (TEl (tm_dsubst1 d0 a)) ->
  csem_tm_eq phi Gamma a1 a1' (TEl (tm_dsubst1 d1 a)) ->
  forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' -> exists u,
    urb l (ceval (tm_subst tau (cpath a a0 a1)) rho delta) u /\
    urb l (ceval (tm_subst tau' (cpath a' a0' a1')) rho' delta) u.
Proof.
  intros (_ & Ha) Ha0 Ha1 delta tau rho tau' rho' Hs G G' E; pose proof (proj1 (proj1 Ha0)) as HG.
  pose proof (Instances.sat_comp _ dvar _ Hs) as Hs1.
  pose proof (cereg_shift dvar _ G) as G1; pose proof (cereg_shift dvar _ G') as G1'.
  pose proof (csem_shift _ _ _ _ _ _ _ dvar HG Hs G G' E) as E1.
  (* the line, at the fresh dimension *)
  pose proof (cereg_shift dshift _ G1) as G2; pose proof (cereg_shift dshift _ G1') as G2'.
  pose proof (csub_per_dlift _ _ _ _ _ _ (dvar 0) G2 G2' (csem_shift _ _ _ _ _ _ _ dshift HG Hs1 G1 G1' E1)) as E2.
  pose proof (Ha _ _ _ _ _ (Instances.sat_shift _ (dvar 0) _ (Instances.sat_comp _ dshift _ Hs1)) G2 G2' E2) as U.
  apply cper_univ_iff in U; destruct U as ((C & C' & _) & U & _).
  destruct (urb_rel_id _ _ _ C C' U) as (ta & Ta & Ta').
  (* the endpoints, at the line's decoding *)
  assert (P : forall r b b', csem_tm_eq phi Gamma b b' (ty_dsubst1 r (TEl a)) -> exists t,
            crb (TEl (tm_subst (dlift tau) a)) (cenv_shift dvar rho)
              (dscons (dsubst (dcomp dvar delta) r) (dcomp dvar delta))
              (ceval (tm_subst tau b) (cenv_shift dvar rho) (dcomp dvar delta)) t /\
            crb (TEl (tm_subst (dlift tau') a')) (cenv_shift dvar rho')
              (dscons (dsubst (dcomp dvar delta) r) (dcomp dvar delta))
              (ceval (tm_subst tau' b') (cenv_shift dvar rho') (dcomp dvar delta)) t).
  { intros r b b' Hb.
    pose proof (cper_dsubst1_line r _ _ (TEl a) _ _ _ _ _ _ _ Hb Hs1 G1 G1' E1) as Pb.
    pose proof (Ha _ _ _ _ _ (Instances.sat_shift _ (dsubst (dcomp dvar delta) r) _ Hs1) G1 G1'
                  (csub_per_dlift _ _ _ _ _ _ _ G1 G1' E1)) as V.
    apply cper_univ_iff in V.
    exact (cper_crb _ _ _ _ _ _ _ _ _ G1 G1' (teq_decode_urel _ _ _ _ _ _ _ G1 G1' V) Pb). }
  destruct (P d0 a0 a0' Ha0) as (t0 & B0 & B0'); destruct (P d1 a1 a1' Ha1) as (t1 & B1 & B1').
  exists (cpath ta t0 t1); split; cbn [tm_subst]; apply urb_cpath_of; assumption.
Qed.

(** * The rule *)

Lemma csem_cpath phi Gamma l a a' a0 a0' a1 a1' :
  csem_tm_eq (cshift_ctx phi) (dshift_ctx Gamma) a a' (TU l) ->
  csem_tm_eq phi Gamma a0 a0' (TEl (tm_dsubst1 d0 a)) ->
  csem_tm_eq phi Gamma a1 a1' (TEl (tm_dsubst1 d1 a)) ->
  csem_kan phi Gamma l (cpath a a0 a1) -> csem_kan phi Gamma l (cpath a' a0' a1') ->
  csem_tm_eq phi Gamma (cpath a a0 a1) (cpath a' a0' a1') (TU l).
Proof.
  intros Ha Ha0 Ha1 K K'; pose proof (proj1 (proj1 Ha0)) as HG.
  apply (csem_code_lvl _ _ _ _ _ (TPath (TEl a) a0 a1) (TPath (TEl a') a0' a1') HG);
    [intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity | | | exact K | exact K'].
  - exact (csem_ty_lvl_path _ _ _ _ _ _ _ _ _ (csem_el_lvl _ _ _ _ _ Ha) Ha0 Ha1).
  - exact (csem_urb_rel _ _ _ _ _ HG (urb_cpath _ _ _ _ _ _ _ _ _ Ha Ha0 Ha1)).
Qed.

(** * Examples *)

(** In the empty context, the code of the type of paths in [bool] from
    [true] to [true] has the type [TU 0], given the Kan clauses of the
    codes. *)
Example csem_cpath_bool : csem_kan [] [] 0 (cbool 0) -> csem_kan [] [] 0 (cpath (cbool 0) ttrue ttrue) ->
  csem_has_ty [] [] (cpath (cbool 0) ttrue ttrue) (TU 0).
Proof.
  intros K0 K; assert (Ht : csem_has_ty [] [] ttrue (TEl (cbool 0))).
  { apply (csem_tm_conv _ _ _ _ TBool); [apply csem_true; exact I |].
    apply csem_ty_sym, csem_el_bool; exact I. }
  apply csem_cpath; [apply csem_cbool; [exact I | exact K0] | exact Ht | exact Ht | exact K | exact K].
Qed.
