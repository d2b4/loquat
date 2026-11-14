(** The semantic rules of C5's completeness model for the codes of
    identity types: codes whose underlying codes are equal at a
    universe, and whose ends are equal at the underlying code's
    decoding, are equal there (Typing.v's [E_cid]), a code of an
    identity type decodes to the identity type of its underlying
    code's decoding ([TE_El_id]), and its lift is the code of the
    identity type of the underlying code's lift, at the same ends
    ([E_lift_id]). A code of an identity type reads back at a universe
    from its underlying code's readback and its ends' at the code's
    decoding, under no binder (Evaluation.v's [readback_code]). The
    rules take the codes' Kan clauses as hypotheses ([csem_kan],
    NbeSemJudg.v). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemCodesPath.v for the
    codes of path types, whose ends read back alike, and
    NbeSemCodesSum.v for codes read under no binder. C4 has no identity
    types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianTarget Require Import NbeSemId NbeSemLiftCodes NbeCperStat NbeAgree.
From Loquat.CartesianTarget Require Export NbeSemCodesPath.
Import ListNotations.

(** * Readback at a universe *)

Lemma eval_cid n a a0 a1 rho delta : eval (S n) (cid a a0 a1) rho delta = vcode (TId (TEl a) a0 a1) rho delta.
Proof. reflexivity. Qed.

Lemma rb_cid n l A a0 a1 rho delta : readback_code (S n) l (TId A a0 a1) rho delta =
  match readback_code n l A rho delta,
        readback n A rho delta (eval n a0 rho delta),
        readback n A rho delta (eval n a1 rho delta) with
  | Some a, Some t0, Some t1 => Some (cid a t0 t1)
  | _, _, _ => None
  end.
Proof. reflexivity. Qed.

(** The readback, from the underlying code's and the ends' at the
    environment shifted by the identity stage, which the code's
    decoding holds. *)
Lemma urb_cid_of j a a0 a1 rho delta ta t0 t1 : cereg rho ->
  urb j (ceval a (cenv_shift dvar rho) (dcomp dvar delta)) ta ->
  crb (TEl a) (cenv_shift dvar rho) (dcomp dvar delta) (ceval a0 (cenv_shift dvar rho) (dcomp dvar delta)) t0 ->
  crb (TEl a) (cenv_shift dvar rho) (dcomp dvar delta) (ceval a1 (cenv_shift dvar rho) (dcomp dvar delta)) t1 ->
  urb j (ceval (cid a a0 a1) rho delta) (cid ta t0 t1).
Proof.
  intros G (ma & Ha) (k0 & E0) (k1 & E1); exists (S (S (S (Nat.max ma (Nat.max k0 k1))))).
  set (n := Nat.max ma (Nat.max k0 k1)).
  cbn [readback]; unfold ceval at 1; rewrite eval_cid; unfold vcode; rewrite rb_cid; cbn [readback_code].
  set (r := venv dvar (cat rho (S (S (S n))))).
  assert (Hr : forall m, m <= S n -> env_le (venv dvar (cat rho m)) r)
    by (intros m Hm; apply env_le_venv; intros i; apply (cereg_mono _ G); lia).
  rewrite (readback_univ_any _ _ _ _ (fun _ => vbot) dvar).
  rewrite (readback_le ma n (TU j) _ _ _ _ _ (eval n a r (dcomp dvar delta)) _ ltac:(lia)
             (env_le_refl _) (seq_refl _) (fun s => eval_le ma n a _ _ _ s ltac:(lia) (Hr ma ltac:(lia))) Ha).
  rewrite (readback_le k0 (S n) (TEl a) _ _ _ _ _ (eval (S n) a0 r (dcomp dvar delta)) _ ltac:(lia)
             (Hr k0 ltac:(lia)) (seq_refl _) (fun s => eval_le k0 (S n) a0 _ _ _ s ltac:(lia) (Hr k0 ltac:(lia))) E0).
  rewrite (readback_le k1 (S n) (TEl a) _ _ _ _ _ (eval (S n) a1 r (dcomp dvar delta)) _ ltac:(lia)
             (Hr k1 ltac:(lia)) (seq_refl _) (fun s => eval_le k1 (S n) a1 _ _ _ s ltac:(lia) (Hr k1 ltac:(lia))) E1).
  reflexivity.
Qed.

(** Codes of identity types whose underlying codes are equal at a
    universe and whose ends are equal at the underlying code's decoding
    read back alike. *)
Lemma urb_cid phi Gamma l a a' a0 a0' a1 a1' :
  csem_tm_eq phi Gamma a a' (TU l) -> csem_tm_eq phi Gamma a0 a0' (TEl a) -> csem_tm_eq phi Gamma a1 a1' (TEl a) ->
  forall delta tau rho tau' rho', csat delta phi -> cereg rho -> cereg rho' ->
    csub_per Gamma delta tau rho tau' rho' -> exists u,
    urb l (ceval (tm_subst tau (cid a a0 a1)) rho delta) u /\
    urb l (ceval (tm_subst tau' (cid a' a0' a1')) rho' delta) u.
Proof.
  intros Ha Ha0 Ha1 delta tau rho tau' rho' Hs G G' E; pose proof (proj1 (proj1 Ha)) as HG.
  pose proof (csat_comp _ dvar _ Hs) as Hs1.
  pose proof (cereg_shift dvar _ G) as G1; pose proof (cereg_shift dvar _ G') as G1'.
  pose proof (csem_shift _ _ _ _ _ _ _ dvar HG Hs G G' E) as E1.
  pose proof (proj2 Ha _ _ _ _ _ Hs1 G1 G1' E1) as U.
  apply cper_univ_iff in U; destruct U as ((C & C' & _) & U & _).
  destruct (urb_rel_id _ _ _ C C' U) as (ta & Ta & Ta').
  pose proof (csem_el_lvl _ _ _ _ _ Ha _ _ _ _ _ Hs1 G1 G1' E1) as D.
  destruct (cper_crb _ _ _ _ _ _ _ _ _ G1 G1' D (proj2 Ha0 _ _ _ _ _ Hs1 G1 G1' E1)) as (t0 & B0 & B0').
  destruct (cper_crb _ _ _ _ _ _ _ _ _ G1 G1' D (proj2 Ha1 _ _ _ _ _ Hs1 G1 G1' E1)) as (t1 & B1 & B1').
  exists (cid ta t0 t1); split; cbn [tm_subst]; apply urb_cid_of; assumption.
Qed.

(** * The rules *)

Lemma csem_cid phi Gamma l a a' a0 a0' a1 a1' : csem_tm_eq phi Gamma a a' (TU l) ->
  csem_tm_eq phi Gamma a0 a0' (TEl a) -> csem_tm_eq phi Gamma a1 a1' (TEl a) ->
  csem_kan phi Gamma l (cid a a0 a1) -> csem_kan phi Gamma l (cid a' a0' a1') ->
  csem_tm_eq phi Gamma (cid a a0 a1) (cid a' a0' a1') (TU l).
Proof.
  intros Ha Ha0 Ha1 K K'; pose proof (proj1 (proj1 Ha)) as HG.
  apply (csem_code_lvl _ _ _ _ _ (TId (TEl a) a0 a1) (TId (TEl a') a0' a1') HG);
    [intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity | | | exact K | exact K'].
  - exact (csem_ty_lvl_id _ _ _ _ _ _ _ _ _ HG (csem_el_lvl _ _ _ _ _ Ha) Ha0 Ha1).
  - exact (csem_urb_rel _ _ _ _ _ HG (urb_cid _ _ _ _ _ _ _ _ _ Ha Ha0 Ha1)).
Qed.

Corollary csem_el_id phi Gamma a a0 a1 l : csem_has_ty phi Gamma (cid a a0 a1) (TU l) ->
  csem_ty_eq phi Gamma (TEl (cid a a0 a1)) (TId (TEl a) a0 a1).
Proof. intros H; apply (csem_el_code _ _ _ _ l H); intros tau n rho delta; reflexivity. Qed.

Lemma csem_lift_id phi Gamma l a a0 a1 : csem_has_ty phi Gamma a (TU l) ->
  csem_has_ty phi Gamma a0 (TEl a) -> csem_has_ty phi Gamma a1 (TEl a) ->
  csem_kan phi Gamma l (cid a a0 a1) -> csem_kan phi Gamma (S l) (clift (cid a a0 a1)) ->
  csem_tm_eq phi Gamma (clift (cid a a0 a1)) (cid (clift a) a0 a1) (TU (S l)).
Proof.
  intros Ha Ha0 Ha1 K K'; apply (csem_clift_ccon _ _ _ _ (TId (TEl a) a0 a1));
    [apply csem_cid; assumption | intros tau n rho delta; reflexivity | intros tau n rho delta; reflexivity
    | assumption].
Qed.

(** * Examples *)

(** In the empty context, the code of the identity type of [bool] from
    [true] to [true] has the type [TU 0], given the Kan clauses of the
    codes, and so its decoding is that identity type. *)
Example csem_cid_bool : csem_kan [] [] 0 (cbool 0) -> csem_kan [] [] 0 (cid (cbool 0) ttrue ttrue) ->
  csem_ty_eq [] [] (TEl (cid (cbool 0) ttrue ttrue)) (TId (TEl (cbool 0)) ttrue ttrue).
Proof.
  intros K0 K; assert (Ht : csem_has_ty [] [] ttrue (TEl (cbool 0))).
  { apply (csem_tm_conv _ _ _ _ TBool); [apply csem_true; exact I |].
    apply csem_ty_sym, csem_el_bool; exact I. }
  apply (csem_el_id _ _ _ _ _ 0); apply csem_cid; [apply csem_cbool; [exact I | exact K0] | exact Ht | exact Ht
    | exact K | exact K].
Qed.
