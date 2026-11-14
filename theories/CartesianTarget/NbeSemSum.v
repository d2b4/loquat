(** The semantic rules of C5's completeness model for sums: formation
    and congruence, and the injections [inl] and [inr] with their
    congruences (NbeSemJudg.v states the judgments). An injection's
    value is cofinal with the injection of its payload's value, reading
    by reading ([cinjl], [cinjr]), which the relation at a sum relates
    by its clause at injections. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's rules for [Σ] types and for
    [bool] (NbeSemForm.v). C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianTarget Require Import NbeKanSumLaws NbePerLeft.
From Loquat.CartesianTarget Require Export NbeSemForm.
Import ListNotations.

(** * Formation *)

Lemma csem_ty_lvl_sum phi Gamma A A' B B' lA lB : csem_ctx phi Gamma ->
  csem_ty_lvl phi Gamma lA A A' -> csem_ty_lvl phi Gamma lB B B' ->
  csem_ty_lvl phi Gamma (max lA lB) (TSum A B) (TSum A' B').
Proof.
  intros HG HA HB delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  assert (DA : forall xi sigma, teq (max lA lB) (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
      (ty_subst tau' A') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)
      (cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))).
  { intros xi sigma; destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G1 & G1' & E1).
    exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) G1 G1' (HA _ _ _ _ _ Hs' G1 G1' E1)). }
  assert (DB : forall xi sigma, teq (max lA lB) (ty_subst tau B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)
      (ty_subst tau' B') (cenv_ren xi (cenv_shift sigma rho')) (dcomp sigma delta)
      (cper (ty_subst tau B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))).
  { intros xi sigma; destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G1 & G1' & E1).
    exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) G1 G1' (HB _ _ _ _ _ Hs' G1 G1' E1)). }
  eexists; eapply teq_sum with
    (RA := fun xi sigma => cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
    (RB := fun xi sigma => cper (ty_subst tau B) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta)).
  - exact DA.
  - exact DB.
  - apply releq_refl.
  - intros xi sigma e' He; exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G))
      (cereg_ren _ _ (cereg_shift _ _ G')) He (DA xi sigma)).
  - intros xi sigma e' He; exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ G))
      (cereg_ren _ _ (cereg_shift _ _ G')) He (DB xi sigma)).
Qed.

Corollary csem_ty_sum phi Gamma A A' B B' :
  csem_ty_eq phi Gamma A A' -> csem_ty_eq phi Gamma B B' ->
  csem_ty_eq phi Gamma (TSum A B) (TSum A' B').
Proof.
  intros (HG & lA & HA) (_ & lB & HB); split; [exact HG |].
  exists (max lA lB); exact (csem_ty_lvl_sum _ _ _ _ _ _ _ _ HG HA HB).
Qed.

(** * Injections *)

Definition cinjl (c : comp) : comp := fun m sigma => RInl (c m sigma).
Definition cinjr (c : comp) : comp := fun m sigma => RInr (c m sigma).

Lemma creg_inj b c : creg c -> creg (if b : bool then cinjl c else cinjr c).
Proof. intros (M & V); destruct b; split; intros m; [exact (M m) | exact (V m) | exact (M m) | exact (V m)]. Qed.

Lemma cper_sum_inl l A B rho delta R a a' : cereg rho ->
  teq l (TSum A B) rho delta (TSum A B) rho delta R -> cper A rho delta a a' ->
  cper (TSum A B) rho delta (cinjl a) (cinjl a').
Proof.
  intros G D P; destruct (cper_reg _ _ _ _ _ P) as (Ra & Ra').
  apply (cper_sum_iff _ _ _ _ _ _ _ _ G D).
  destruct (teq_sum_inv _ _ _ _ _ _ _ _ _ _ _ D) as (RA & RB & DA & DB & _).
  split; [apply (creg_inj true), Ra | split; [apply (creg_inj true), Ra' | split]].
  - intros xi sigma.
    assert (S : forall x, cstab (cren xi (comp_shift sigma (cinjl x)))).
    { intros x s; split; [| split].
      - intros _; exists 0; reflexivity.
      - intros (m & H); discriminate H.
      - intros cf (m & p & H); discriminate H. }
    split; [apply S | split; [apply S |]]; left.
    split; [exists 0; reflexivity | split; [exists 0; reflexivity |]].
    exact (cper_kripke _ _ _ _ _ _ _ _ _ _ _ G (cereg_ren _ _ (cereg_shift _ _ G)) (ex_intro _ _ (DA xi sigma)) P).
  - intros d xi sigma tau m A2 B2 rho2 delta2 e [-> | ->] H; discriminate H.
Qed.

Lemma ccof_eval_inl t rho delta : cereg rho ->
  ccof (ceval (tinl t) rho delta) (cinjl (ceval t rho delta)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    exact (eval_le k (S k) t (cat rho (S k)) (cat rho (S k)) delta sigma (le_S _ _ (le_n _)) (env_le_refl _)).
  - exists (S m); intros sigma.
    exact (eval_le m m t (cat rho m) (cat rho (S m)) delta sigma (le_n _) (cat_le _ _ _ G (le_S _ _ (le_n _)))).
Qed.

Lemma csem_inl phi Gamma A B t t' : csem_wf_ty phi Gamma B -> csem_tm_eq phi Gamma t t' A ->
  csem_tm_eq phi Gamma (tinl t) (tinl t') (TSum A B).
Proof.
  intros HB (HA & Ht).
  assert (HS : csem_wf_ty phi Gamma (TSum A B)) by exact (csem_ty_sum _ _ _ _ _ _ HA HB).
  split; [exact HS |]; intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 HS) Hs) G G' E) as El.
  destruct (proj2 HS) as (l & H); destruct (H _ _ _ _ _ Hs G G El) as (R & D).
  refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
            (ccof_sym _ _ (ccof_eval_inl _ _ _ G)) (ccof_sym _ _ (ccof_eval_inl _ _ _ G')) _).
  exact (cper_sum_inl _ _ _ _ _ _ _ _ G D (Ht _ _ _ _ _ Hs G G' E)).
Qed.

Lemma cper_sum_inr l A B rho delta R b b' : cereg rho ->
  teq l (TSum A B) rho delta (TSum A B) rho delta R -> cper B rho delta b b' ->
  cper (TSum A B) rho delta (cinjr b) (cinjr b').
Proof.
  intros G D P; destruct (cper_reg _ _ _ _ _ P) as (Rb & Rb').
  apply (cper_sum_iff _ _ _ _ _ _ _ _ G D).
  destruct (teq_sum_inv _ _ _ _ _ _ _ _ _ _ _ D) as (RA & RB & DA & DB & _).
  split; [apply (creg_inj false), Rb | split; [apply (creg_inj false), Rb' | split]].
  - intros xi sigma.
    assert (S : forall x, cstab (cren xi (comp_shift sigma (cinjr x)))).
    { intros x s; split; [| split].
      - intros (m & H); discriminate H.
      - intros _; exists 0; reflexivity.
      - intros cf (m & p & H); discriminate H. }
    split; [apply S | split; [apply S |]]; right; left.
    split; [exists 0; reflexivity | split; [exists 0; reflexivity |]].
    exact (cper_kripke _ _ _ _ _ _ _ _ _ _ _ G (cereg_ren _ _ (cereg_shift _ _ G)) (ex_intro _ _ (DB xi sigma)) P).
  - intros d xi sigma tau m A2 B2 rho2 delta2 e [-> | ->] H; discriminate H.
Qed.

Lemma ccof_eval_inr t rho delta : cereg rho ->
  ccof (ceval (tinr t) rho delta) (cinjr (ceval t rho delta)).
Proof.
  intros G; split; intros m.
  - exists m; intros sigma; destruct m as [| k]; [exact I |].
    exact (eval_le k (S k) t (cat rho (S k)) (cat rho (S k)) delta sigma (le_S _ _ (le_n _)) (env_le_refl _)).
  - exists (S m); intros sigma.
    exact (eval_le m m t (cat rho m) (cat rho (S m)) delta sigma (le_n _) (cat_le _ _ _ G (le_S _ _ (le_n _)))).
Qed.

Lemma csem_inr phi Gamma A B t t' : csem_wf_ty phi Gamma A -> csem_tm_eq phi Gamma t t' B ->
  csem_tm_eq phi Gamma (tinr t) (tinr t') (TSum A B).
Proof.
  intros HA (HB & Ht).
  assert (HS : csem_wf_ty phi Gamma (TSum A B)) by exact (csem_ty_sum _ _ _ _ _ _ HA HB).
  split; [exact HS |]; intros delta tau rho tau' rho' Hs G G' E; cbn [tm_subst ty_subst].
  pose proof (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ (proj1 HS) Hs) G G' E) as El.
  destruct (proj2 HS) as (l & H); destruct (H _ _ _ _ _ Hs G G El) as (R & D).
  refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G')
            (ccof_sym _ _ (ccof_eval_inr _ _ _ G)) (ccof_sym _ _ (ccof_eval_inr _ _ _ G')) _).
  exact (cper_sum_inr _ _ _ _ _ _ _ _ G D (Ht _ _ _ _ _ Hs G G' E)).
Qed.

(** * Examples *)

(** At the empty context, [inl true] is an element of [bool + bool]. *)
Example csem_inl_true : csem_has_ty [] [] (tinl ttrue) (TSum TBool TBool).
Proof. apply csem_inl; [apply csem_bool, csem_ctx_nil | apply csem_true, csem_ctx_nil]. Qed.
