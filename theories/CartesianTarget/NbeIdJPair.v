(** The identity types' eliminator at a pair in C5's completeness
    model: [vidJ] at a scrutinee reading a pair [(α, p)] evaluates
    [idJ_pair] weakened under the pair's path ([idJ_under]) at the
    environment consing the path, at the scrutinee's stage moved into
    the terms; so from a fuel at which the scrutinee reads a pair at the
    stage [σ], [idJ] reads there, up to the fuel, [idJ_under] at the
    environment consing the scrutinee's path shifted to [σ]
    ([rcof_idJ_pair]). At a constant pair, the path read is cofinal with
    the evaluated path. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemSumrecInj.v
    ([rcof_sumrec_inj]), whose branch binds the payload where
    [idJ_pair] binds the path. C4 has no [idJ].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Import KanEquations NbeNeIdJ NbeComId.

(** * [idJ_pair] under the pair's path *)

(** [idJ_pair] at the variable [0], the pair's path, with its type,
    motive and base weakened past it: what [vidJ] evaluates at a pair. *)
Definition idJ_under (A C : ty) (c : tm) (a : cof) : tm :=
  idJ_pair (ty_ren S A) (ty_ren (up_ren S) C) (tm_ren S c) a (var 0).

Lemma vidJ_pair n A C c rho delta x cf w : x dvar = RIdPair cf w ->
  vidJ (S n) A C c rho delta x
  = eval n (idJ_under (ty_dsubst delta A) (ty_dsubst delta C) (tm_dsubst delta c) cf)
      (econs (vidpath x) rho) dvar dvar.
Proof. intros H; simpl; rewrite H; reflexivity. Qed.

(** A reading above a pair is a pair with the same cofibration. *)
Lemma ridpair_le cf w b : rle (RIdPair cf w) b -> exists w', b = RIdPair cf w'.
Proof. destruct b; try contradiction; intros (<- & _); eexists; reflexivity. Qed.

(** * At a scrutinee reading a pair *)

Lemma rcof_idJ_pair A C c u rho delta sigma cf : cereg rho ->
  (exists m0, forall m, m0 <= m -> exists w, ceval u rho delta m (dcomp dvar sigma) = RIdPair cf w) ->
  rcof (fun m => ceval (idJ A C c u) rho delta m sigma)
    (fun m => ceval (idJ_under (ty_dsubst (dcomp sigma delta) A) (ty_dsubst (dcomp sigma delta) C)
                       (tm_dsubst (dcomp sigma delta) c) cf)
       (ccons (cidpath (comp_shift sigma (ceval u rho delta))) (cenv_shift sigma rho)) dvar m dvar).
Proof.
  intros G (m0 & Hb); pose proof (cereg_mono _ G) as Mr.
  set (T := idJ_under _ _ _ cf).
  assert (E : forall n, m0 <= S n -> ceval (idJ A C c u) rho delta (S (S n)) sigma
    = eval n T (econs (vidpath (vshift sigma (eval (S n) u (cat rho (S (S n))) delta)))
                 (venv sigma (cat rho (S (S n))))) dvar dvar).
  { intros n Hn; unfold ceval; rewrite eval_idJ; destruct (Hb (S n) Hn) as (w & Hw).
    assert (L : rle (eval (S n) u (cat rho (S n)) delta (dcomp dvar sigma))
                  (eval (S n) u (cat rho (S (S n))) delta (dcomp dvar sigma)))
      by (apply eval_le; [lia | apply cat_le; [exact G | lia]]).
    unfold ceval in Hw; rewrite Hw in L; destruct (ridpair_le _ _ _ L) as (w' & Hw').
    exact (vidJ_pair _ _ _ _ _ _ _ cf w' Hw'). }
  split; intros m; exists (S (S (Nat.max m m0))).
  - eapply rle_trans; [apply (cmono_eval _ _ _ Mr m (S (S (Nat.max m m0)))); lia |].
    rewrite E by lia; unfold ceval; apply eval_le; [lia |].
    intros [| k] s; [| apply rle_refl].
    apply vle_vidpath; intros s'; apply eval_le; [lia | apply env_le_refl].
  - rewrite E by lia; unfold ceval; apply eval_le; [lia |].
    intros [| k] s.
    + apply vle_vidpath; intros s'; apply eval_le; [lia | apply cat_le; [exact G | lia]].
    + exact (cat_le rho m (S (S (Nat.max m m0))) G ltac:(lia) k (dcomp s sigma)).
Qed.

(** * At a constant pair *)

Lemma idpair_reads a p rho delta sigma :
  exists m0, forall m, m0 <= m -> exists w,
    ceval (idpair a p) rho delta m (dcomp dvar sigma) = RIdPair (csubst (dcomp (dcomp dvar sigma) delta) a) w.
Proof. exists 1; intros [| m] Hm; [lia | eexists; reflexivity]. Qed.

(** The path read off a constant pair is the evaluated path. *)
Lemma ccof_cidpath_idpair a p rho delta : cereg rho ->
  ccof (cidpath (ceval (idpair a p) rho delta)) (ceval p rho delta).
Proof.
  intros G; split; intros m.
  - exists m; destruct m as [| n]; intros s; [exact I |].
    apply eval_le; [lia | apply env_le_refl].
  - exists (S m); intros s; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.
