(** C3's gluing relation (Gluing.v) and glued types (GluingTypes.v)
    pass down SubstOrder.v's order up to a substitution of terms: a
    regular reading below, at each grade from some fuel on, a reading
    glued at that grade is glued; a type substituted by [sg] is glued
    under an environment when, at each grade from some fuel on, it is
    glued under an environment above [sg]'s values. So a type
    substituted by a single term is glued under an environment where it
    is glued under the environment extended by the term's value at
    every fuel. Part (d6d4b3b3) of C3's Dec (docs/plans/c3-dec.md),
    toward the motive of [s1ind] at the filler's term, glued where the
    motive at the filler's value is.

    Source: Written here, following C3's GluingSim.v, whose
    invariance of gluing under similarity it restates for the order up
    to a substitution, one way, with a family of glued readings in
    place of one: a closure applied at the fuel [n] is below the
    family's closure applied at [n] only at grades from [n] on
    (EvalSubstOrder.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.EvalSubstOrder, CartesianCircle.GluingTypes,
    CartesianCircle.EvalStageExt, CartesianCircle.Fuel, CartesianCircle.SubstLaws,
    CartesianCircle.SyntaxLaws, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export EvalSubstOrder GluingTypes.
From Loquat.CartesianCircle Require Import EvalStageExt Fuel SubstLaws SyntaxLaws.
Import ListNotations.

(** * The circle *)

Lemma rnormal_sub g a b : rsub g a b -> rnormal b -> rnormal a.
Proof. destruct a, b; cbn; easy. Qed.

(** The clause at the circle passes down the order at one grade, by
    induction on it. *)
Lemma gs1_sub g Delta u b : gs1 Delta u b -> forall a, rsub g a b -> gs1 Delta u a.
Proof.
  induction 1 as [Delta u Hu | Delta u t Ht Hu | Delta u r r' c t w t' b' Hc Hu _ IHt _ IHw];
    intros a Hab.
  - destruct a; cbn in Hab; try contradiction; exact (gs1_bot _ _ Hu).
  - destruct a; cbn in Hab; try contradiction;
      [subst; exact (gs1_nf _ _ _ Ht Hu) | exact (gs1_bot _ _ (nf_of_typed _ _ _ _ Hu))].
  - destruct a as [| | | | | | r0 r0' c0 t1 w1 |]; cbn in Hab; try contradiction;
      [| exact (gs1_bot _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ Hu)))].
    destruct Hab as (-> & -> & -> & Ht1 & Hw1).
    apply (gs1_hcom _ _ _ _ _ _ _ t' b' Hc Hu).
    + intros sigma Hs; exact (IHt sigma Hs _ (Ht1 sigma)).
    + intros sigma; exact (IHw sigma _ (Hw1 sigma)).
Qed.

(** * Readings *)

(** [a] is below a family of glued readings: at each grade [m] from
    [M] on, below one glued at [s]. *)
Definition rbelow (s : shape) (Delta : list ty) (T : ty) (u : tm) (a : rd) : Prop :=
  exists M, forall m, M <= m -> exists b, rsub m a b /\ rglued s Delta T u b.

Theorem rglued_sub s : forall Delta T u a, rrel a a -> rbelow s Delta T u a -> rglued s Delta T u a.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c s1 IH1 s2 IH2 |];
    intros Delta T u a Ra (M & HM);
    destruct (HM M (le_n M)) as (b0 & Hab0 & Hb0);
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | d T1 f B |]; cbn [rglued] in Hb0 |- *;
    try (exfalso; exact (proj2 Hb0)); (split; [exact (proj1 Hb0) |]).
  - destruct Hb0 as (_ & Hn & Hnf); split; [exact (rnormal_sub _ _ _ Hab0 Hn) |].
    intros t Et; apply Hnf, (rnfo_sub _ _ _ _ Hab0 Et).
  - intros xi D' Hxi HD b x Rx Hx n; apply IH2.
    + exact (proj1 (proj2 (proj2 (eval_vrel n))) _ _ _ _ (rrel_ren _ _ _ Ra) Rx).
    + exists (M + n); intros m Hm; destruct (HM m ltac:(lia)) as (b1 & Hab1 & Hb1).
      exists (vapp n (rd_ren xi b1) x); split.
      * exact (proj1 (proj2 (proj2 (eval_sub m n ltac:(lia)))) _ _ _ _ (rrel_ren _ _ _ Ra)
                 (rsub_ren _ _ _ _ Hab1) Rx (vsub_refl _ _)).
      * cbn [rglued] in Hb1; exact (proj2 Hb1 xi D' Hxi HD b x Rx Hx n).
  - split.
    + apply IH1; [exact (rrel_fst _ _ Ra) |].
      exists M; intros m Hm; destruct (HM m Hm) as (b1 & Hab1 & Hb1).
      exists (vfst b1); split; [exact (rsub_fst _ _ _ Hab1) | cbn [rglued] in Hb1; exact (proj1 (proj2 Hb1))].
    + intros xi D' Hxi HD x Rx Hx; apply IH2.
      * exact (rrel_snd _ _ _ _ (rrel_ren _ _ _ Ra) Rx).
      * exists M; intros m Hm; destruct (HM m Hm) as (b1 & Hab1 & Hb1).
        exists (vsnd (rd_ren xi b1) x); split;
          [exact (rsub_snd _ _ _ _ _ (rsub_ren _ _ _ _ Hab1) (vsub_refl _ _)) |].
        cbn [rglued] in Hb1; exact (proj2 (proj2 Hb1) xi D' Hxi HD x Rx Hx).
  - intros r n; apply IH1.
    + exact (proj1 (proj2 (proj2 (proj2 (eval_vrel n)))) _ _ r Ra).
    + exists (M + n); intros m Hm; destruct (HM m ltac:(lia)) as (b1 & Hab1 & Hb1).
      exists (vpapp n b1 r); split.
      * exact (proj1 (proj2 (proj2 (proj2 (eval_sub m n ltac:(lia))))) _ _ r Ra Hab1).
      * cbn [rglued] in Hb1; exact (proj2 Hb1 r n).
  - destruct (decide [] d) eqn:Ed.
    + apply IH1; [exact Ra |]; exists M; intros m Hm; destruct (HM m Hm) as (b1 & Hab1 & Hb1).
      exists b1; split; [exact Hab1 |]; cbn [rglued] in Hb1; rewrite Ed in Hb1; exact (proj2 Hb1).
    + apply IH2; [exact (rrel_unglue _ _ Ra) |]; exists M; intros m Hm.
      destruct (HM m Hm) as (b1 & Hab1 & Hb1).
      exists (vunglue b1); split; [exact (rsub_unglue _ _ _ Hab1) |].
      cbn [rglued] in Hb1; rewrite Ed in Hb1; exact (proj2 Hb1).
  - exact (gs1_sub _ _ _ _ (proj2 Hb0) _ Hab0).
Qed.

Corollary glued_sub s Delta T u v :
  vrel v v -> (exists M, forall m, M <= m -> exists w, vsub m v w /\ glued s Delta T u w) ->
  glued s Delta T u v.
Proof.
  intros Rv (M & HM) sigma; apply rglued_sub; [apply vrel_at, Rv |].
  exists M; intros m Hm; destruct (HM m Hm) as (w & Hvw & Hw).
  exists (w sigma); split; [apply Hvw | apply Hw].
Qed.

(** * Types *)

Theorem rglued_ty_sub s : forall Delta T A sg tau rho delta delta', erel rho rho ->
  seq (dcomp delta tau) delta' ->
  (exists M, forall m, M <= m -> exists rho', env_sub m sg rho delta rho' /\
     rglued_ty s Delta T A rho' delta') ->
  rglued_ty s Delta T (ty_subst sg (ty_dsubst tau A)) rho delta.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c s1 IH1 s2 IH2 |];
    intros Delta T A sg tau rho delta delta' Rr Hd (M & HM);
    destruct (HM M (le_n M)) as (rho0 & Hr0 & Hb0);
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | d T1 f B |];
    destruct A as [| A1 A2 | A1 A2 | A1 a0 a1 | a A1 h B' |];
    cbn [rglued_ty ty_subst ty_dsubst] in Hb0 |- *;
    try (exfalso; exact (proj2 Hb0)); (split; [exact (proj1 Hb0) |]); try exact I.
  - intros xi D' Hxi HD; split.
    + apply IH1 with (delta' := delta'); [apply erel_renv, Rr | exact Hd |].
      exists M; intros m Hm; destruct (HM m Hm) as (rho1 & Hr1 & Hb1).
      exists (renv xi rho1); split; [apply env_sub_renv, Hr1 |].
      exact (proj1 (proj2 Hb1 xi D' Hxi HD)).
    + intros b x Rx Gx; apply IH2 with (delta' := delta');
        [apply erel_econs; [exact Rx | apply erel_renv, Rr] | exact Hd |].
      exists M; intros m Hm; destruct (HM m Hm) as (rho1 & Hr1 & Hb1).
      exists (econs x (renv xi rho1)); split;
        [apply env_sub_up; [apply env_sub_renv, Hr1 | apply vsub_refl] |].
      exact (proj2 (proj2 Hb1 xi D' Hxi HD) b x Rx Gx).
  - intros xi D' Hxi HD; split.
    + apply IH1 with (delta' := delta'); [apply erel_renv, Rr | exact Hd |].
      exists M; intros m Hm; destruct (HM m Hm) as (rho1 & Hr1 & Hb1).
      exists (renv xi rho1); split; [apply env_sub_renv, Hr1 |].
      exact (proj1 (proj2 Hb1 xi D' Hxi HD)).
    + intros b x Rx Gx; apply IH2 with (delta' := delta');
        [apply erel_econs; [exact Rx | apply erel_renv, Rr] | exact Hd |].
      exists M; intros m Hm; destruct (HM m Hm) as (rho1 & Hr1 & Hb1).
      exists (econs x (renv xi rho1)); split;
        [apply env_sub_up; [apply env_sub_renv, Hr1 | apply vsub_refl] |].
      exact (proj2 (proj2 Hb1 xi D' Hxi HD) b x Rx Gx).
  - split; [| split].
    + intros r; apply IH1 with (delta' := dscons r delta'); [exact Rr | apply seq_sim_cons, Hd |].
      exists M; intros m Hm; destruct (HM m Hm) as (rho1 & Hr1 & Hb1).
      exists rho1; split; [exact (env_sub_dlift _ _ _ _ _ _ Hr1 (dshift_seq r delta)) |].
      exact (proj1 (proj2 Hb1) r).
    + intros n; apply glued_sub; [apply eval_reg, Rr |].
      exists (M + n); intros m Hm; destruct (HM m ltac:(lia)) as (rho1 & Hr1 & Hb1).
      exists (eval n a0 rho1 delta'); split;
        [exact (proj1 (eval_sub m n ltac:(lia)) a0 sg tau _ _ _ _ Rr Hr1 Hd) |].
      exact (proj1 (proj2 (proj2 Hb1)) n).
    + intros n; apply glued_sub; [apply eval_reg, Rr |].
      exists (M + n); intros m Hm; destruct (HM m ltac:(lia)) as (rho1 & Hr1 & Hb1).
      exists (eval n a1 rho1 delta'); split;
        [exact (proj1 (eval_sub m n ltac:(lia)) a1 sg tau _ _ _ _ Rr Hr1 Hd) |].
      exact (proj2 (proj2 (proj2 Hb1)) n).
  - rewrite (csubst_sim _ _ _ a Hd).
    destruct Hb0 as (_ & Hc1 & Hc2 & _ & _); split; [exact Hc1 | split; [exact Hc2 | split]].
    + apply IH2 with (delta' := delta'); [exact Rr | exact Hd |].
      exists M; intros m Hm; destruct (HM m Hm) as (rho1 & Hr1 & Hb1).
      exists rho1; split; [exact Hr1 | exact (proj1 (proj2 (proj2 (proj2 Hb1))))].
    + destruct (decide [] d) eqn:Ed; [| exact I]; split.
      * apply IH1 with (delta' := delta'); [exact Rr | exact Hd |].
        exists M; intros m Hm; destruct (HM m Hm) as (rho1 & Hr1 & Hb1).
        cbn [rglued_ty] in Hb1; rewrite Ed in Hb1.
        exists rho1; split; [exact Hr1 | exact (proj1 (proj2 (proj2 (proj2 (proj2 Hb1)))))].
      * split.
        -- intros n; apply rglued_sub; [apply rrel_fst, vrel_at, eval_reg, Rr |].
           exists (M + n); intros m Hm; destruct (HM m ltac:(lia)) as (rho1 & Hr1 & Hb1).
           cbn [rglued_ty] in Hb1; rewrite Ed in Hb1.
           exists (vfst (eval n h rho1 delta' dvar)); split;
             [exact (rsub_fst _ _ _ (proj1 (eval_sub m n ltac:(lia)) h sg tau _ _ _ _ Rr Hr1 Hd dvar)) |].
           exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Hb1))))) n).
        -- intros n f' Hf; destruct (HM (M + n) ltac:(lia)) as (rho1 & Hr1 & Hb1).
           cbn [rglued_ty] in Hb1; rewrite Ed in Hb1.
           apply (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Hb1))))) n).
           rewrite <- ty_subst_equiv, <- ty_dsubst_equiv in Hf.
           exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (eval_sub (M + n) n ltac:(lia))))))))
                    (equiv A1 B') sg tau _ _ _ _ _ _ f' Rr Hr1 Hd (eval_reg _ _ _ _ Rr)
                    (proj1 (eval_sub (M + n) n ltac:(lia)) h sg tau _ _ _ _ Rr Hr1 Hd) Hf).
Qed.

Corollary glued_ty_sub s Delta T A sg tau rho delta delta' :
  erel rho rho -> seq (dcomp delta tau) delta' ->
  (exists M, forall m, M <= m -> exists rho', env_sub m sg rho delta rho' /\
     glued_ty s Delta T A rho' delta') ->
  glued_ty s Delta T (ty_subst sg (ty_dsubst tau A)) rho delta.
Proof.
  intros Rr Hd (M & HM); split; [exact Rr |]; intros sigma.
  apply rglued_ty_sub with (delta' := dcomp sigma delta');
    [apply erel_venv; [exact Rr | apply seq_refl] | apply seq_sim_comp, Hd |].
  exists M; intros m Hm; destruct (HM m Hm) as (rho1 & Hr1 & Hb1).
  exists (venv sigma rho1); split; [apply env_sub_venv; assumption | exact (proj2 Hb1 sigma)].
Qed.

(** * A single substitution *)

(** The values of a term at every fuel are below its value at a fuel
    as large as the grade. *)
Lemma env_sub_subst1 g u rho delta :
  env_sub g (scons u var) rho delta (econs (eval g u rho delta) rho).
Proof.
  apply env_sub_scons; [| apply env_sub_id].
  intros j sigma Hj; apply rsub_of_rle, eval_le; [exact Hj | apply env_le_refl].
Qed.

(** A type with a term substituted for its variable [0] is glued where
    the type is glued under the term's value at every fuel. *)
Theorem glued_ty_subst1 s Delta T C u rho delta :
  erel rho rho -> (forall m, glued_ty s Delta T C (econs (eval m u rho delta) rho) delta) ->
  glued_ty s Delta T (ty_subst1 u C) rho delta.
Proof.
  intros Rr HC.
  replace (ty_subst1 u C) with (ty_subst (scons u var) (ty_dsubst dvar C))
    by (rewrite ty_dsubst_id; reflexivity).
  apply glued_ty_sub with (delta' := delta); [exact Rr | apply dcomp_id_r |].
  exists 0; intros m _; exists (econs (eval m u rho delta) rho); split;
    [apply env_sub_subst1 | apply HC].
Qed.

(** * Examples *)

(** [bool] with any term substituted is glued to [bool]. *)
Example glued_ty_bool_subst1 u :
  glued_ty SBool [] TBool (ty_subst1 u TBool) (fun _ => vbot) dvar.
Proof.
  assert (Rb : erel (fun _ => vbot) (fun _ => vbot)) by (intros k s s' _; reflexivity).
  apply glued_ty_subst1; [exact Rb |].
  intros m; split; [apply erel_econs; [apply eval_reg, Rb | exact Rb] |].
  intros sigma; split; [apply W_bool, C_nil | exact I].
Qed.
