(** C3's [s1ind] at a stage where its scrutinee reads a stuck
    composition in the circle, glued to a composition related to
    itself: by NbeReify.v's [cglue], the [s1ind] is related to it if at
    each later stage something it reads there is related to the
    composition there. Along a trivial direction, and where the
    composition's cofibration holds, that is the [s1ind] itself; at the
    other stages the scrutinee reads a stuck composition again
    ([s1stuck], NbePerS1.v), and [s1ind] reads there the evaluation of
    [s1ind_comt] under its base and tube (NbeHcomS1ind.v's
    [rcof_s1ind_hcom]). Those relations at each kind of stage are the
    premises here.

    Source: Written here, after C3's NbeNeS1ind.v, whose
    [cper_s1ind_base] glues [s1ind] to its branch at [base] in the same
    way, for the composition that [s1ind] evaluates on a stuck
    composition (Typing.v's [s1ind_com], after Sterling and Angiuli,
    arXiv 2101.11479v2, Fig. 11, p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeHcomS1ind, CartesianCircle.S1indReadings,
    CartesianCircle.NbeSimS1, CartesianCircle.NbePerExt,
    CartesianInterval.Valuations, CartesianInterval.Unify, Stdlib.

    License: MIT. *)

From Loquat.CartesianInterval Require Valuations Unify.
From Loquat.CartesianCircle Require Export NbeHcomS1ind.
From Loquat.CartesianCircle Require Import S1indReadings NbeSimS1 NbePerExt.

Section Glue.

Variables (A : ty) (rhoA : cenv) (deltaA : stage).
Hypotheses (GA : cereg rhoA) (TA : cteq A rhoA deltaA A rhoA deltaA).
Variables (C : ty) (b l x : tm) (rho : cenv) (delta sigma : stage) (r r' : dim) (a : cof).
Hypotheses (G : cereg rho).

(** The scrutinee and the [s1ind] at the stage [σ], and the evaluation
    of [s1ind_comt] that the [s1ind] reads at the later stage [s] where
    the scrutinee reads a stuck composition with the cofibration
    [a1]. *)
Local Notation X := (comp_shift sigma (ceval x rho delta)).
Local Notation c := (comp_shift sigma (ceval (s1ind C b l x) rho delta)).
Local Notation Ds s a1 :=
  (ceval (s1ind_comt (ty_dsubst (dcomp (dcomp s sigma) delta) C) (dsubst s r) (dsubst s r') a1)
     (cs1env (comp_shift (dcomp s sigma) (ceval x rho delta)) (comp_shift (dcomp s sigma) (ceval b rho delta))
        (comp_shift (dcomp s sigma) (ceval (plam l) rho delta)) (cenv_shift (dcomp s sigma) rho)) dvar)
  (s in scope function_scope).

(** The [s1ind] at a stuck scrutinee is related to a composition [D]
    related to itself, if at each later stage it is related to [D]
    along a trivial direction or where the cofibration holds, and the
    evaluation of [s1ind_comt] it reads at the other stages is. *)
Theorem cper_s1ind_hcom D : s1stuck X r r' a -> cper A rhoA deltaA D D ->
  (forall s, dsubst s r = dsubst s r' \/ Semantics.sat s a ->
     cper A (cenv_shift s rhoA) (dcomp s deltaA) (comp_shift s c) (comp_shift s D)) ->
  (forall s a1, dsubst s r <> dsubst s r' -> ~ Semantics.sat s a ->
     chcom (comp_shift (dcomp s sigma) (ceval x rho delta)) (dsubst s r) (dsubst s r') a1 ->
     (forall s', Semantics.sat s' a1 <-> Semantics.sat s' (csubst s a)) ->
     cper A (cenv_shift s rhoA) (dcomp s deltaA) (Ds s a1) (comp_shift s D)) ->
  cper A rhoA deltaA c D.
Proof.
  intros St HD Hon Hoff.
  assert (Rc : creg (ceval (s1ind C b l x) rho delta)) by (apply creg_eval, G).
  apply (cglue A rhoA deltaA _ _ GA TA (creg_shift _ _ Rc) HD); intros s.
  destruct (Unify.dim_eqb (dsubst s r) (dsubst s r')) eqn:Q.
  - apply Unify.dim_eqb_spec in Q.
    exists (comp_shift s c); split; [apply Hon; left; exact Q |].
    left; apply rcof_shift_id, creg_shift, Rc.
  - destruct (Valuations.sat_dec s a) as [Ha | Ha].
    + exists (comp_shift s c); split; [apply Hon; right; exact Ha |].
      left; apply rcof_shift_id, creg_shift, Rc.
    + assert (Q' : dsubst s r <> dsubst s r') by (intros E; apply Unify.dim_eqb_spec in E; congruence).
      destruct (St s Q' Ha) as (a1 & H1 & Ha1).
      assert (H2 : chcom (comp_shift (dcomp s sigma) (ceval x rho delta)) (dsubst s r) (dsubst s r') a1).
      { refine (proj1 (chcom_sim _ _ _ _ _ (comp_eq_csim _ _ _)) H1).
        apply comp_eq_shift_comp, creg_eval, G. }
      exists (Ds s a1); split; [exact (Hoff s a1 Q' Ha H2 Ha1) |].
      left; exact (rcof_s1ind_hcom C b l x rho delta (dcomp s sigma) (dsubst s r) (dsubst s r') a1 G H2).
Qed.

End Glue.
