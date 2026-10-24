(** C3's filler of a stuck composition in the circle, as [s1ind_comt]
    reads it: under the environment of [s1ind_comt] for a scrutinee
    that reads a stuck composition ([cs1env], NbeHcomS1ind.v), the
    filler of the composition of its tube, read as a path, and its
    base. For two scrutinees related by [cs1] the fillers are related
    at every stage of the line, to the tube where the cofibration
    holds, and to the base at the source.

    Source: Written here, for the motive of [s1ind_com] (Typing.v),
    which reads the scrutinee's filler; C3's NbeKanFill.v reads any
    filler from the Kan predicate of its line, here the circle's
    ([ckan_s1], NbeKanS1.v), and the scrutinee's tube and base are
    related by the clauses of [cs1] (NbePerS1.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeHcomS1ind, CartesianCircle.NbeKanFill,
    CartesianCircle.NbeKanS1, CartesianCircle.NbeS1Agree,
    CartesianCircle.NbeS1Order, CartesianCircle.NbeSemPath,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianCircle Require Export NbeHcomS1ind.
From Loquat.CartesianCircle Require Import NbeKanFill NbeKanS1 NbeS1Agree NbeS1Order NbeSemPath.

(** * A tube read as a path *)

(** A tube read as a path and applied at [x] reads, one fuel later,
    the tube at the stage extended by [x]. *)
Lemma ccof_papp_vtube sigma t x : creg t ->
  ccof (cpapp (comp_shift sigma (fun m => vtube (t m))) x) (comp_shift (dscons x sigma) t).
Proof.
  intros R; split; intros m.
  - exists m; intros s; destruct m as [| k]; [exact I |]; cbn.
    unfold comp_shift, vshift; apply creg_rle; [exact R |]; intros [| n]; reflexivity.
  - exists (S m); intros s; eapply rle_trans; [apply (proj1 R m (S m)); lia |]; cbn.
    unfold comp_shift, vshift; apply creg_rle; [exact R |]; intros [| n]; reflexivity.
Qed.

Lemma comp_eq_shift_seq tau tau' c : creg c -> seq tau tau' ->
  comp_eq (comp_shift tau c) (comp_shift tau' c).
Proof. intros (_ & H) Q m s; apply rrel_req, H, dcomp_seq; [apply seq_refl | exact Q]. Qed.

(** The tube of [s1ind_comt]'s environment at the stage [σ] and the
    direction [x] reads the scrutinee's tube at [σ] extended by [x]. *)
Lemma ccof_tube_cs1env Y wb wl rho sigma x : creg Y -> creg wb -> creg wl -> cereg rho ->
  ccof (ctube (papp (var 1) (dvar 0)) (cs1env Y wb wl rho) dvar sigma x)
    (comp_shift (dscons x sigma) (chtube Y)).
Proof.
  intros RY Rb Rl G.
  assert (E : cereg (cenv_shift sigma (cs1env Y wb wl rho))) by (apply cereg_shift, cereg_cs1env; assumption).
  assert (Rt : creg (chtube Y)) by apply (creg_tube_base _ RY).
  unfold ctube; eapply ccof_trans; [apply ccof_eval_papp, E |].
  eapply ccof_trans; [apply ccof_papp; [apply creg_eval, E | apply (E 1) | apply ccof_var, E] |].
  apply ccof_papp_vtube, Rt.
Qed.

(** * The filler *)

Section Fill.

Variables (X X' wb wb' wl wl' : comp) (rho rho' : cenv) (r r' : dim) (a a' : cof).
Hypotheses (G : cereg rho) (G' : cereg rho') (RX : creg X) (RX' : creg X')
  (Rb : creg wb) (Rb' : creg wb') (Rl : creg wl) (Rl' : creg wl')
  (S : cs1 X X') (H : chcom X r r' a) (H' : chcom X' r r' a').

Local Notation env := (cs1env X wb wl rho).
Local Notation env' := (cs1env X' wb' wl' rho').
Local Notation tube := (papp (var 1) (dvar 0)).

Let E : cereg env.
Proof. apply cereg_cs1env; assumption. Qed.

Let E' : cereg env'.
Proof. apply cereg_cs1env; assumption. Qed.

(** The clauses of [cs1] at the scrutinees, with the left's
    cofibration. *)
Let Inv : (forall sigma, Semantics.sat sigma a <-> Semantics.sat sigma a') /\
  (forall sigma z, Semantics.sat sigma a ->
     cs1 (comp_shift (dscons z sigma) (chtube X)) (comp_shift (dscons z sigma) (chtube X'))) /\
  (forall sigma, cs1 (comp_shift sigma (chbase X)) (comp_shift sigma (chbase X'))) /\
  (forall sigma, Semantics.sat sigma a ->
     cs1 (comp_shift (dscons (dsubst sigma r) sigma) (chtube X)) (comp_shift sigma (chbase X))).
Proof.
  destruct (cs1_hcom_inv _ _ _ _ _ S H') as (a0 & H0 & Ea & Ht & Hb & Htb).
  destruct (chcom_unique _ _ _ _ _ _ _ H H0) as (_ & _ & <-); auto.
Qed.

Let Rt := proj1 (creg_tube_base _ RX).
Let Rt' := proj1 (creg_tube_base _ RX').
Let Ru := proj2 (creg_tube_base _ RX).
Let Ru' := proj2 (creg_tube_base _ RX').

Let sat_dvar sigma b : Semantics.sat (dcomp sigma dvar) b <-> Semantics.sat sigma b.
Proof. apply Semantics.sat_ext; reflexivity. Qed.

Lemma fill_s1_base : cper TS1 env (dscons (dsubst dvar r) dvar)
  (ceval (var 0) env dvar) (ceval (var 0) env' dvar).
Proof.
  destruct Inv as (_ & _ & Cb & _).
  apply (cper_l_ccof _ _ _ (chbase X)); [exact E | apply creg_eval, E | apply ccof_sym, ccof_var, E |].
  apply (cper_r_ccof _ _ _ _ (chbase X')); [exact E | apply creg_eval, E' | apply ccof_sym, ccof_var, E' |].
  split; [exact Ru | split; [exact Ru' | exact Cb]].
Qed.

Lemma fill_s1_tube sigma x : Semantics.sat (dcomp sigma dvar) a ->
  cper TS1 (cenv_shift sigma env) (dscons x (dcomp sigma dvar))
    (ctube tube env dvar sigma x) (ctube tube env' dvar sigma x).
Proof.
  intros Ha; apply sat_dvar in Ha; destruct Inv as (_ & Ct & _ & _).
  assert (Es : cereg (cenv_shift sigma env)) by (apply cereg_shift, E).
  apply (cper_l_ccof _ _ _ (comp_shift (dscons x sigma) (chtube X))); [exact Es | apply creg_eval, cereg_shift, E
    | apply ccof_sym, ccof_tube_cs1env; assumption |].
  apply (cper_r_ccof _ _ _ _ (comp_shift (dscons x sigma) (chtube X'))); [exact Es | apply creg_eval, cereg_shift, E'
    | apply ccof_sym, ccof_tube_cs1env; assumption |].
  split; [apply creg_shift, Rt | split; [apply creg_shift, Rt' |]]; intros s.
  refine (cs1_comp_eq _ _ _ _ _ _ (Ct (dcomp s sigma) (dsubst s x) (Semantics.sat_mono _ _ _ Ha))).
  - apply (comp_eq_trans _ (comp_shift (dcomp s (dscons x sigma)) (chtube X)));
      [apply comp_eq_shift_seq; [exact Rt | intros [| n]; reflexivity] |].
    apply comp_eq_sym, comp_eq_shift_comp, Rt.
  - apply (comp_eq_trans _ (comp_shift (dcomp s (dscons x sigma)) (chtube X')));
      [apply comp_eq_shift_seq; [exact Rt' | intros [| n]; reflexivity] |].
    apply comp_eq_sym, comp_eq_shift_comp, Rt'.
Qed.

Lemma fill_s1_tube_base sigma : Semantics.sat (dcomp sigma dvar) a ->
  cper TS1 (cenv_shift sigma env) (dscons (dsubst (dcomp sigma dvar) r) (dcomp sigma dvar))
    (ctube tube env dvar sigma (dsubst (dcomp sigma dvar) r))
    (comp_shift sigma (ceval (var 0) env dvar)).
Proof.
  intros Ha; apply sat_dvar in Ha; destruct Inv as (_ & _ & _ & Ctb).
  set (q := dsubst (dcomp sigma dvar) r).
  assert (Es : cereg (cenv_shift sigma env)) by (apply cereg_shift, E).
  apply (cper_l_ccof _ _ _ (comp_shift (dscons q sigma) (chtube X))); [exact Es | apply creg_eval, cereg_shift, E
    | apply ccof_sym, ccof_tube_cs1env; assumption |].
  apply (cper_r_ccof _ _ _ _ (comp_shift sigma (chbase X))); [exact Es | apply creg_shift, creg_eval, E
    | apply ccof_shift, ccof_sym, ccof_var, E |].
  split; [apply creg_shift, Rt | split; [apply creg_shift, Ru |]]; intros s.
  refine (cs1_comp_eq _ _ _ _ _ _ (Ctb (dcomp s sigma) (Semantics.sat_mono _ _ _ Ha))).
  - apply (comp_eq_trans _ (comp_shift (dcomp s (dscons q sigma)) (chtube X)));
      [apply comp_eq_shift_seq; [exact Rt |] | apply comp_eq_sym, comp_eq_shift_comp, Rt].
    intros [| n]; [unfold q; rewrite !dsubst_dcomp, dsubst_id |]; reflexivity.
  - apply comp_eq_sym, comp_eq_shift_comp, Ru.
Qed.

(** * The filler at every stage of its line *)

Local Notation F := (fill TS1 r a tube (var 0)).
Local Notation F' := (fill TS1 r a' tube (var 0)).

(** The filler at the point [y] of its line, at the stage [σ]:
    related to the other side's, to the tube where the cofibration
    holds, and to the base at [y = r]. *)
Theorem fill_s1 sigma y :
  let D := dscons y (dcomp sigma dvar) in
  cper TS1 (cenv_shift sigma env) D (ceval F (cenv_shift sigma env) D)
    (ceval F' (cenv_shift sigma env') D) /\
  (Semantics.sat (dcomp sigma dvar) a ->
   cper TS1 (cenv_shift sigma env) D (ceval F (cenv_shift sigma env) D)
     (ctube tube env' dvar sigma y)) /\
  (dsubst (dcomp sigma dvar) r = y ->
   cper TS1 (cenv_shift sigma env) D (ceval F (cenv_shift sigma env) D)
     (comp_shift sigma (ceval (var 0) env' dvar))).
Proof.
  destruct Inv as (Ea & _ & _ & _).
  apply (fill_kan TS1 TS1 r r a a' tube tube (var 0) (var 0) env env' dvar E E' eq_refl).
  - intros s; rewrite !sat_dvar; apply Ea.
  - intros s x; exact I.
  - exact fill_s1_base.
  - exact fill_s1_tube.
  - exact fill_s1_tube_base.
  - intros s z; apply ckan_s1; apply cereg_shift; assumption.
Qed.

End Fill.
