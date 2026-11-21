(** The Kan predicate of the cubical rungs' completeness model at
    [bool] (part (p6), item 2 of docs/plans/cubical-reuse.md): a
    composition at [bool] is related to one at [bool] at every level, to
    its tube at the target where its cofibration holds, and to its base
    along a trivial direction. Stated over the classes of NbeModel.v,
    with the rung's readings of normal forms, its equality of
    computations, its relation at [bool] and the laws the proofs use as
    the fields of NbeModel.v's class [NbeBool].

    Source: Written here, following C4's and C5's NbeKanBool.v
    (CartesianUniverses, CartesianTarget), identical but for their
    imports, whose proofs it keeps; C4's file's header gives their
    sources. Departure: the rungs read the normal forms of computations
    related at [bool] off the definition of their relation, which this
    file takes as the hypothesis [bool_rel_read].

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

From Loquat.LibCubical Require Import NbeModel NbeKan.

Local Notation seq sigma tau := (forall n : nat, sigma n = tau n).

Section Bool.
Context {dim cof ty tm rd : Type} {HI : NbeInterval dim cof}
  {HB : NbeBase dim cof ty tm rd} {HBool : NbeBool dim cof ty tm rd}.

Local Notation stage := (nat -> dim).
Local Notation cenv := (nat -> comp dim rd).

(** * The equations at [bool] *)

(** Related computations at [bool] read the same normal forms. *)
Lemma bool_rel_cnf c c' sigma x : bool_rel c c' -> cnf c sigma x <-> cnf c' sigma x.
Proof.
  intros B; destruct (bool_rel_read _ _ B sigma) as (y & H & H').
  split; intros Hx; [rewrite (cnf_unique _ _ _ _ Hx H) | rewrite (cnf_unique _ _ _ _ Hx H')];
    assumption.
Qed.

(** A term at an instance of its line reads, at a stage, what its tube
    reads there. *)
Lemma cnf_tube t rho delta sigma x y : cereg rho ->
  cnf (ceval t rho (dscons x delta)) sigma y <->
  cnf (ctube t rho delta sigma (dsubst sigma x)) dvar y.
Proof.
  intros G; pose proof (creg_eval t rho (dscons x delta) G) as R.
  assert (E : comp_eq (comp_shift sigma (ceval t rho (dscons x delta)))
                (ctube t rho delta sigma (dsubst sigma x))).
  { eapply comp_eq_trans; [apply comp_eq_shift_eval, G |].
    rewrite ctube_eval; apply comp_eq_eval; [intros k; apply comp_eq_refl |].
    intros n; symmetry; apply dcomp_dscons. }
  split; intros H.
  - apply (cnf_ext _ _ _ _ E).
    rewrite cnf_shift; apply (cnf_seq _ _ _ _ R (fun n => eq_sym (dcomp_id_l sigma n)) H).
  - apply cnf_unshift; [exact R |]; exact (cnf_ext _ _ _ _ (comp_eq_sym _ _ E) H).
Qed.

Section Line.

Variables (r r' : dim) (a : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Hb : bool_rel (ceval b rho delta) (ceval b' rho' delta))
  (Ht : forall sigma x, sat (dcomp sigma delta) a ->
     bool_rel (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)).

Let Sb : bool_rel (ceval b rho delta) (ceval b rho delta) :=
  proj2 bool_rel_per _ _ _ Hb (proj1 bool_rel_per _ _ Hb).

Let St sigma x (Ha : sat (dcomp sigma delta) a) :
  bool_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x) :=
  proj2 bool_rel_per _ _ _ (Ht sigma x Ha) (proj1 bool_rel_per _ _ (Ht sigma x Ha)).

(** Along a trivial direction, a composition at [bool] is its base. *)
Lemma bool_rel_com_refl : dsubst delta r = dsubst delta r' ->
  bool_rel (ceval (com TBool r r' a t b) rho delta) (ceval b' rho' delta).
Proof.
  intros Er.
  apply (bool_rel_move (ceval b rho delta));
    [apply creg_eval, G | exact (com_rnfs _ _ _ _ _ _ _ G Sb St) | | exact Hb].
  intros sigma x; symmetry; apply (com_read_refl _ _ _ _ _ _ _ G).
  rewrite !dsubst_dcomp, Er; reflexivity.
Qed.

(** Where the cofibration holds, a composition at [bool] is its tube
    at the target. *)
Lemma bool_rel_com_tube :
  (forall sigma, sat (dcomp sigma delta) a ->
     bool_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))) ->
  sat delta a ->
  bool_rel (ceval (com TBool r r' a t b) rho delta)
    (ceval t' rho' (dscons (dsubst delta r') delta)).
Proof.
  intros Htb Ha.
  assert (HaS : forall sigma, sat (dcomp sigma delta) a)
    by (intros sigma; exact (sat_mono _ sigma _ Ha)).
  set (x := dsubst delta r').
  assert (P : bool_rel (ceval t rho (dscons x delta)) (ceval t' rho' (dscons x delta))).
  { assert (Q : seq (dscons x (dcomp dvar delta)) (dscons x delta))
      by (apply dscons_seq, dcomp_id_l).
    pose proof (Ht dvar x (HaS dvar)) as H0; rewrite !ctube_eval in H0.
    exact (bool_rel_ext _ _ _ _ H0
      (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) Q)
      (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G') Q)
      (creg_eval _ _ _ G) (creg_eval _ _ _ G')). }
  apply (bool_rel_move (ceval t rho (dscons x delta)));
    [apply creg_eval, G | exact (com_rnfs _ _ _ _ _ _ _ G Sb St) | | exact P].
  intros sigma y; rewrite (cnf_tube _ _ _ _ _ _ G); unfold x; rewrite <- (dsubst_dcomp sigma delta r').
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - rewrite (com_read_refl _ _ _ _ _ _ _ G _ _ Er), <- Er.
    rewrite (bool_rel_cnf _ _ _ _ (Htb sigma (HaS sigma))).
    split; [apply cnf_unshift, creg_eval, G |].
    intros H; rewrite cnf_shift; apply (cnf_seq _ _ _ _ (creg_eval _ _ _ G) (fun n => eq_sym (dcomp_id_l sigma n)) H).
  - symmetry; apply (com_read_tube _ _ _ _ _ _ _ G _ _ Er Ea).
  - exfalso; exact (Ea (HaS sigma)).
Qed.

End Line.

(** * The predicate at [bool] *)

(** [bool] along the line on both sides is Kan, at every level. The
    right sides that only unfold to [bool], Glue types on their
    cofibration and decodings of codes, come with the predicate at
    [TEl] in each rung. *)
Lemma ckan_at_bool l rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l TBool TBool rho rho' delta.
Proof.
  intros G G' r r1 r' r1' a a' t t' b b' Er Er' Ea _ Hb Ht Htb.
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  rewrite (cper_bool_iff rho (dscons (dsubst delta r) delta) _ _ G) in Hb.
  assert (Ht0 : forall sigma x, sat (dcomp sigma delta) a ->
    bool_rel (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
    by (intros sigma x Ha; apply (cper_bool_iff _ (dscons x (dcomp sigma delta)) _ _ (Gs sigma)), Ht, Ha).
  assert (Htb0 : forall sigma, sat (dcomp sigma delta) a ->
    bool_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
      (comp_shift sigma (ceval b rho delta)))
    by (intros sigma Ha;
        apply (cper_bool_iff _ (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta)) _ _ (Gs sigma)),
          Htb, Ha).
  clear Ht Htb.
  destruct bool_rel_per as (Sy & Tr).
  assert (Htb' : forall sigma, sat (dcomp sigma delta) a ->
    bool_rel (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r))
      (comp_shift sigma (ceval b' rho' delta))).
  { intros sigma Ha.
    pose proof (bool_rel_shift sigma _ _ Hb) as T3.
    exact (Tr _ _ _ (Sy _ _ (Ht0 sigma _ Ha)) (Tr _ _ _ (Htb0 sigma Ha) T3)). }
  rewrite !(cper_bool_iff rho (dscons (dsubst delta r') delta) _ _ G).
  split; [| split].
  - assert (P : bool_rel (ceval (com TBool r r' a t b) rho delta)
                  (ceval (com TBool r r' a t' b') rho' delta)).
    { apply (cper_bool_iff _ delta _ _ G).
      apply (cper_com_bool r r' a t t' b b' rho rho' delta G G').
      - apply (cper_bool_iff rho delta _ _ G), Hb.
      - intros sigma x Ha; apply (cper_bool_iff rho delta _ _ G), Ht0, Ha.
      - intros sigma Ha; apply (cper_bool_iff rho delta _ _ G), Htb0, Ha.
      - intros sigma Ha; apply (cper_bool_iff rho delta _ _ G), Htb', Ha. }
    assert (Ea' : forall theta, sat theta (csubst delta a) <-> sat theta (csubst delta a'))
      by (intros theta; rewrite !sat_csubst; apply Ea).
    pose proof (com_bool_cof r r' r1 r1' a a' t' b' rho' delta Er Er' Ea') as Ec.
    exact (bool_rel_ext _ _ _ _ P (comp_eq_refl _) Ec (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
  - exact (bool_rel_com_tube r r' a t t' b b' rho rho' delta G G' Hb Ht0 Htb0).
  - exact (bool_rel_com_refl r r' a t t' b b' rho rho' delta G Hb Ht0).
Qed.

End Bool.
