(** The boundary clauses of the Kan predicate of the cubical rungs'
    completeness model at a universe (part (p6), item 2 of
    docs/plans/cubical-reuse.md): a composition in [TU j] evaluates as
    [com_u], a code of a Glue type along [α ∨ r = r'] (ComU.v), which
    evaluates as its part where its cofibration holds; so where [α]
    holds it is its tube at the target, and along a trivial direction
    its base, the part's split meeting the base where the tube meets
    it. Stated over the classes of NbeModel.v, with the rung's
    universes, its split and its substitution of a dimension as the
    fields of NbeModel.v's class [NbeU].

    Source: Written here, following C4's and C5's NbeKanU.v
    (CartesianUniverses, CartesianTarget), identical but for their
    headers and imports, whose proofs it keeps; C4's file followed its
    NbeKanBool.v's [bool_rel_com_tube] and [bool_rel_com_refl], the
    boundary equations [E_com_tube] and [E_com_refl] at the universe,
    read through [E_com_U] and [E_cglue_face]; the paper's [com_U] meets
    them by the face equation of Glue types (Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.12, p. 450). Departures: the
    rungs' readings of [com_u] on its cofibration, of their split and
    of a term with a dimension substituted, which they took from their
    Glue readings, the decision of cofibrations and their similarity of
    computations, are the fields [ccof_com_u_on], [ccof_split_l],
    [cper_split] and [cper_r_tm_dsubst1]; the rungs' [cper_univ_move]
    is the field of that name.

    System: LibCubical. Layer: algorithms.

    License: MIT. *)

From Loquat.LibCubical Require Import NbeModel NbeKan.

Local Notation seq sigma tau := (forall n : nat, sigma n = tau n).

Section ComU.
Context {dim cof ty tm rd : Type} {HI : NbeInterval dim cof}
  {HB : NbeBase dim cof ty tm rd} {HBool : NbeBool dim cof ty tm rd}
  {HU : NbeU dim cof ty tm rd}.

Local Notation stage := (nat -> dim).
Local Notation cenv := (nat -> comp dim rd).

(** A computation equal to one regular, on the right of the relation. *)
Lemma cper_r_eq X rho0 delta0 c d d' : cereg rho0 -> creg d' -> comp_eq d d' ->
  cper X rho0 delta0 c d -> cper X rho0 delta0 c d'.
Proof. intros G R E; apply cper_r_ccof; [exact G | exact R | apply ccof_comp_eq, E]. Qed.

(** Cofinal computations, on both sides of the relation. *)
Lemma cper_ccof A rho delta c c' d d' : cereg rho -> creg d -> creg d' ->
  ccof c d -> ccof c' d' -> cper A rho delta c c' -> cper A rho delta d d'.
Proof.
  intros G R R' H H' P; apply (cper_l_ccof _ _ _ _ _ _ G R H).
  exact (cper_r_ccof _ _ _ _ _ _ G R' H' P).
Qed.

(** * The boundary clauses *)

Variables (j : nat) (r r' : dim) (a : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').

Local Notation P := (tsplit a (tm_dsubst1 r' t) (ceq r r') b).

(** Where its cofibration holds, a composition in a universe is
    cofinal with the part of [com_u], a split of the tube at the target
    and the base. *)
Lemma ccof_com_u_part : sat delta (cor a (ceq r r')) ->
  ccof (ceval (com (TU j) r r' a t b) rho delta) (ceval P rho delta).
Proof.
  intros Hc.
  refine (ccof_trans _ _ _ (ccof_unfold (com (TU j) r r' a t b) (com_u r r' a t b) rho delta G
            (fun n e sigma => eval_com_u n j r r' a t b e delta sigma)) _).
  assert (Ed : decide0 (csubst (dcomp dvar delta) (cor a (ceq r r'))) = true)
    by exact (decide0_sat _ _ (sat_mono _ dvar _ Hc)).
  pose proof (creg_eval (com_u r r' a t b) _ delta G) as CX.
  pose proof (creg_eval P _ delta G) as CT.
  refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ CX))) _).
  refine (ccof_trans _ _ _ (ccof_com_u_on _ _ _ _ _ rho delta dvar G Ed) _).
  exact (ccof_comp_eq _ _ (comp_eq_shift_dvar _ CT)).
Qed.

(** The part's first branch, at a later stage, is the tube there. *)
Lemma cper_univ_dsubst1 rho0 d0 c sigma :
  cper (TU j) rho0 d0 c (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')) ->
  cper (TU j) rho0 d0 c (comp_shift sigma (ceval (tm_dsubst1 r' t) rho delta)).
Proof.
  intros H; pose proof (cereg_shift sigma _ G) as Gs.
  apply (cper_univ_move _ (cenv_shift sigma rho) (dcomp sigma delta)).
  apply (cper_univ_move _ _ _ (cenv_shift sigma rho) (dcomp sigma delta)) in H.
  apply (cper_r_eq _ _ _ _ _ _ Gs (creg_shift _ _ (creg_eval _ _ _ G))
           (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
  apply (cper_r_tm_dsubst1 _ _ _ _ _ _ _ _ Gs Gs).
  rewrite <- ctube_eval; exact H.
Qed.

(** Where its cofibration holds, a composition in a universe is its
    tube at the target. *)
Lemma cper_com_u_tube :
  (forall sigma x, sat (dcomp sigma delta) a ->
     cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  sat delta a ->
  cper (TU j) rho (dscons (dsubst delta r') delta)
    (ceval (com (TU j) r r' a t b) rho delta) (ceval t' rho' (dscons (dsubst delta r') delta)).
Proof.
  intros Ht Ha.
  assert (Q : seq (dscons (dsubst delta r') (dcomp dvar delta)) (dscons (dsubst delta r') delta))
    by exact (dscons_seq _ _ _ (dcomp_id_l delta)).
  pose proof (Ht dvar (dsubst delta r') (sat_mono _ dvar _ Ha)) as P0.
  rewrite !ctube_eval in P0.
  apply (cper_univ_move _ _ _ rho delta) in P0.
  apply (cper_r_eq _ _ _ _ _ _ G (creg_eval _ _ _ G')
           (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G') Q)) in P0.
  apply (cper_univ_move _ rho delta).
  apply (cper_ccof _ _ _ (comp_shift dvar (ceval (tm_dsubst1 r' t) rho delta))
           (ceval t' rho' (dscons (dsubst delta r') delta)) _ _ G
           (creg_eval _ _ _ G) (creg_eval _ _ _ G')); [| apply ccof_refl |].
  - refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_shift_dvar _ (creg_eval _ _ _ G))) _).
    refine (ccof_trans _ _ _ (ccof_sym _ _ (ccof_split_l _ _ (ceq r r') b _ _ G Ha)) _).
    exact (ccof_sym _ _ (ccof_com_u_part (proj2 (sat_cor _ _ _) (or_introl Ha)))).
  - apply cper_sym; [exact G |].
    apply cper_univ_dsubst1, (cper_univ_move _ rho delta).
    rewrite dsubst_dcomp, dsubst_dvar, ctube_eval.
    apply cper_sym; [exact G | exact P0].
Qed.

(** Along a trivial direction, a composition in a universe is its
    base. *)
Lemma cper_com_u_refl :
  cper (TU j) rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) ->
  (forall sigma, sat (dcomp sigma delta) a ->
     cper (TU j) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma (ceval b rho delta))) ->
  dsubst delta r = dsubst delta r' ->
  cper (TU j) rho (dscons (dsubst delta r') delta)
    (ceval (com (TU j) r r' a t b) rho delta) (ceval b' rho' delta).
Proof.
  intros Hb Htb Er.
  apply (cper_univ_move _ _ _ rho delta) in Hb.
  apply (cper_univ_move _ rho delta).
  apply (cper_ccof _ _ _ (ceval P rho delta) (ceval b' rho' delta) _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G'));
    [exact (ccof_sym _ _ (ccof_com_u_part (proj2 (sat_cor _ _ _) (or_intror (proj2 (sat_ceq _ _ _) Er)))))
    | apply ccof_refl |].
  apply cper_split; [exact G | exact G | exact (cper_trans _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G Hb) Hb) | |].
  - intros sigma Ha.
    assert (Es : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r')
      by (rewrite !dsubst_dcomp, Er; reflexivity).
    pose proof (Htb sigma Ha) as T1; rewrite Es in T1.
    apply (cper_univ_move _ _ _ (cenv_shift sigma rho) (dcomp sigma delta)) in T1.
    pose proof (cper_shift _ _ _ _ _ sigma G Hb) as T2.
    apply cper_sym; [apply cereg_shift, G |].
    apply cper_univ_dsubst1, (cper_univ_move _ (cenv_shift sigma rho) (dcomp sigma delta)).
    apply cper_sym; [apply cereg_shift, G |].
    exact (cper_trans _ _ _ _ _ _ (cereg_shift _ _ G) T1 T2).
  - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G Hb).
Qed.

End ComU.
