(** The Kan predicate of C5's completeness model at the empty type. A
    composition at [empty] reads, at each stage, its base along a
    trivial direction, its tube at the target where its cofibration
    holds, and otherwise the neutral [com] over the normal forms of its
    base and of its tube at the consistent clauses of its cofibration
    ([rstuck_empty]); so it reads only normal forms, and two
    compositions whose bases and tubes are related read the same ones
    ([empty_rel_com]). So [empty] is Kan
    at every level ([ckan_at_empty]) and along every line
    ([ckan_line_empty]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComRead.v, NbeComBool.v,
    NbeSemComPrem.v and NbeKanBool.v at [bool], whose stuck composition
    reads a boolean where its base and its tube agree on one, which the
    empty type's never does.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeStageCases NbeRbS1.
From Loquat.CartesianTarget Require Export NbeKanLine.
Import ListNotations.

(** * The relation at [empty] *)

Lemma cper_empty_iff rho delta c c' : cereg rho -> cper TEmpty rho delta c c' <-> empty_rel c c'.
Proof.
  intros G; exact (cper_iff 0 _ _ _ _ _ _ _ c c' G G (teq_empty _ _ rho delta rho delta _ (releq_refl _))).
Qed.

(** Related computations at [empty] read the same normal forms. *)
Lemma empty_rel_cnf c c' sigma x : empty_rel c c' -> cnf c sigma x <-> cnf c' sigma x.
Proof.
  intros (_ & _ & _ & _ & N); destruct (N sigma) as (y & H & H').
  split; intros Hx; [rewrite (cnf_unique _ _ _ _ Hx H) | rewrite (cnf_unique _ _ _ _ Hx H')];
    assumption.
Qed.

(** A computation reading the normal forms another one reads, and only
    normal forms, is related at [empty] as the other is. *)
Lemma empty_rel_move c d c' : creg d -> (forall m sigma, rnfs (d m sigma)) ->
  (forall sigma x, cnf c sigma x <-> cnf d sigma x) -> empty_rel c c' -> empty_rel d c'.
Proof.
  intros Rd Nd E (_ & R' & _ & N' & H); split; [exact Rd | split; [exact R' | split; [exact Nd | split; [exact N' |]]]].
  intros sigma; destruct (H sigma) as (x & Hx & Hx'); exists x; split; [apply E, Hx | exact Hx'].
Qed.

(** * The stuck composition *)

Lemma eval_com_empty n r r' a t b rho delta sigma :
  eval (S n) (com TEmpty r r' a t b) rho delta sigma =
  let d := dcomp sigma delta in
  let T := eval n t (venv dshift (venv sigma rho)) (dup d) in
  if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta sigma
  else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
  else rstuck_empty (dsubst d r) (dsubst d r') (csubst d a) T (eval n b rho delta sigma).
Proof. reflexivity. Qed.

Lemma rstuck_empty_nf r r' a t b : rstuck_empty r r' a t b = RBot \/ exists x, rstuck_empty r r' a t b = RNf x.
Proof.
  unfold rstuck_empty; destruct (rnfo b); [| left; reflexivity].
  destruct (rcom_stuck _ _ _ _ _ _); [right; eexists | left]; reflexivity.
Qed.

Lemma rstuck_empty_ext r r' a t t' b b' : rnfo b = rnfo b' ->
  (forall C, In C (stuck_clauses a) -> clause_ok C = true -> rnfo (t (face_mgu C)) = rnfo (t' (face_mgu C))) ->
  rstuck_empty r r' a t b = rstuck_empty r r' a t' b'.
Proof.
  intros Hb Ht; unfold rstuck_empty, rcom_stuck; rewrite Hb.
  destruct (rnfo b') as [bn |]; [| reflexivity].
  rewrite (rsys_ext_ok _ _ _ Ht); reflexivity.
Qed.

Lemma rstuck_empty_some r r' a T bv xb : rnfo bv = Some xb ->
  (forall C, In C (stuck_clauses a) -> clause_ok C = true -> rnfo (T (face_mgu C)) <> None) ->
  exists x, rstuck_empty r r' a T bv = RNf x.
Proof.
  intros Hb Hf; unfold rstuck_empty, rcom_stuck; rewrite Hb.
  destruct (rsys_defined _ _ Hf) as (T0 & ->); eexists; reflexivity.
Qed.

(** A composition at [empty] reads equal directions and equivalent
    cofibrations alike. *)
Lemma com_empty_cof r r' r1 r1' a a' t b rho delta :
  dsubst delta r = dsubst delta r1 -> dsubst delta r' = dsubst delta r1' ->
  (forall theta, Semantics.sat theta (csubst delta a) <-> Semantics.sat theta (csubst delta a')) ->
  comp_eq (ceval (com TEmpty r r' a t b) rho delta) (ceval (com TEmpty r1 r1' a' t b) rho delta).
Proof.
  intros E1 E2 Ea [| n] sigma; [apply req_refl |].
  unfold ceval; rewrite !eval_com_empty; cbv zeta.
  rewrite !dsubst_dcomp, E1, E2.
  assert (Ea' : forall theta, Semantics.sat theta (csubst (dcomp sigma delta) a) <->
                              Semantics.sat theta (csubst (dcomp sigma delta) a')).
  { intros theta; unfold dcomp; rewrite <- !csubst_comp, !(sat_csubst theta sigma); apply Ea. }
  rewrite (decide_sat_iff _ _ Ea').
  destruct (dim_eqb _ _); [apply req_refl |]; destruct (decide [] _); [apply req_refl |].
  unfold rstuck_empty, rcom_stuck; rewrite (ccanon_sat_iff _ _ Ea'); apply req_refl.
Qed.

(** * One composition *)

Section OneSide.

Variables (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho)
  (Hb : empty_rel (ceval b rho delta) (ceval b rho delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     empty_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x)).

Local Notation c := (ceval (com TEmpty r r' a t b) rho delta).
Local Notation cb := (ceval b rho delta).

Lemma com_empty_at_refl sigma n : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  c (S n) sigma = eval n b (cat rho (S n)) delta sigma.
Proof.
  intros E; unfold ceval; rewrite eval_com_empty; cbv zeta.
  rewrite E, (proj2 (dim_eqb_spec _ _) eq_refl); reflexivity.
Qed.

Lemma com_empty_at_tube sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
                    (dscons (dsubst (dcomp sigma delta) r') dvar).
Proof.
  intros Er Ea; unfold ceval; rewrite eval_com_empty; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  rewrite (proj2 (decide_csat _ _) Ea); reflexivity.
Qed.

Lemma com_empty_at_stuck sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = rstuck_empty (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
    (csubst (dcomp sigma delta) a)
    (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)))
    (eval n b (cat rho (S n)) delta sigma).
Proof.
  intros Er Ea; unfold ceval; rewrite eval_com_empty; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  destruct (decide [] _) eqn:D; [apply decide_csat in D; contradiction |].
  reflexivity.
Qed.

Lemma com_empty_read_refl sigma x : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  cnf c sigma x <-> cnf cb sigma x.
Proof.
  intros E; transitivity (evnf (fun n => c (S n) sigma) x); [apply evnf_succ |].
  symmetry; apply evnf_sandwich; intros n; rewrite com_empty_at_refl by exact E;
    [apply (base_le _ _ _ G) | unfold ceval; apply eval_le; [lia | apply env_le_refl]].
Qed.

Lemma com_empty_read_tube sigma x : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  cnf c sigma x <-> cnf (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')) dvar x.
Proof.
  intros Er Ea; set (k := dscons (dsubst (dcomp sigma delta) r') dvar).
  transitivity (evnf (fun n => c (S n) sigma) x); [apply evnf_succ |].
  transitivity (evnf (fun n => ctube t rho delta (dcomp (fun i => k (S i)) sigma) (k 0) n dvar) x).
  { symmetry; apply evnf_sandwich; intros n; rewrite com_empty_at_tube by assumption;
      [apply (proj1 (com_tube_le n t rho delta sigma k G))
      | apply (proj2 (com_tube_le n t rho delta sigma k G))]. }
  split; apply evnf_ext; intros n; apply rnfo_rrel, ctube_seq; try exact G; try apply seq_refl.
  - apply dcomp_id_l.
  - apply seq_sym, dcomp_id_l.
Qed.

Lemma com_empty_rnfs m sigma : rnfs (c m sigma).
Proof.
  destruct m as [| n]; [left; reflexivity |].
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - rewrite com_empty_at_refl by exact Er.
    apply (rnfs_le (cb (S n) sigma)); [unfold ceval; apply eval_le; [lia | apply env_le_refl] |].
    exact (proj1 (proj2 (proj2 Hb)) _ _).
  - set (k := dscons (dsubst (dcomp sigma delta) r') dvar).
    rewrite com_empty_at_tube by assumption.
    apply (rnfs_le _ _ (proj2 (com_tube_le n t rho delta sigma k G))).
    assert (Ea' : Semantics.sat (dcomp (dcomp (fun i => k (S i)) sigma) delta) a).
    { refine (proj1 (sat_ext _ _ _ _) Ea); intros i; symmetry.
      apply (dcomp_seq _ _ _ _ (dcomp_id_l sigma) (seq_refl delta)). }
    exact (proj1 (proj2 (proj2 (Ht _ (k 0) Ea'))) _ _).
  - rewrite com_empty_at_stuck by assumption.
    destruct (rstuck_empty_nf (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
      (csubst (dcomp sigma delta) a)
      (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)))
      (eval n b (cat rho (S n)) delta sigma)) as [-> | (x & ->)];
      [left | right; eexists]; reflexivity.
Qed.

End OneSide.

(** * Two compositions *)

(** Compositions at [empty] along one direction and under one
    cofibration, whose bases are related and whose tubes are related
    where the cofibration holds, are related at [empty]. *)
Theorem empty_rel_com r r' a t t' b b' rho rho' delta : cereg rho -> cereg rho' ->
  empty_rel (ceval b rho delta) (ceval b' rho' delta) ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     empty_rel (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  empty_rel (ceval (com TEmpty r r' a t b) rho delta) (ceval (com TEmpty r r' a t' b') rho' delta).
Proof.
  intros G G' Hb Ht.
  destruct empty_rel_per as (Sy & Tr).
  pose proof (Tr _ _ _ Hb (Sy _ _ Hb)) as Hbl.
  pose proof (Tr _ _ _ (Sy _ _ Hb) Hb) as Hbr.
  assert (Htl : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    empty_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x))
    by (intros sigma x Ha; exact (Tr _ _ _ (Ht sigma x Ha) (Sy _ _ (Ht sigma x Ha)))).
  assert (Htr : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    empty_rel (ctube t' rho' delta sigma x) (ctube t' rho' delta sigma x))
    by (intros sigma x Ha; exact (Tr _ _ _ (Sy _ _ (Ht sigma x Ha)) (Ht sigma x Ha))).
  split; [apply creg_eval, G |]; split; [apply creg_eval, G' |].
  split; [exact (com_empty_rnfs _ _ _ _ _ _ _ G Hbl Htl) |].
  split; [exact (com_empty_rnfs _ _ _ _ _ _ _ G' Hbr Htr) |].
  intros sigma.
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - destruct (proj2 (proj2 (proj2 (proj2 Hb))) sigma) as (x & H & H').
    exists x; split; [apply (com_empty_read_refl _ _ _ _ _ _ _ G _ _ Er), H
                     | apply (com_empty_read_refl _ _ _ _ _ _ _ G' _ _ Er), H'].
  - destruct (proj2 (proj2 (proj2 (proj2 (Ht sigma (dsubst (dcomp sigma delta) r') Ea)))) dvar)
      as (x & H & H').
    exists x; split; [apply (com_empty_read_tube _ _ _ _ _ _ _ G _ _ Er Ea), H
                     | apply (com_empty_read_tube _ _ _ _ _ _ _ G' _ _ Er Ea), H'].
  - destruct (proj2 (proj2 (proj2 (proj2 Hb))) sigma) as (xb & (mb1 & Hb1) & (mb2 & Hb2)).
    destruct (ev_forall (stuck_clauses (csubst (dcomp sigma delta) a)) (fun C n =>
      clause_ok C = true -> exists y,
      cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar y /\
      rnfo (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
              (face_mgu C)) = Some y /\
      rnfo (eval n t' (venv dshift (venv sigma (cat rho' (S n)))) (dup (dcomp sigma delta))
              (face_mgu C)) = Some y)) as (m0 & H0).
    { intros C HC; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
      destruct (proj2 (proj2 (proj2 (proj2
        (Ht (face_stage C sigma) (face_mgu C 0) (face_stage_sat _ _ _ _ HC Ok))))) dvar)
        as (y & (m1 & H1) & (m2 & H2)).
      exists (Nat.max m1 m2); intros n Hn _; exists y; split; [exists m1; exact H1 |]; split.
      - apply (rnfo_le _ _ (proj1 (com_tube_le n t rho delta sigma (face_mgu C) G)) y), H1; lia.
      - apply (rnfo_le _ _ (proj1 (com_tube_le n t' rho' delta sigma (face_mgu C) G')) y), H2; lia. }
    pose (M := Nat.max m0 (Nat.max mb1 mb2)).
    assert (HM : m0 <= M /\ mb1 <= M /\ mb2 <= M) by (unfold M; lia); clearbody M.
    assert (Ebl : forall n, M <= n -> rnfo (eval n b (cat rho (S n)) delta sigma) = Some xb)
      by (intros n Hn; apply (rnfo_le _ _ (base_le _ _ _ G n sigma) xb), Hb1; lia).
    assert (Ebr : forall n, M <= n -> rnfo (eval n b' (cat rho' (S n)) delta sigma) = Some xb)
      by (intros n Hn; apply (rnfo_le _ _ (base_le _ _ _ G' n sigma) xb), Hb2; lia).
    (* From [M] on, both sides read one stuck composition. *)
    assert (Ec : forall n, M <= n ->
      ceval (com TEmpty r r' a t b) rho delta (S n) sigma
        = ceval (com TEmpty r r' a t b) rho delta (S M) sigma /\
      ceval (com TEmpty r r' a t' b') rho' delta (S n) sigma
        = ceval (com TEmpty r r' a t b) rho delta (S M) sigma).
    { intros n Hn; rewrite !com_empty_at_stuck by assumption; split; apply rstuck_empty_ext.
      - rewrite (Ebl n Hn), (Ebl M (le_n _)); reflexivity.
      - intros C HC Ok; destruct (H0 n ltac:(lia) C HC Ok) as (y1 & C1 & E1 & _).
        destruct (H0 M ltac:(lia) C HC Ok) as (y2 & C2 & E2 & _).
        rewrite E1, E2, (cnf_unique _ _ _ _ C1 C2); reflexivity.
      - rewrite (Ebr n Hn), (Ebl M (le_n _)); reflexivity.
      - intros C HC Ok; destruct (H0 n ltac:(lia) C HC Ok) as (y1 & C1 & _ & E1).
        destruct (H0 M ltac:(lia) C HC Ok) as (y2 & C2 & E2 & _).
        rewrite E1, E2, (cnf_unique _ _ _ _ C1 C2); reflexivity. }
    assert (EX : exists X, ceval (com TEmpty r r' a t b) rho delta (S M) sigma = RNf X).
    { rewrite com_empty_at_stuck by assumption.
      apply (rstuck_empty_some _ _ _ _ _ xb (Ebl M (le_n _))).
      intros C HC Ok; destruct (H0 M ltac:(lia) C HC Ok) as (y & _ & E & _); rewrite E; discriminate. }
    destruct EX as (X & EX); exists X; split; exists (S M); intros [| m'] Hm'; try lia.
    + rewrite (proj1 (Ec m' ltac:(lia))), EX; reflexivity.
    + rewrite (proj2 (Ec m' ltac:(lia))), EX; reflexivity.
Qed.

(** * The predicate at [empty] *)

Lemma ckan_at_empty l rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l TEmpty TEmpty rho rho' delta.
Proof.
  intros G G' r r1 r' r1' a a' t t' b b' Er Er' Ea _ Hb Ht Htb.
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  apply (cper_empty_iff _ _ _ _ G) in Hb.
  assert (Ht0 : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    empty_rel (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
    by (intros sigma x Ha; apply (cper_empty_iff _ (dscons x (dcomp sigma delta)) _ _ (Gs sigma)), Ht, Ha).
  clear Ht.
  destruct empty_rel_per as (Sy & Tr).
  pose proof (Tr _ _ _ Hb (Sy _ _ Hb)) as Hbl.
  assert (Htl : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    empty_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x))
    by (intros sigma x Ha; exact (Tr _ _ _ (Ht0 sigma x Ha) (Sy _ _ (Ht0 sigma x Ha)))).
  pose proof (com_empty_rnfs r r' a t b rho delta G Hbl Htl) as N.
  split; [apply (cper_empty_iff _ _ _ _ G) | split].
  - assert (Ea' : forall theta, Semantics.sat theta (csubst delta a) <->
                                Semantics.sat theta (csubst delta a'))
      by (intros theta; rewrite !sat_csubst; apply Ea).
    pose proof (com_empty_cof r r' r1 r1' a a' t' b' rho' delta Er Er' Ea') as Ec.
    exact (empty_rel_ext _ _ _ _ (empty_rel_com r r' a t t' b b' rho rho' delta G G' Hb Ht0)
      (comp_eq_refl _) Ec (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
  - (* where the cofibration holds, the tube at the target *)
    intros Ha; apply (cper_empty_iff _ _ _ _ G).
    assert (HaS : forall sigma, Semantics.sat (dcomp sigma delta) a)
      by (intros sigma; exact (Semantics.sat_mono _ sigma _ Ha)).
    set (x := dsubst delta r').
    assert (Q : seq (dscons x (dcomp dvar delta)) (dscons x delta))
      by (intros [| n]; [reflexivity | apply (dcomp_id_l delta n)]).
    assert (P : empty_rel (ceval t rho (dscons x delta)) (ceval t' rho' (dscons x delta)))
      by exact (empty_rel_ext _ _ _ _ (Ht0 dvar x (HaS dvar))
        (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) Q)
        (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G') Q)
        (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
    apply (empty_rel_move (ceval t rho (dscons x delta))); [apply creg_eval, G | exact N | | exact P].
    intros sigma y; rewrite (cnf_tube _ _ _ _ _ _ G); unfold x; rewrite <- (dsubst_dcomp sigma delta r').
    destruct (stage_cases r r' a (dcomp sigma delta)) as [Er0 | [(Er0 & Ea0) | (Er0 & Ea0)]].
    + rewrite (com_empty_read_refl _ _ _ _ _ _ _ G _ _ Er0), <- Er0.
      pose proof (Htb sigma (HaS sigma)) as H.
      apply (cper_empty_iff _ _ _ _ (Gs sigma)) in H; rewrite (empty_rel_cnf _ _ _ _ H).
      split; [apply cnf_unshift, creg_eval, G |].
      intros H1; apply (cnf_seq _ _ _ _ (creg_eval _ _ _ G) (seq_sym _ _ (dcomp_id_l sigma)) H1).
    + symmetry; apply (com_empty_read_tube _ _ _ _ _ _ _ G _ _ Er0 Ea0).
    + exfalso; exact (Ea0 (HaS sigma)).
  - (* along a trivial direction, the base *)
    intros Er0; apply (cper_empty_iff _ _ _ _ G).
    apply (empty_rel_move (ceval b rho delta)); [apply creg_eval, G | exact N | | exact Hb].
    intros sigma y; symmetry; apply (com_empty_read_refl _ _ _ _ _ _ _ G).
    rewrite !dsubst_dcomp, Er0; reflexivity.
Qed.

Lemma ckan_line_empty phi Gamma l : ckan_line phi Gamma l TEmpty TEmpty.
Proof. intros delta tau rho tau' rho' G G' _ _; exact (ckan_at_empty _ _ _ _ G G'). Qed.
