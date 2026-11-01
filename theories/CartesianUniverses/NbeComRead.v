(** One Kan composition at [bool] in C4's completeness model, on
    computations (C4's Norm, part (n3d8g1), docs/plans/c4-norm.md): at
    each stage it reads its base along a trivial direction, its tube at
    the target where its cofibration holds, and otherwise the boolean
    of its base when the base and the tube on every face read it, or
    else a neutral [com]; it reads only normal forms, and stably, when
    its base and its tube behave as booleans and agree at the source
    where the cofibration holds, since a later stage that satisfies the
    cofibration factors through the unifier of one of its faces.

    Source: Written here, following C3's NbeComRead.v
    (CartesianCircle), unchanged but for its imports and for C4's
    relation at [bool], [bool_rel] (NbePer.v), which C3's [cper] at
    [bool] unfolds to and which its hypotheses state, and C3's
    [cbool], which is [cboolean] here. C3's file follows C2's and
    C1c's NbeComRead.v, and through them C1b's VcomNatural.v
    (CartesianPaths), whose naturality of a composition at [bool] it
    restates for computations, where readings are compared only from
    some fuel on.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeComStage,
    CartesianUniverses.NbeNeIf, CartesianUniverses.NbeBeta,
    CartesianInterval.Faces, CartesianInterval.Semantics,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Faces Semantics.
From Loquat.CartesianInterval Require InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeComStage.
From Loquat.CartesianUniverses Require Import NbeNeIf NbeBeta.
Import ListNotations.

(** * One composition *)

Section OneSide.

Variables (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho)
  (Hb : bool_rel (ceval b rho delta) (ceval b rho delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     bool_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x))
  (Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     bool_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

Local Notation c := (ceval (com TBool r r' a t b) rho delta).
Local Notation cb := (ceval b rho delta).

(** A stage reads the direction as trivial, or satisfies the
    cofibration, or neither. *)
Lemma stage_cases (D : stage) :
  dsubst D r = dsubst D r' \/
  (dsubst D r <> dsubst D r' /\ Semantics.sat D a) \/
  (dsubst D r <> dsubst D r' /\ ~ Semantics.sat D a).
Proof.
  destruct (dim_eqb (dsubst D r) (dsubst D r')) eqn:E; [left; apply dim_eqb_spec, E | right].
  assert (N : dsubst D r <> dsubst D r') by (intros H; apply dim_eqb_spec in H; congruence).
  destruct (decide [] (csubst D a)) eqn:Da;
    [left; split; [exact N | apply InstanceLaws.decide_csubst, Da] |].
  right; split; [exact N | intros H; apply InstanceLaws.decide_csubst in H; congruence].
Qed.

Lemma com_at_refl sigma n : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  c (S n) sigma = eval n b (cat rho (S n)) delta sigma.
Proof.
  intros E; unfold ceval; rewrite eval_com_bool; cbv zeta.
  rewrite E, (proj2 (dim_eqb_spec _ _) eq_refl); reflexivity.
Qed.

Lemma com_at_tube sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
                    (dscons (dsubst (dcomp sigma delta) r') dvar).
Proof.
  intros Er Ea; unfold ceval; rewrite eval_com_bool; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  rewrite (proj2 (InstanceLaws.decide_csubst _ _) Ea); reflexivity.
Qed.

Lemma com_at_stuck sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = rstuck (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
    (csubst (dcomp sigma delta) a)
    (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)))
    (eval n b (cat rho (S n)) delta sigma).
Proof.
  intros Er Ea; unfold ceval; rewrite eval_com_bool; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  destruct (decide [] _) eqn:D; [apply InstanceLaws.decide_csubst in D; contradiction |].
  reflexivity.
Qed.

Lemma base_le n sigma : rle (cb n sigma) (eval n b (cat rho (S n)) delta sigma).
Proof. unfold ceval; apply eval_le; [lia | apply cat_le; [exact G | lia]]. Qed.

Lemma com_read_refl sigma x : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  cnf c sigma x <-> cnf cb sigma x.
Proof.
  intros E; transitivity (evnf (fun n => c (S n) sigma) x); [apply evnf_succ |].
  symmetry; apply evnf_sandwich; intros n; rewrite com_at_refl by exact E;
    [apply base_le | unfold ceval; apply eval_le; [lia | apply env_le_refl]].
Qed.

Lemma com_read_tube sigma x : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  cnf c sigma x <-> cnf (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')) dvar x.
Proof.
  intros Er Ea; set (k := dscons (dsubst (dcomp sigma delta) r') dvar).
  transitivity (evnf (fun n => c (S n) sigma) x); [apply evnf_succ |].
  transitivity (evnf (fun n => ctube t rho delta (dcomp (fun i => k (S i)) sigma) (k 0) n dvar) x).
  { symmetry; apply evnf_sandwich; intros n; rewrite com_at_tube by assumption;
      [apply (proj1 (com_tube_le n t rho delta sigma k G))
      | apply (proj2 (com_tube_le n t rho delta sigma k G))]. }
  split; apply evnf_ext; intros n; apply rnfo_rrel, ctube_seq; try exact G; try apply seq_refl.
  - apply dcomp_id_l.
  - apply seq_sym, dcomp_id_l.
Qed.

(** The stage of the tube on a face. *)
Definition face_stage (e : eqn) (sigma : stage) : stage :=
  dcomp (fun i => dup (face_mgu e) (S i)) sigma.

Lemma face_stage_sat sigma e : In e (faces (csubst (dcomp sigma delta) a)) ->
  Semantics.sat (dcomp (face_stage e sigma) delta) a.
Proof.
  intros He; pose proof (face_mgu_sat_cof _ _ He) as H.
  apply sat_csubst in H; apply (sat_mono _ dshift) in H.
  refine (proj1 (sat_ext _ _ _ _) H); intros n; unfold face_stage, dcomp, dup; cbn [dscons].
  rewrite !dsubst_comp; reflexivity.
Qed.

Lemma com_face_le n sigma e :
  rle (ctube t rho delta (face_stage e sigma) (dvar 0) n dvar)
    (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
       (dup (face_mgu e))) /\
  rle (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
         (dup (face_mgu e)))
    (ctube t rho delta (face_stage e sigma) (dvar 0) (S n) dvar).
Proof. exact (com_tube_le n t rho delta sigma (dup (face_mgu e)) G). Qed.

(** * The base and the tube at [bool] *)

Lemma base_bool : cboolean cb.
Proof. exact (proj1 (proj2 (proj2 Hb))). Qed.

Lemma base_nf sigma : exists x, cnf cb sigma x.
Proof. destruct (proj2 (proj2 (proj2 (proj2 Hb))) sigma) as (x & H & _); eauto. Qed.

Lemma tube_nf sigma y : Semantics.sat (dcomp sigma delta) a ->
  exists x, cnf (ctube t rho delta sigma y) dvar x.
Proof. intros Ea; destruct (proj2 (proj2 (proj2 (proj2 (Ht sigma y Ea)))) dvar) as (x & H & _); eauto. Qed.

Lemma tube_stable sigma y s x : Semantics.sat (dcomp sigma delta) a -> x = ttrue \/ x = tfalse ->
  cnf (ctube t rho delta sigma y) dvar x ->
  cnf (ctube t rho delta (dcomp s sigma) (dsubst s y)) dvar x.
Proof.
  intros Ea Hx H; destruct (Ht sigma y Ea) as (R & _ & (_ & St) & _).
  pose proof (cnf_seq _ _ _ _ R (dcomp_id_r s) (St dvar s x Hx H)) as H1.
  apply (evnf_ext (fun m => ctube t rho delta sigma y m s)); [| exact H1].
  intros n; apply rnfo_rrel, ctube_stage, G.
Qed.

(** Where the cofibration holds, the tube at the source reads what the
    base reads. *)
Lemma tube_base sigma x : Semantics.sat (dcomp sigma delta) a ->
  cnf (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) dvar x -> cnf cb sigma x.
Proof.
  intros Ea H; destruct (Htb sigma Ea) as (_ & _ & _ & _ & N).
  destruct (N dvar) as (y & H1 & H2); rewrite (cnf_unique _ _ _ _ H H1).
  exact (cnf_unshift _ _ _ (proj1 Hb) H2).
Qed.

(** * Normal forms and stability *)

Lemma com_rnfs m sigma : rnfs (c m sigma).
Proof.
  destruct m as [| n]; [left; reflexivity |].
  destruct (stage_cases (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - rewrite com_at_refl by exact Er.
    apply (rnfs_le (cb (S n) sigma)); [unfold ceval; apply eval_le; [lia | apply env_le_refl] |].
    apply (proj1 base_bool).
  - set (k := dscons (dsubst (dcomp sigma delta) r') dvar).
    rewrite com_at_tube by assumption.
    apply (rnfs_le _ _ (proj2 (com_tube_le n t rho delta sigma k G))).
    assert (Ea' : Semantics.sat (dcomp (dcomp (fun i => k (S i)) sigma) delta) a).
    { refine (proj1 (sat_ext _ _ _ _) Ea); intros i; symmetry.
      apply (dcomp_seq _ _ _ _ (dcomp_id_l sigma) (seq_refl delta)). }
    exact (proj1 (proj1 (proj2 (proj2 (Ht _ (k 0) Ea')))) _ _).
  - rewrite com_at_stuck by assumption.
    destruct (rstuck_nf (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
      (csubst (dcomp sigma delta) a)
      (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)))
      (eval n b (cat rho (S n)) delta sigma)) as [-> | (x & ->)];
      [left | right; eexists]; reflexivity.
Qed.

(** Where the composition is stuck and reads a boolean, its base and
    its tube on every face read it. *)
Lemma com_stuck_canon sigma x : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a -> x = ttrue \/ x = tfalse -> cnf c sigma x ->
  cnf cb sigma x /\
  forall e, In e (faces (csubst (dcomp sigma delta) a)) ->
    cnf (ctube t rho delta (face_stage e sigma) (dvar 0)) dvar x.
Proof.
  intros Er Ea Hx (m0 & H0); split.
  - destruct (base_nf sigma) as (xb & Hxb); enough (xb = x) by (subst; exact Hxb).
    destruct Hxb as (m1 & H1).
    pose proof (H0 (S (Nat.max m0 m1)) ltac:(lia)) as E0.
    rewrite com_at_stuck in E0 by assumption.
    apply (rnfo_nf _ _ Hx), (rstuck_canon _ _ _ _ _ _ Hx) in E0 as (Eb & _).
    pose proof (rnfo_le _ _ _ (base_le _ sigma) (H1 (Nat.max m0 m1) ltac:(lia))) as E1.
    congruence.
  - intros e He.
    destruct (tube_nf (face_stage e sigma) (dvar 0) (face_stage_sat _ _ He)) as (xe & Hxe).
    enough (xe = x) by (subst; exact Hxe).
    destruct Hxe as (m1 & H1).
    pose proof (H0 (S (Nat.max m0 m1)) ltac:(lia)) as E0.
    rewrite com_at_stuck in E0 by assumption.
    apply (rnfo_nf _ _ Hx), (rstuck_canon _ _ _ _ _ _ Hx) in E0 as (_ & Ef).
    pose proof (rnfo_le _ _ _ (proj1 (com_face_le _ sigma e)) (H1 (Nat.max m0 m1) ltac:(lia)))
      as E1.
    rewrite (Ef e He) in E1; congruence.
Qed.

(** So the tube reads that boolean at every later stage that satisfies
    the cofibration: the stage satisfies a face, and factors through
    its unifier. *)
Lemma com_stuck_hit sigma x : ~ Semantics.sat (dcomp sigma delta) a -> x = ttrue \/ x = tfalse ->
  (forall e, In e (faces (csubst (dcomp sigma delta) a)) ->
     cnf (ctube t rho delta (face_stage e sigma) (dvar 0)) dvar x) ->
  forall s y, Semantics.sat (dcomp (dcomp s sigma) delta) a ->
  cnf (ctube t rho delta (dcomp s sigma) y) dvar x.
Proof.
  intros Ea Hx Hf s y Hs.
  assert (Hs1 : Semantics.sat s (csubst (dcomp sigma delta) a)).
  { apply sat_csubst; refine (proj1 (sat_ext _ _ _ _) Hs); intros i.
    apply (dcomp_assoc_seq _ _ _ _ (seq_refl s)). }
  assert (D : decide [] (csubst (dcomp sigma delta) a) = false)
    by (destruct (decide _ _) eqn:D; [apply InstanceLaws.decide_csubst in D; contradiction
                                     | reflexivity]).
  destruct (faces_hit _ _ D Hs1) as (e & He & Hse).
  pose proof (tube_stable (face_stage e sigma) (dvar 0) (dscons y s) x (face_stage_sat _ _ He)
    Hx (Hf e He)) as H2.
  apply (evnf_ext (fun m => ctube t rho delta (dcomp (dscons y s) (face_stage e sigma)) y m dvar));
    [| exact H2].
  intros n; apply rnfo_rrel, ctube_seq; [exact G | | apply seq_refl].
  intros i; unfold face_stage, dcomp, dup; cbn [dscons].
  rewrite dsubst_comp; apply dsubst_ext; intros j; rewrite dsubst_dscons_shift.
  exact (face_mgu_factor e s (faces_proper _ _ He) Hse j).
Qed.

(** A stuck composition whose base and tube on every face read a
    boolean reads it. *)
Lemma com_stuck_back sigma x : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a -> x = ttrue \/ x = tfalse -> cnf cb sigma x ->
  (forall e, In e (faces (csubst (dcomp sigma delta) a)) ->
     cnf (ctube t rho delta (face_stage e sigma) (dvar 0)) dvar x) ->
  cnf c sigma x.
Proof.
  intros Er Ea Hx Hbx Hf.
  destruct (ev_forall (faces (csubst (dcomp sigma delta) a))
    (fun e n => rnfo (eval n t (venv dshift (venv sigma (cat rho (S n))))
                     (dup (dcomp sigma delta)) (dup (face_mgu e))) = Some x)) as (m1 & H1).
  { intros e He; destruct (Hf e He) as (m & Hm); exists m; intros m' Hm'.
    apply (rnfo_le _ _ _ (proj1 (com_face_le m' sigma e))), Hm, Hm'. }
  destruct Hbx as (m2 & H2).
  exists (S (Nat.max m1 m2)); intros [| m'] Hm'; [lia |].
  rewrite com_at_stuck by assumption.
  rewrite (rstuck_canon_back _ _ _ _ _ x Hx); [reflexivity | |].
  - apply (rnfo_le _ _ _ (base_le m' _)), H2; lia.
  - intros e He; apply H1; [lia | exact He].
Qed.

Lemma com_stable : cstable c.
Proof.
  intros sigma s x Hx H.
  assert (Sd : seq (dcomp (dcomp s sigma) delta) (dcomp s (dcomp sigma delta)))
    by (apply dcomp_assoc_seq, seq_refl).
  assert (Ds : forall q, dsubst (dcomp (dcomp s sigma) delta) q
                         = dsubst s (dsubst (dcomp sigma delta) q))
    by (intros q; rewrite (dsubst_seq _ _ q Sd); apply dsubst_dcomp).
  assert (Ss : Semantics.sat (dcomp sigma delta) a ->
               Semantics.sat (dcomp (dcomp s sigma) delta) a).
  { intros Ha; apply (sat_mono _ s) in Ha; refine (proj1 (sat_ext _ _ _ _) Ha).
    intros i; symmetry; apply Sd. }
  destruct (stage_cases (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - assert (Er' : dsubst (dcomp (dcomp s sigma) delta) r = dsubst (dcomp (dcomp s sigma) delta) r')
      by (rewrite !Ds, Er; reflexivity).
    apply (com_read_refl _ _ Er'), (proj2 base_bool _ s x Hx), (com_read_refl _ _ Er), H.
  - apply (com_read_tube _ _ Er Ea) in H.
    pose proof (tube_stable _ _ s _ Ea Hx H) as H1; rewrite <- Ds in H1.
    destruct (stage_cases (dcomp (dcomp s sigma) delta)) as [Er' | [(Er' & Ea') | (Er' & Ea')]].
    + apply (com_read_refl _ _ Er'), (tube_base _ _ (Ss Ea)); rewrite Er'; exact H1.
    + apply (com_read_tube _ _ Er' Ea'), H1.
    + exfalso; exact (Ea' (Ss Ea)).
  - destruct (com_stuck_canon _ _ Er Ea Hx H) as (Hbx & Hfx).
    pose proof (com_stuck_hit _ _ Ea Hx Hfx) as Hit.
    destruct (stage_cases (dcomp (dcomp s sigma) delta)) as [Er' | [(Er' & Ea') | (Er' & Ea')]].
    + apply (com_read_refl _ _ Er'), (proj2 base_bool _ s x Hx Hbx).
    + apply (com_read_tube _ _ Er' Ea'), Hit, Ea'.
    + apply (com_stuck_back _ _ Er' Ea' Hx (proj2 base_bool _ s x Hx Hbx)).
      intros e He.
      apply (evnf_ext (fun m => ctube t rho delta
               (dcomp (dcomp (fun i => dup (face_mgu e) (S i)) s) sigma) (dvar 0) m dvar)).
      * intros n; apply rnfo_rrel, ctube_seq; [exact G | | apply seq_refl].
        apply (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
      * apply Hit.
        refine (proj1 (sat_ext _ _ _ _) (face_stage_sat (dcomp s sigma) e He)); intros i.
        apply (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_assoc_seq _ _ _ _ (seq_refl _)))
                 (seq_refl delta)).
Qed.

End OneSide.
