(** One Kan composition at [bool] in C5's completeness model, on
    computations: at each stage it reads its base along a trivial
    direction, its tube at the target where its cofibration holds, and
    otherwise the boolean of its base when the base and the tube at
    every consistent clause read it, or else a neutral [com]; it reads
    only normal forms, and stably, when its base and its tube behave as
    booleans and agree at the source where the cofibration holds, since
    a later stage that satisfies the cofibration factors through the
    unifier of one of its clauses. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeComRead.v
    (CartesianUniverses), whose header gives the sources.
    Departures: C5's stuck composition reads its tube at the
    consistent clauses of its shifted canonical cofibration, at each
    clause's unifier (NbeStageCases.v), where C4's read it on the faces;
    so it reads alike from tubes that agree there ([rstuck_ext], for
    C4's StageLaws.v's), and [rstuck_nf] is stated here.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export NbeComStage.
From Loquat.CartesianTarget Require Import NbeNeIf NbeStageCases.
Import ListNotations.

(** A stuck composition at [bool] reads nothing or a normal form. *)
Lemma rstuck_nf r r' a t b : rstuck r r' a t b = RBot \/ exists x, rstuck r r' a t b = RNf x.
Proof.
  unfold rstuck; cbv zeta; destruct (rnfo b); [| left; reflexivity].
  destruct (_ && _); [right; eexists; reflexivity |].
  destruct (rcom_stuck _ _ _ _ _ _); [right; eexists | left]; reflexivity.
Qed.

(** A stuck composition at [bool] reads only the normal forms of its
    base and of its tube at the consistent clauses (RenLaws.v's
    [rsys_ext] and [sys_forall_ext] ask them at every clause). *)
Lemma rsys_ext_ok Cs f f' : (forall C, In C Cs -> clause_ok C = true -> f C = f' C) ->
  rsys Cs f = rsys Cs f'.
Proof.
  induction Cs as [| C Cs IH]; intros H; [reflexivity |]; simpl.
  rewrite IH by (intros D HD; apply H; right; exact HD).
  destruct (clause_ok C) eqn:Ok; [rewrite (H C (or_introl eq_refl) Ok) |]; reflexivity.
Qed.

Lemma sys_forall_ext_ok Cs f f' p : (forall C, In C Cs -> clause_ok C = true -> f C = f' C) ->
  sys_forall Cs f p = sys_forall Cs f' p.
Proof.
  unfold sys_forall; induction Cs as [| C Cs IH]; intros H; [reflexivity |]; simpl.
  rewrite IH by (intros D HD; apply H; right; exact HD).
  destruct (clause_ok C) eqn:Ok; [rewrite (H C (or_introl eq_refl) Ok) |]; reflexivity.
Qed.

Lemma rstuck_ext r r' a t t' b b' : rnfo b = rnfo b' ->
  (forall C, In C (stuck_clauses a) -> clause_ok C = true ->
     rnfo (t (face_mgu C)) = rnfo (t' (face_mgu C))) ->
  rstuck r r' a t b = rstuck r r' a t' b'.
Proof.
  intros Hb Ht; unfold rstuck, rcom_stuck; cbv zeta; rewrite Hb.
  destruct (rnfo b') as [bn |]; [| reflexivity].
  rewrite (rsys_ext_ok _ _ _ Ht), (sys_forall_ext_ok _ _ _ _ Ht); reflexivity.
Qed.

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
  rewrite (proj2 (decide_csat _ _) Ea); reflexivity.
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
  destruct (decide [] _) eqn:D; [apply decide_csat in D; contradiction |].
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

Lemma com_face_le n sigma C :
  rle (ctube t rho delta (face_stage C sigma) (face_mgu C 0) n dvar)
    (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)) (face_mgu C)) /\
  rle (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)) (face_mgu C))
    (ctube t rho delta (face_stage C sigma) (face_mgu C 0) (S n) dvar).
Proof. exact (com_tube_le n t rho delta sigma (face_mgu C) G). Qed.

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
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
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
  forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
    cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar x.
Proof.
  intros Er Ea Hx (m0 & H0); split.
  - destruct (base_nf sigma) as (xb & Hxb); enough (xb = x) by (subst; exact Hxb).
    destruct Hxb as (m1 & H1).
    pose proof (H0 (S (Nat.max m0 m1)) ltac:(lia)) as E0.
    rewrite com_at_stuck in E0 by assumption.
    apply (rnfo_nf _ _ Hx), (rstuck_canon _ _ _ _ _ _ Hx) in E0 as (Eb & _).
    pose proof (rnfo_le _ _ (base_le _ sigma) _ (H1 (Nat.max m0 m1) ltac:(lia))) as E1.
    congruence.
  - intros C HC Ok.
    destruct (tube_nf (face_stage C sigma) (face_mgu C 0) (face_stage_sat _ _ _ _ HC Ok)) as (xe & Hxe).
    enough (xe = x) by (subst; exact Hxe).
    destruct Hxe as (m1 & H1).
    pose proof (H0 (S (Nat.max m0 m1)) ltac:(lia)) as E0.
    rewrite com_at_stuck in E0 by assumption.
    apply (rnfo_nf _ _ Hx), (rstuck_canon _ _ _ _ _ _ Hx) in E0 as (_ & Ef).
    pose proof (rnfo_le _ _ (proj1 (com_face_le _ sigma C)) _ (H1 (Nat.max m0 m1) ltac:(lia)))
      as E1.
    rewrite (Ef C HC Ok) in E1; congruence.
Qed.

(** So the tube reads that boolean at every later stage that satisfies
    the cofibration: the stage satisfies a face, and factors through
    its unifier. *)
Lemma com_stuck_hit sigma x : ~ Semantics.sat (dcomp sigma delta) a -> x = ttrue \/ x = tfalse ->
  (forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
     cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar x) ->
  forall s y, Semantics.sat (dcomp (dcomp s sigma) delta) a ->
  cnf (ctube t rho delta (dcomp s sigma) y) dvar x.
Proof.
  intros Ea Hx Hf s y Hs.
  assert (Hs1 : Semantics.sat s (csubst (dcomp sigma delta) a)).
  { apply sat_csubst; refine (proj1 (sat_ext _ _ _ _) Hs); intros i.
    apply (dcomp_assoc_seq _ _ _ _ (seq_refl s)). }
  assert (D : decide [] (csubst (dcomp sigma delta) a) = false)
    by (destruct (decide _ _) eqn:D; [apply decide_csat in D; contradiction
                                     | reflexivity]).
  destruct (clauses_hit _ s y D Hs1) as (C & HC & Ok & Hsc).
  pose proof (tube_stable (face_stage C sigma) (face_mgu C 0) (dscons y s) x
    (face_stage_sat _ _ _ _ HC Ok) Hx (Hf C HC Ok)) as H2.
  assert (Ey : dsubst (dscons y s) (face_mgu C 0) = y)
    by exact (face_mgu_factor C (dscons y s) (dvar 0) Ok Hsc).
  rewrite Ey in H2.
  apply (evnf_ext (fun m => ctube t rho delta (dcomp (dscons y s) (face_stage C sigma)) y m dvar));
    [| exact H2].
  intros n; apply rnfo_rrel, ctube_seq; [exact G | | apply seq_refl].
  intros i; unfold face_stage, dcomp.
  rewrite dsubst_comp; apply dsubst_ext; intros j.
  exact (face_mgu_factor C (dscons y s) (dvar (S j)) Ok Hsc).
Qed.

(** A stuck composition whose base and tube on every face read a
    boolean reads it. *)
Lemma com_stuck_back sigma x : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a -> x = ttrue \/ x = tfalse -> cnf cb sigma x ->
  (forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
     cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar x) ->
  cnf c sigma x.
Proof.
  intros Er Ea Hx Hbx Hf.
  destruct (ev_forall (stuck_clauses (csubst (dcomp sigma delta) a))
    (fun C n => clause_ok C = true -> rnfo (eval n t (venv dshift (venv sigma (cat rho (S n))))
                     (dup (dcomp sigma delta)) (face_mgu C)) = Some x)) as (m1 & H1).
  { intros C HC; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (Hf C HC Ok) as (m & Hm); exists m; intros m' Hm' _.
    apply (rnfo_le _ _ (proj1 (com_face_le m' sigma C)) x), Hm, Hm'. }
  destruct Hbx as (m2 & H2).
  exists (S (Nat.max m1 m2)); intros [| m'] Hm'; [lia |].
  rewrite com_at_stuck by assumption.
  rewrite (rstuck_canon_back _ _ _ _ _ x Hx); [reflexivity | |].
  - apply (rnfo_le _ _ (base_le m' _) x), H2; lia.
  - intros C HC Ok; apply H1; [lia | exact HC | exact Ok].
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
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - assert (Er' : dsubst (dcomp (dcomp s sigma) delta) r = dsubst (dcomp (dcomp s sigma) delta) r')
      by (rewrite !Ds, Er; reflexivity).
    apply (com_read_refl _ _ Er'), (proj2 base_bool _ s x Hx), (com_read_refl _ _ Er), H.
  - apply (com_read_tube _ _ Er Ea) in H.
    pose proof (tube_stable _ _ s _ Ea Hx H) as H1; rewrite <- Ds in H1.
    destruct (stage_cases r r' a (dcomp (dcomp s sigma) delta)) as [Er' | [(Er' & Ea') | (Er' & Ea')]].
    + apply (com_read_refl _ _ Er'), (tube_base _ _ (Ss Ea)); rewrite Er'; exact H1.
    + apply (com_read_tube _ _ Er' Ea'), H1.
    + exfalso; exact (Ea' (Ss Ea)).
  - destruct (com_stuck_canon _ _ Er Ea Hx H) as (Hbx & Hfx).
    pose proof (com_stuck_hit _ _ Ea Hx Hfx) as Hit.
    destruct (stage_cases r r' a (dcomp (dcomp s sigma) delta)) as [Er' | [(Er' & Ea') | (Er' & Ea')]].
    + apply (com_read_refl _ _ Er'), (proj2 base_bool _ s x Hx Hbx).
    + apply (com_read_tube _ _ Er' Ea'), Hit, Ea'.
    + apply (com_stuck_back _ _ Er' Ea' Hx (proj2 base_bool _ s x Hx Hbx)).
      intros C HC Ok.
      apply (evnf_ext (fun m => ctube t rho delta
               (dcomp (dcomp (fun i => face_mgu C (S i)) s) sigma) (face_mgu C 0) m dvar)).
      * intros n; apply rnfo_rrel, ctube_seq; [exact G | | apply seq_refl].
        apply (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
      * apply Hit.
        refine (proj1 (sat_ext _ _ _ _) (face_stage_sat a delta (dcomp s sigma) C HC Ok)); intros i.
        apply (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_assoc_seq _ _ _ _ (seq_refl _)))
                 (seq_refl delta)).
Qed.

End OneSide.
