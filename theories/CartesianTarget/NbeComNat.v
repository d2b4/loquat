(** One Kan composition at the natural numbers in C5's completeness
    model, on computations. At each stage it reads its base along a
    trivial direction, its tube at the target where its cofibration
    holds, and otherwise the stuck reading of NbeRcomNat.v over the
    normal forms of its base and of its tube at the consistent clauses
    of its cofibration ([com_nat_stuck]). A later stage that satisfies
    the cofibration factors through the unifier of one of its clauses,
    so the composition keeps the shape of what it reads at every later
    stage ([com_nat_stable]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeComRead.v at [bool], whose
    [com_stable] keeps a boolean where this keeps a numeral's
    constructors ([nsame]).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeStageCases.
From Loquat.CartesianTarget Require Export NbeRcomNat.
Import ListNotations.

(** * One composition *)

Section OneSide.

Variables (r r' : dim) (a : cof) (t b : tm) (rho : cenv) (delta : stage).
Hypotheses (G : cereg rho)
  (Hb : nat_rel (ceval b rho delta) (ceval b rho delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x))
  (Htb : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     nat_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).

Local Notation c := (ceval (com TNat r r' a t b) rho delta).
Local Notation cb := (ceval b rho delta).

Lemma com_nat_at_refl sigma n : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  c (S n) sigma = eval n b (cat rho (S n)) delta sigma.
Proof.
  intros E; unfold ceval; rewrite eval_com_nat; cbv zeta.
  rewrite E, (proj2 (dim_eqb_spec _ _) eq_refl); reflexivity.
Qed.

Lemma com_nat_at_tube sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
                    (dscons (dsubst (dcomp sigma delta) r') dvar).
Proof.
  intros Er Ea; unfold ceval; rewrite eval_com_nat; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  rewrite (proj2 (decide_csat _ _) Ea); reflexivity.
Qed.

Lemma com_nat_at_stuck sigma n : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a ->
  c (S n) sigma = rstuck_nat (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
    (csubst (dcomp sigma delta) a)
    (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)))
    (eval n b (cat rho (S n)) delta sigma).
Proof.
  intros Er Ea; unfold ceval; rewrite eval_com_nat; cbv zeta.
  destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction |].
  destruct (decide [] _) eqn:D; [apply decide_csat in D; contradiction |].
  reflexivity.
Qed.

Lemma com_nat_read_refl sigma x : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r' ->
  cnf c sigma x <-> cnf cb sigma x.
Proof.
  intros E; transitivity (evnf (fun n => c (S n) sigma) x); [apply evnf_succ |].
  symmetry; apply evnf_sandwich; intros n; rewrite com_nat_at_refl by exact E;
    [apply (base_le _ _ _ G) | unfold ceval; apply eval_le; [lia | apply env_le_refl]].
Qed.

Lemma com_nat_read_tube sigma x : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  Semantics.sat (dcomp sigma delta) a ->
  cnf c sigma x <-> cnf (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')) dvar x.
Proof.
  intros Er Ea; set (k := dscons (dsubst (dcomp sigma delta) r') dvar).
  transitivity (evnf (fun n => c (S n) sigma) x); [apply evnf_succ |].
  transitivity (evnf (fun n => ctube t rho delta (dcomp (fun i => k (S i)) sigma) (k 0) n dvar) x).
  { symmetry; apply evnf_sandwich; intros n; rewrite com_nat_at_tube by assumption;
      [apply (proj1 (com_tube_le n t rho delta sigma k G))
      | apply (proj2 (com_tube_le n t rho delta sigma k G))]. }
  split; apply evnf_ext; intros n; apply rnfo_rrel, ctube_seq; try exact G; try apply seq_refl.
  - apply dcomp_id_l.
  - apply seq_sym, dcomp_id_l.
Qed.

Lemma com_nat_rnfs m sigma : rnfs (c m sigma).
Proof.
  destruct m as [| n]; [left; reflexivity |].
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - rewrite com_nat_at_refl by exact Er.
    apply (rnfs_le (cb (S n) sigma)); [unfold ceval; apply eval_le; [lia | apply env_le_refl] |].
    exact (proj1 (proj1 (proj2 (proj2 Hb))) _ _).
  - set (k := dscons (dsubst (dcomp sigma delta) r') dvar).
    rewrite com_nat_at_tube by assumption.
    apply (rnfs_le _ _ (proj2 (com_tube_le n t rho delta sigma k G))).
    assert (Ea' : Semantics.sat (dcomp (dcomp (fun i => k (S i)) sigma) delta) a).
    { refine (proj1 (sat_ext _ _ _ _) Ea); intros i; symmetry.
      apply (dcomp_seq _ _ _ _ (dcomp_id_l sigma) (seq_refl delta)). }
    exact (proj1 (proj1 (proj2 (proj2 (Ht _ (k 0) Ea')))) _ _).
  - rewrite com_nat_at_stuck by assumption.
    destruct (rstuck_nat_nf (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
      (csubst (dcomp sigma delta) a)
      (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)))
      (eval n b (cat rho (S n)) delta sigma)) as [-> | (x & ->)];
      [left | right; eexists]; reflexivity.
Qed.

Lemma nat_base_nf sigma : exists x, cnf cb sigma x.
Proof. destruct (proj2 (proj2 (proj2 (proj2 Hb))) sigma) as (x & H & _); eauto. Qed.

Lemma nat_tube_nf sigma y : Semantics.sat (dcomp sigma delta) a ->
  exists x, cnf (ctube t rho delta sigma y) dvar x.
Proof. intros Ea; destruct (proj2 (proj2 (proj2 (proj2 (Ht sigma y Ea)))) dvar) as (x & H & _); eauto. Qed.

(** Where it is stuck, it reads [rcom_nat] of the normal forms of its
    base and of its tube at the consistent clauses. *)
Lemma com_nat_stuck sigma : dsubst (dcomp sigma delta) r <> dsubst (dcomp sigma delta) r' ->
  ~ Semantics.sat (dcomp sigma delta) a ->
  exists f xb X, cnf cb sigma xb /\
    (forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
       exists y, f C = Some y /\ cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar y) /\
    rcom_nat (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
      (csubst (dcomp sigma delta) a) f xb = Some X /\
    cnf c sigma X.
Proof.
  intros Er Ea; destruct (nat_base_nf sigma) as (xb & mb & Hbm).
  destruct (ev_forall (stuck_clauses (csubst (dcomp sigma delta) a)) (fun C n =>
    clause_ok C = true -> exists y,
    cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar y /\
    rnfo (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta))
            (face_mgu C)) = Some y)) as (m0 & H0).
  { intros C HC; destruct (clause_ok C) eqn:Ok; [| exists 0; intros; discriminate].
    destruct (nat_tube_nf (face_stage C sigma) (face_mgu C 0) (face_stage_sat _ _ _ _ HC Ok))
      as (y & m1 & H1).
    exists m1; intros n Hn _; exists y; split; [exists m1; exact H1 |].
    apply (rnfo_le _ _ (proj1 (com_tube_le n t rho delta sigma (face_mgu C) G)) y), H1; lia. }
  pose (M := Nat.max m0 mb).
  assert (HM : m0 <= M /\ mb <= M) by (unfold M; lia); clearbody M.
  set (f := fun C => rnfo (eval M t (venv dshift (venv sigma (cat rho (S M))))
                             (dup (dcomp sigma delta)) (face_mgu C))).
  assert (Hf : forall n, M <= n -> forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) ->
    clause_ok C = true ->
    rnfo (eval n t (venv dshift (venv sigma (cat rho (S n)))) (dup (dcomp sigma delta)) (face_mgu C))
      = f C).
  { intros n Hn C HC Ok; destruct (H0 n ltac:(lia) C HC Ok) as (y1 & C1 & E1).
    destruct (H0 M ltac:(lia) C HC Ok) as (y2 & C2 & E2).
    unfold f; rewrite E1, E2, (cnf_unique _ _ _ _ C1 C2); reflexivity. }
  assert (Eb : forall n, M <= n -> rnfo (eval n b (cat rho (S n)) delta sigma) = Some xb)
    by (intros n Hn; apply (rnfo_le _ _ (base_le _ _ _ G n sigma) xb), Hbm; lia).
  destruct (rcom_nat_some (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')
    (csubst (dcomp sigma delta) a) xb f) as (X & EX).
  { intros C HC Ok; destruct (H0 M ltac:(lia) C HC Ok) as (y & _ & E); unfold f; rewrite E; discriminate. }
  exists f, xb, X; split; [exists mb; exact Hbm |]; split; [| split; [exact EX |]].
  - intros C HC Ok; destruct (H0 M ltac:(lia) C HC Ok) as (y & Cy & E).
    exists y; split; [exact E | exact Cy].
  - exists (S M); intros [| n] Hn; [lia |].
    rewrite com_nat_at_stuck by assumption.
    rewrite (rstuck_nat_read _ _ _ _ _ xb f (Eb n ltac:(lia)) (Hf n ltac:(lia))), EX; reflexivity.
Qed.

(** The tube keeps its shape at later stages. *)
Lemma nat_tube_numeric sigma y s x : Semantics.sat (dcomp sigma delta) a ->
  cnf (ctube t rho delta sigma y) dvar x ->
  exists x', cnf (ctube t rho delta (dcomp s sigma) (dsubst s y)) dvar x' /\ nsame x x'.
Proof.
  intros Ea H; destruct (Ht sigma y Ea) as (R & _ & (_ & St & _) & _).
  destruct (St dvar s x H) as (x' & H1 & Hx); exists x'; split; [| exact Hx].
  apply (evnf_ext (fun m => ctube t rho delta sigma y m s));
    [| exact (cnf_seq _ _ _ _ R (dcomp_id_r s) H1)].
  intros n; apply rnfo_rrel, ctube_stage, G.
Qed.

(** Where the cofibration holds, the tube at the source reads what the
    base reads. *)
Lemma nat_tube_base sigma x : Semantics.sat (dcomp sigma delta) a ->
  cnf (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) dvar x -> cnf cb sigma x.
Proof.
  intros Ea H; destruct (Htb sigma Ea) as (_ & _ & _ & _ & N).
  destruct (N dvar) as (y & H1 & H2); rewrite (cnf_unique _ _ _ _ H H1).
  exact (cnf_unshift _ _ _ (proj1 Hb) H2).
Qed.

(** Where it is stuck, the tube at every later stage that satisfies the
    cofibration has the constructors that the tube has at every
    consistent clause. *)
Lemma com_nat_hit sigma x : ~ Semantics.sat (dcomp sigma delta) a ->
  (forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
     exists y, cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar y /\ nsame x y) ->
  forall s y, Semantics.sat (dcomp (dcomp s sigma) delta) a ->
  exists y', cnf (ctube t rho delta (dcomp s sigma) y) dvar y' /\ nsame x y'.
Proof.
  intros Ea Hf s y Hs.
  assert (Hs1 : Semantics.sat s (csubst (dcomp sigma delta) a)).
  { apply sat_csubst; refine (proj1 (sat_ext _ _ _ _) Hs); intros i.
    apply (dcomp_assoc_seq _ _ _ _ (seq_refl s)). }
  assert (D : decide [] (csubst (dcomp sigma delta) a) = false)
    by (destruct (decide _ _) eqn:D; [apply decide_csat in D; contradiction | reflexivity]).
  destruct (clauses_hit _ s y D Hs1) as (C & HC & Ok & Hsc).
  destruct (Hf C HC Ok) as (yc & Hyc & Nc).
  destruct (nat_tube_numeric (face_stage C sigma) (face_mgu C 0) (dscons y s) yc
    (face_stage_sat _ _ _ _ HC Ok) Hyc) as (y' & H2 & N2).
  exists y'; split; [| exact (nsame_trans _ _ _ Nc N2)].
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

(** So a composition at [nat] keeps its shape at later stages. *)
Lemma com_nat_stable sigma s x : cnf c sigma x -> exists x', cnf c (dcomp s sigma) x' /\ nsame x x'.
Proof.
  intros H.
  assert (Sd : seq (dcomp (dcomp s sigma) delta) (dcomp s (dcomp sigma delta)))
    by (apply dcomp_assoc_seq, seq_refl).
  assert (Ds : forall q, dsubst (dcomp (dcomp s sigma) delta) q
                         = dsubst s (dsubst (dcomp sigma delta) q))
    by (intros q; rewrite (dsubst_seq _ _ q Sd); apply dsubst_dcomp).
  assert (Ss : Semantics.sat (dcomp sigma delta) a ->
               Semantics.sat (dcomp (dcomp s sigma) delta) a).
  { intros Ha; apply (sat_mono _ s) in Ha; refine (proj1 (sat_ext _ _ _ _) Ha).
    intros i; symmetry; apply Sd. }
  pose proof (proj1 (proj2 (proj1 (proj2 (proj2 Hb))))) as Nb.
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - assert (Er' : dsubst (dcomp (dcomp s sigma) delta) r = dsubst (dcomp (dcomp s sigma) delta) r')
      by (rewrite !Ds, Er; reflexivity).
    apply (com_nat_read_refl _ _ Er) in H.
    destruct (Nb sigma s x H) as (x' & H' & N).
    exists x'; split; [apply (com_nat_read_refl _ _ Er'), H' | exact N].
  - apply (com_nat_read_tube _ _ Er Ea) in H.
    destruct (nat_tube_numeric _ _ s _ Ea H) as (x' & H1 & N); rewrite <- Ds in H1.
    exists x'; split; [| exact N].
    destruct (stage_cases r r' a (dcomp (dcomp s sigma) delta)) as [Er' | [(Er' & Ea') | (Er' & Ea')]].
    + apply (com_nat_read_refl _ _ Er'), (nat_tube_base _ _ (Ss Ea)); rewrite Er'; exact H1.
    + apply (com_nat_read_tube _ _ Er' Ea'), H1.
    + exfalso; exact (Ea' (Ss Ea)).
  - destruct (com_nat_stuck _ Er Ea) as (f & xb & X & Hxb & Hf & EX & HX).
    rewrite <- (cnf_unique _ _ _ _ H HX) in EX; clear X HX.
    destruct (rcom_nat_shape _ _ _ _ _ _ EX) as (Nxb & Nf).
    assert (Hfx : forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
      exists y, cnf (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) dvar y /\ nsame x y)
      by (intros C HC Ok; destruct (Hf C HC Ok) as (y & Ey & Cy);
          exists y; split; [exact Cy | exact (Nf C y HC Ok Ey)]).
    pose proof (com_nat_hit _ _ Ea Hfx) as Hit.
    destruct (Nb sigma s xb Hxb) as (xb' & Hxb' & Nb').
    destruct (stage_cases r r' a (dcomp (dcomp s sigma) delta)) as [Er' | [(Er' & Ea') | (Er' & Ea')]].
    + exists xb'; split; [apply (com_nat_read_refl _ _ Er'), Hxb' | exact (nsame_trans _ _ _ Nxb Nb')].
    + destruct (Hit s (dsubst (dcomp (dcomp s sigma) delta) r') Ea') as (y' & Hy' & Ny').
      exists y'; split; [apply (com_nat_read_tube _ _ Er' Ea'), Hy' | exact Ny'].
    + destruct (com_nat_stuck _ Er' Ea') as (f' & xb2 & X' & Hxb2 & Hf' & EX' & HX').
      exists X'; split; [exact HX' |].
      rewrite (cnf_unique _ _ _ _ Hxb2 Hxb') in EX'.
      refine (rcom_nat_keep _ _ _ x f' xb' X' (nsame_trans _ _ _ Nxb Nb') _ EX').
      intros C y HC Ok Ey; destruct (Hf' C HC Ok) as (y2 & Ey2 & Cy2); rewrite Ey in Ey2.
      injection Ey2 as <-.
      destruct (Hit (dcomp (fun i => face_mgu C (S i)) s) (face_mgu C 0)) as (y3 & Cy3 & N3).
      { refine (proj1 (sat_ext _ _ _ _) (face_stage_sat a delta (dcomp s sigma) C HC Ok)); intros i.
        apply (dcomp_seq _ _ _ _ (seq_sym _ _ (dcomp_assoc_seq _ _ _ _ (seq_refl _)))
                 (seq_refl delta)). }
      enough (E : y = y3) by (rewrite E; exact N3).
      apply (cnf_unique _ _ _ _ Cy2).
      apply (evnf_ext (fun m => ctube t rho delta
               (dcomp (dcomp (fun i => face_mgu C (S i)) s) sigma) (face_mgu C 0) m dvar));
        [| exact Cy3].
      intros n; apply rnfo_rrel, ctube_seq; [exact G | | apply seq_refl].
      apply (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
Qed.

End OneSide.
