(** Where the cofibration of the pair a composition at an identity type
    reads holds, in C5's completeness model. Composition at
    [TId A a0 a1] reads at a stage [σ] its base along a trivial
    direction, its tube at the target on the cofibration, and otherwise
    the pair of [vidcof]'s cofibration (NbeComId.v); [vidcof]'s
    cofibration holds at [s] along a trivial direction where the base's
    does, or at a consistent clause of the cofibration where the tube's
    does ([sat_vidcof]). So where the composition reads at [σ] a pair
    whose cofibration holds at [s], it reads at [s ∘ σ] its base along a
    trivial direction there, and otherwise, on the cofibration, its tube
    at the target, a pair whose cofibration holds at the identity stage
    ([id_left_at]), since the base and the tube keep their heads and
    the tube at the source reads the base's pairs, as the premises of
    the Kan predicate give them. The first half of the left end of
    composition at identity types, part (I3c) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSumStab.v, whose
    [stab_part_later] takes the same cases for an injection at a sum;
    here a pair's cofibration is tracked through them.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeIdHead NbeComId NbeStageCases NbeKanIcomPrem NbeShiftSumId NbeCperStat NbeSumHead NbeKanIdLaws.

(** * The cofibration [vidcof] reads *)

Lemma sat_vidcof s r r' Cs T cb : Semantics.sat s (vidcof r r' Cs T cb) ->
  (dsubst s r = dsubst s r' /\ Semantics.sat s cb) \/
  exists C c p, In C Cs /\ clause_ok C = true /\ T (dcomp dvar (face_mgu C)) = RIdPair c p /\
    Semantics.sat (dscons (dsubst s r') s) (conj C) /\ Semantics.sat (dscons (dsubst s r') s) c.
Proof.
  assert (E : forall x, Semantics.sat s (csubst (dscons r' dvar) x) <->
                        Semantics.sat (dscons (dsubst s r') s) x).
  { intros x; rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros [| n]; reflexivity. }
  unfold vidcof; induction Cs as [| C Cs IH]; cbn [fold_right].
  - intros [H1 H2]; left; split; assumption.
  - intros H.
    assert (F : Semantics.sat s (fold_right (fun C rest => if clause_ok C then
          match T (dcomp dvar (face_mgu C)) with
          | RIdPair c _ => cor (cand (csubst (dscons r' dvar) (conj C)) (csubst (dscons r' dvar) c)) rest
          | _ => rest end else rest) (cand (ceq r r') cb) Cs) ->
      (dsubst s r = dsubst s r' /\ Semantics.sat s cb) \/
      exists C0 c p, In C0 (C :: Cs) /\ clause_ok C0 = true /\ T (dcomp dvar (face_mgu C0)) = RIdPair c p /\
        Semantics.sat (dscons (dsubst s r') s) (conj C0) /\ Semantics.sat (dscons (dsubst s r') s) c).
    { intros H'; destruct (IH H') as [L | (C' & c & p & HI & HO & HT & H1 & H2)]; [left; exact L |].
      right; exists C', c, p; split; [right; exact HI | auto]. }
    destruct (clause_ok C) eqn:Ok; [| exact (F H)].
    destruct (T (dcomp dvar (face_mgu C))) eqn:ET; try exact (F H).
    destruct H as [(H1 & H2) | H]; [| exact (F H)].
    right; exists C, c, r0; split; [left; reflexivity |].
    split; [exact Ok | split; [exact ET | split; apply E; assumption]].
Qed.

(** [vcom_id] reads a pair only where the base reads one and the tube
    reads one at every consistent clause, and the pair's cofibration is
    [vidcof]'s. *)
Lemma vcom_id_ridpair_inv n A a0 a1 rho d r r' a T w cf p :
  vcom_id n A a0 a1 rho d r r' a T w = RIdPair cf p ->
  exists n' cb q, n = S n' /\ w dvar = RIdPair cb q /\
    clauses_forall (stuck_clauses a) T is_ridpair = true /\ cf = vidcof r r' (stuck_clauses a) T cb.
Proof.
  destruct n as [| n]; [discriminate |]; intros H; cbn [vcom_id] in H.
  destruct (w dvar) eqn:Ew;
    try (solve [discriminate H | repeat match type of H with context [match ?x with _ => _ end] =>
                         destruct x; try discriminate end]).
  revert H; destruct (clauses_forall (nf (cshift (ccanon a))) T is_ridpair) eqn:Ec; intros H.
  - injection H as <- _; exists n, c, r0; repeat split; assumption.
  - repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate end.
Qed.


(** The tube at a consistent clause, read as a pair where [vcom_id]
    reads it, is a pair with that cofibration at the clause's stage. *)
Lemma tube_clause_cidp_inv t rho delta sigma C n cf p : cereg rho ->
  ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)) n
    (dcomp dvar (face_mgu C)) = RIdPair cf p ->
  cidp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) cf.
Proof.
  intros G H.
  pose proof ((proj2 (creg_eval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta))
    (cereg_shift _ _ (cereg_shift _ _ G)))) n _ _ (dcomp_id_l (face_mgu C))) as R1.
  rewrite H in R1.
  destruct (ceval t (cenv_shift dshift (cenv_shift sigma rho)) (dup (dcomp sigma delta)) n (face_mgu C))
    as [| | | | | | | | | | cf1 p1 |] eqn:E1; cbn [rrel] in R1; try contradiction.
  destruct R1 as (<- & _).
  assert (L1 : rle (RIdPair cf p1) (ctube t rho delta (face_stage C sigma) (face_mgu C 0) (S n) dvar)).
  { rewrite <- E1; refine (rle_trans _ _ _ _ (proj2 (com_tube_le n t rho delta sigma (face_mgu C) G))); unfold ceval.
    apply (proj1 (fuel_mono n n (le_n n))); [| apply seq_refl].
    exact (env_le_venv dshift _ _ (env_le_venv sigma _ _ (cat_le rho n (S n) G (le_S _ _ (le_n n))))). }
  destruct (ridpair_head_le rle_order _ _ _ L1) as (p2 & E2); exists (S n), p2; exact E2.
Qed.

(** * Where the pair's cofibration holds *)

Section IdLeft.

Variables (l : nat) (A X' : ty) (a0 a1 : tm) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta : stage).
(** The premises of the Kan predicate at the identity type. *)
Hypotheses (G : cereg rho)
  (P : ckan_prem l (TId A a0 a1) X' rho rho' delta r r1 r' r1' a a' t t' b b').

Let L := ceval (com (TId A a0 a1) r r' a t b) rho delta.
Let Wc := ceval b rho delta.

(** The base and the tube on the cofibration keep their heads, and the
    tube at the source reads the base's pairs, with their
    cofibrations. *)
Lemma id_left_base sigma : cstab (comp_shift sigma Wc).
Proof.
  destruct P as (_ & _ & _ & _ & PB & _).
  exact (cper_id_cstab _ _ _ _ _ _ _ (cereg_shift _ _ G) (cper_shift _ _ _ _ _ sigma G PB)).
Qed.

Lemma id_left_tube_stab sigma x : Semantics.sat (dcomp sigma delta) a -> cstab (ctube t rho delta sigma x).
Proof.
  intros Hs; destruct P as (_ & _ & _ & _ & _ & PT & _).
  exact (cper_id_cstab _ _ _ _ _ _ _ (cereg_shift _ _ G) (PT sigma x Hs)).
Qed.

Lemma id_left_tube_base sigma cf : Semantics.sat (dcomp sigma delta) a ->
  cidp (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) cf ->
  exists cf', cidp (comp_shift sigma Wc) cf' /\ cof_iff cf cf'.
Proof.
  intros Hs X; destruct P as (_ & _ & _ & _ & _ & _ & PTB).
  pose proof (PTB sigma Hs) as H.
  destruct (cper_reg _ _ _ _ _ H) as (R1 & R2).
  assert (X1 : cidp (cren (fun n => n) (comp_shift dvar (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)))) cf)
    by exact (cidp_ext _ _ _ (comp_eq_sym _ _ (comp_eq_ren_id_dvar _ R1)) X).
  assert (M1 : cmono (cren (fun n => n) (comp_shift dvar (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)))))
    by exact (proj1 (creg_ren _ _ (creg_shift _ _ R1))).
  destruct (proj1 (cper_id_elim _ _ _ _ _ _ _ (cereg_shift _ _ G) H) (fun n => n) dvar)
    as (_ & _ & [(cf1 & cf2 & Y1 & Y2 & E & _) | (e & N1 & _)]).
  - rewrite (cidp_unique _ M1 _ _ Y1 X1) in E.
    exists cf2; split; [exact (cidp_ext _ _ _ (comp_eq_ren_id_dvar _ R2) Y2) | exact E].
  - exfalso; exact (cidp_cneut _ M1 _ _ X1 (cneut_id_cneut _ _ N1)).
Qed.

(** On the cofibration and along a direction not trivial, the
    composition reads its tube at the target. *)
Lemma id_left_read_tube sigma :
  dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
  decide nil (csubst (dcomp sigma delta) a) = true ->
  rcof (fun m => L m sigma) (fun m => ctube t rho delta sigma (dsubst (dcomp sigma delta) r') m dvar).
Proof.
  intros Hr Ha.
  assert (Gs : cereg (cenv_shift sigma rho)) by (apply cereg_shift, G).
  set (y := dsubst (dcomp sigma delta) r'); set (E := cenv_shift dshift (cenv_shift sigma rho)).
  assert (GE : cereg E) by (apply cereg_shift, Gs).
  assert (Q : comp_eq (comp_shift (dscons y dvar) (ceval t E (dup (dcomp sigma delta))))
                (ctube t rho delta sigma y)).
  { apply (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ GE)), comp_eq_eval.
    - exact (ceenv_trans _ _ _ (ceenv_shift_comp _ _ _ Gs) (ceenv_shift_seq _ _ _ Gs (dshift_seq y dvar))).
    - exact (seq_sim_cons y _ _ _ (dcomp_id_l _)). }
  refine (rcof_trans _ _ _ (rcof_com_id_tube A a0 a1 r r' a t b rho delta sigma G Hr Ha) _).
  refine (rcof_trans _ (fun m => ceval t E (dup (dcomp sigma delta)) m (dcomp dvar (dscons y dvar))) _ _ _).
  - pose proof (creg_eval t E (dup (dcomp sigma delta)) GE) as (_ & Rt).
    split; intros m; exists m;
      [exact (proj1 (rrel_req _ _ (Rt m _ _ (seq_sym _ _ (dcomp_id_l _)))))
      | exact (proj1 (rrel_req _ _ (Rt m _ _ (dcomp_id_l _))))].
  - apply rcof_req; intros m; exact (Q m dvar).
Qed.

(** Where the composition reads at [σ] a pair whose cofibration holds at
    [s], at [s ∘ σ] it reads its base along a trivial direction, and
    otherwise, on the cofibration, its tube at the target; either is a
    pair whose cofibration holds at the identity stage. By cases at
    [σ]: along a trivial direction the base's pair persists; on the
    cofibration the tube's; and otherwise the pair's cofibration is
    [vidcof]'s, whose disjuncts at [s] give a trivial direction where
    the base's cofibration holds, or a consistent clause of the
    cofibration where the tube's does. *)
Lemma id_left_at sigma s cf : cidp (comp_shift sigma L) cf -> Semantics.sat s cf ->
  (dsubst (dcomp (dcomp s sigma) delta) r = dsubst (dcomp (dcomp s sigma) delta) r' /\
   exists cf', cidp (comp_shift (dcomp s sigma) Wc) cf' /\ Semantics.sat dvar cf') \/
  (dsubst (dcomp (dcomp s sigma) delta) r <> dsubst (dcomp (dcomp s sigma) delta) r' /\
   Semantics.sat (dcomp (dcomp s sigma) delta) a /\
   exists cf', cidp (ctube t rho delta (dcomp s sigma) (dsubst (dcomp (dcomp s sigma) delta) r')) cf' /\
     Semantics.sat dvar cf').
Proof.
  intros X0 Hs.
  assert (RW : creg Wc) by apply creg_eval, G.
  assert (RL : creg L) by apply creg_eval, G.
  assert (Er : forall x, dsubst (dcomp (dcomp s sigma) delta) x = dsubst s (dsubst (dcomp sigma delta) x))
    by (intros x; apply dsubst_dcomp2).
  assert (Sd : forall cf0 tau, Semantics.sat tau cf0 -> Semantics.sat dvar (csubst tau cf0)).
  { intros cf0 tau H; apply Semantics.sat_csubst; refine (proj1 (Semantics.sat_ext _ _ _ _) H).
    intros n; symmetry; apply dsubst_id. }
  (* The base's pair persists. *)
  assert (BP : forall cb, cidp (comp_shift sigma Wc) cb -> Semantics.sat s cb ->
     exists cf', cidp (comp_shift (dcomp s sigma) Wc) cf' /\ Semantics.sat dvar cf').
  { intros cb Xb Sb; destruct (proj2 (proj2 (id_left_base sigma s)) cb Xb) as (cf2 & X2 & E2).
    exists cf2; split; [exact (cidp_shift_comp s sigma Wc cf2 RW X2) | apply E2, Sd, Sb]. }
  (* At [s ∘ σ] on the cofibration, the tube's pair at the target. *)
  assert (FIN : Semantics.sat (dcomp (dcomp s sigma) delta) a ->
     (exists cf', cidp (ctube t rho delta (dcomp s sigma) (dsubst (dcomp (dcomp s sigma) delta) r')) cf' /\
        Semantics.sat dvar cf') ->
     (dsubst (dcomp (dcomp s sigma) delta) r = dsubst (dcomp (dcomp s sigma) delta) r' /\
      exists cf', cidp (comp_shift (dcomp s sigma) Wc) cf' /\ Semantics.sat dvar cf') \/
     (dsubst (dcomp (dcomp s sigma) delta) r <> dsubst (dcomp (dcomp s sigma) delta) r' /\
      Semantics.sat (dcomp (dcomp s sigma) delta) a /\
      exists cf', cidp (ctube t rho delta (dcomp s sigma) (dsubst (dcomp (dcomp s sigma) delta) r')) cf' /\
        Semantics.sat dvar cf')).
  { intros Ha2 (cf2 & X2 & S2).
    destruct (dim_eqb (dsubst (dcomp (dcomp s sigma) delta) r) (dsubst (dcomp (dcomp s sigma) delta) r')) eqn:Q.
    - apply dim_eqb_spec in Q; left; split; [exact Q |].
      rewrite <- Q in X2; destruct (id_left_tube_base _ _ Ha2 X2) as (cf3 & X3 & I3).
      exists cf3; split; [exact X3 | apply I3, S2].
    - right; split; [intros E; apply dim_eqb_spec in E; rewrite E in Q; discriminate |].
      split; [exact Ha2 | exists cf2; split; assumption]. }
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Hr.
  - (* the base *)
    pose proof (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id L sigma RL))
                  (rcof_com_id_base A a0 a1 r r' a t b rho delta sigma G Hr)) as R1.
    destruct (proj1 (cid_heads_rcof _ _ R1) cf X0) as (cb & Xb & Ib).
    left; split; [apply dim_eqb_spec in Hr; rewrite !Er, Hr; reflexivity |].
    exact (BP cb Xb (proj1 (Ib s) Hs)).
  - destruct (decide nil (csubst (dcomp sigma delta) a)) eqn:Ha.
    + (* the tube at the target *)
      set (y := dsubst (dcomp sigma delta) r').
      pose proof (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id L sigma RL)) (id_left_read_tube sigma Hr Ha)) as R1.
      destruct (proj1 (cid_heads_rcof _ _ R1) cf X0) as (cf1 & Xt & It).
      destruct (proj2 (proj2 (id_left_tube_stab sigma y (proj1 (decide_csat _ _) Ha) s)) cf1 Xt) as (cf2 & X2 & E2).
      apply FIN; [apply (proj1 (sat_later_iff s sigma delta a)), decide_csat, decide_dcomp, Ha |].
      exists cf2; split; [| apply E2, Sd, (proj1 (It s) Hs)].
      refine (cidp_rrel _ _ _ _ X2); intros m.
      eapply rrel_trans; [apply ctube_stage, G |].
      rewrite Er, dsubst_dcomp, dsubst_id.
      exact (ctube_seq t rho delta _ _ _ m G (dcomp_seq _ _ _ _ (dcomp_id_l s) (seq_refl sigma)) _ _ (seq_refl dvar)).
    + (* the pair [vcom_id] reads *)
      destruct X0 as (m & p & Hm).
      pose proof (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id L sigma RL))
                    (rcof_com_id_off A a0 a1 r r' a t b rho delta sigma G Hr Ha)) as R2.
      destruct (proj1 R2 m) as (m' & Hle); rewrite Hm in Hle.
      destruct (ridpair_head_le rle_order _ _ _ Hle) as (p' & Eg); cbv beta in Eg.
      destruct (vcom_id_ridpair_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Eg) as (n' & cb & q & -> & Hw & HC & ->).
      assert (Xb : cidp (comp_shift sigma Wc) cb) by (exists (S n'), q; exact Hw).
      destruct (sat_vidcof _ _ _ _ _ _ Hs) as [(Edim & Scb) | (C & c & p0 & HIn & Ok & HT & Hc1 & Hc2)].
      * left; split; [rewrite !Er; exact Edim | exact (BP cb Xb Scb)].
      * set (y := dsubst s (dsubst (dcomp sigma delta) r')) in *.
        pose proof (tube_clause_cidp_inv t rho delta sigma C (S n') c p0 G HT) as Xc.
        pose proof (face_stage_sat a delta sigma C HIn Ok) as HaC.
        destruct (proj2 (proj2 (id_left_tube_stab _ (face_mgu C 0) HaC (dscons y s))) c Xc) as (cf' & P' & E').
        assert (Hsc : sat_conj (dscons y s) C) by exact (proj1 (sat_conj_iff _ _) Hc1).
        assert (Ey : dsubst (dscons y s) (face_mgu C 0) = y)
          by exact (face_mgu_factor C (dscons y s) (dvar 0) Ok Hsc).
        assert (EQ : forall i, dsubst (dscons y s) (face_stage C sigma i) = dcomp s sigma i).
        { intros i; unfold face_stage, dcomp; rewrite dsubst_comp; apply dsubst_ext; intros j.
          exact (face_mgu_factor C (dscons y s) (dvar (S j)) Ok Hsc). }
        apply FIN.
        -- refine (proj1 (Semantics.sat_ext _ _ _ _) (Semantics.sat_mono _ (dscons y s) a HaC)).
           intros n; unfold dcomp at 1 3; rewrite dsubst_comp; apply dsubst_ext; intros j; apply EQ.
        -- exists cf'; split; [| apply E', Sd, Hc2].
           rewrite (Er r'); fold y.
           refine (cidp_rrel _ _ _ _ P'); intros m0; unfold comp_shift, vshift.
           eapply rrel_trans; [apply ctube_stage, G |].
           rewrite dsubst_dcomp, Ey, dsubst_id.
           refine (ctube_seq t rho delta _ _ y m0 G _ _ _ (seq_refl dvar)).
           intros i; unfold dcomp at 1; rewrite <- EQ; apply dsubst_ext; intros j; unfold dcomp; apply dsubst_id.
Qed.

End IdLeft.
