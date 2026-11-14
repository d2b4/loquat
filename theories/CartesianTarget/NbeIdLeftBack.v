(** Where the cofibration of the pair a composition at an identity type
    reads holds, conversely, in C5's completeness model. Where the
    composition at [TId A a0 a1] reads at a stage [σ] a pair, its
    cofibration holds at [s] if, at [s ∘ σ], the composition's base
    along a trivial direction, or its tube at the target on the
    cofibration otherwise, reads a pair whose cofibration holds at the
    identity stage ([id_left_back]); with NbeIdLeft.v's [id_left_at],
    exactly then ([id_left_iff]). By cases at [σ]: along a trivial
    direction the base's pair persists with its cofibration shifted
    ([id_back_base]); on the cofibration the tube's ([id_tube_later],
    [id_back_tube]), and where the direction becomes trivial the tube at
    the target is the tube at the source, whose pair is the base's; and
    otherwise the pair's cofibration is [vidcof]'s, satisfied at [s]
    along a trivial direction where the base's cofibration holds
    ([vidcof_base]) and at a consistent clause of the cofibration where
    the tube's does ([vidcof_clause]), a clause [s] satisfies existing
    where the cofibration holds at [s ∘ σ]. Part (I3d) of C5's Norm
    (docs/plans/c5-norm.md), its first half.

    Source: Written here, following C5's NbeIdLeft.v, whose cases it
    takes backwards.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeIdHead NbeComId NbeStageCases NbeKanIcomPrem NbeShiftSumId NbeKanIdLaws NbeIdLeft.

(** * The cofibration [vidcof] reads, from its disjuncts *)

Lemma vidcof_base s r r' Cs T cb : dsubst s r = dsubst s r' -> Semantics.sat s cb ->
  Semantics.sat s (vidcof r r' Cs T cb).
Proof.
  intros H1 H2; unfold vidcof; induction Cs as [| C Cs IH]; cbn [fold_right].
  - split; assumption.
  - destruct (clause_ok C); [| exact IH].
    destruct (T (dcomp dvar (face_mgu C))); try exact IH; right; exact IH.
Qed.

Lemma vidcof_clause s r r' Cs T cb C c p : In C Cs -> clause_ok C = true ->
  T (dcomp dvar (face_mgu C)) = RIdPair c p ->
  Semantics.sat (dscons (dsubst s r') s) (conj C) -> Semantics.sat (dscons (dsubst s r') s) c ->
  Semantics.sat s (vidcof r r' Cs T cb).
Proof.
  intros HIn Ok HT H1 H2.
  assert (E : forall x, Semantics.sat s (csubst (dscons r' dvar) x) <->
                        Semantics.sat (dscons (dsubst s r') s) x).
  { intros x; rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros [| n]; reflexivity. }
  unfold vidcof; induction Cs as [| C' Cs IH]; [destruct HIn |]; cbn [fold_right].
  destruct HIn as [<- | HIn].
  - rewrite Ok, HT; left; split; apply E; assumption.
  - specialize (IH HIn); destruct (clause_ok C'); [| exact IH].
    destruct (T (dcomp dvar (face_mgu C'))); try exact IH; right; exact IH.
Qed.

(** * Where the pair's cofibration holds, conversely *)

Section IdBack.

Variables (l : nat) (A X' : ty) (a0 a1 : tm) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta : stage).
(** The premises of the Kan predicate at the identity type. *)
Hypotheses (G : cereg rho)
  (P : ckan_prem l (TId A a0 a1) X' rho rho' delta r r1 r' r1' a a' t t' b b').

Let L := ceval (com (TId A a0 a1) r r' a t b) rho delta.
Let Wc := ceval b rho delta.

(** A cofibration substituted by [τ] holds at the identity stage only
    where it holds at [τ]. *)
Lemma id_back_sat tau cf : Semantics.sat dvar (csubst tau cf) -> Semantics.sat tau cf.
Proof.
  intros H; apply Semantics.sat_csubst in H; refine (proj1 (Semantics.sat_ext _ _ _ _) H).
  intros n; apply dsubst_id.
Qed.

(** The base's pair at [σ] holds at [s] where its pair at [s ∘ σ] holds
    at the identity stage ... *)
Lemma id_back_base sigma s cb cf : cidp (comp_shift sigma Wc) cb ->
  cidp (comp_shift (dcomp s sigma) Wc) cf -> Semantics.sat dvar cf -> Semantics.sat s cb.
Proof.
  intros Xb X S.
  assert (RW : creg Wc) by apply creg_eval, G.
  destruct (proj2 (proj2 (id_left_base l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta G P sigma s)) cb Xb)
    as (cf2 & X2 & E2).
  pose proof (cidp_shift_comp s sigma Wc cf2 RW X2) as X3.
  rewrite (cidp_unique _ (proj1 (creg_shift _ _ RW)) _ _ X3 X) in E2.
  apply id_back_sat, E2, S.
Qed.

(** A tube's pair on the cofibration persists to every later stage, its
    cofibration shifted ... *)
Lemma id_tube_later sigma s y ct : Semantics.sat (dcomp sigma delta) a ->
  cidp (ctube t rho delta sigma y) ct ->
  exists cf, cidp (ctube t rho delta (dcomp s sigma) (dsubst s y)) cf /\
    forall x, Semantics.sat x cf <-> Semantics.sat x (csubst s ct).
Proof.
  intros Ha Xt.
  destruct (proj2 (proj2 (id_left_tube_stab l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta G P sigma y Ha s))
    ct Xt) as (cf2 & X2 & E2).
  exists cf2; split; [| exact E2].
  refine (cidp_rrel _ _ _ _ X2); intros m.
  eapply rrel_trans; [apply ctube_stage, G |].
  rewrite (dsubst_seq _ _ y (dcomp_id_l s)).
  exact (ctube_seq t rho delta _ _ _ m G (dcomp_seq _ _ _ _ (dcomp_id_l s) (seq_refl sigma)) _ _ (seq_refl dvar)).
Qed.

(** ... so it holds at [s] where the tube's pair at [s ∘ σ] holds at the
    identity stage. *)
Lemma id_back_tube sigma s y ct cf : Semantics.sat (dcomp sigma delta) a ->
  cidp (ctube t rho delta sigma y) ct ->
  cidp (ctube t rho delta (dcomp s sigma) (dsubst s y)) cf -> Semantics.sat dvar cf -> Semantics.sat s ct.
Proof.
  intros Ha Xt X S.
  destruct (id_tube_later sigma s y ct Ha Xt) as (cf2 & X3 & E2).
  assert (M : cmono (ctube t rho delta (dcomp s sigma) (dsubst s y))).
  { destruct P as (_ & _ & _ & _ & _ & PT & _).
    pose proof (proj1 (sat_later_iff s sigma delta a) (Semantics.sat_mono _ s _ Ha)) as Hs.
    destruct (cper_reg _ _ _ _ _ (PT _ (dsubst s y) Hs)) as (R1 & _); exact (proj1 R1). }
  rewrite (cidp_unique _ M _ _ X3 X) in E2.
  apply id_back_sat, E2, S.
Qed.

(** A reading that is a pair. *)
Lemma is_ridpair_inv v : is_ridpair v = true -> exists c p, v = RIdPair c p.
Proof. destruct v; try discriminate; intros _; eauto. Qed.

(** Where the composition reads at [σ] a pair, its cofibration holds at
    [s] where, at [s ∘ σ], the composition's base along a trivial
    direction, or its tube at the target on the cofibration otherwise,
    reads a pair whose cofibration holds at the identity stage: the
    converse of NbeIdLeft.v's [id_left_at]. *)
Lemma id_left_back sigma s cf : cidp (comp_shift sigma L) cf ->
  (dsubst (dcomp (dcomp s sigma) delta) r = dsubst (dcomp (dcomp s sigma) delta) r' /\
   exists cf', cidp (comp_shift (dcomp s sigma) Wc) cf' /\ Semantics.sat dvar cf') \/
  (dsubst (dcomp (dcomp s sigma) delta) r <> dsubst (dcomp (dcomp s sigma) delta) r' /\
   Semantics.sat (dcomp (dcomp s sigma) delta) a /\
   exists cf', cidp (ctube t rho delta (dcomp s sigma) (dsubst (dcomp (dcomp s sigma) delta) r')) cf' /\
     Semantics.sat dvar cf') ->
  Semantics.sat s cf.
Proof.
  intros X0 H.
  assert (RL : creg L) by apply creg_eval, G.
  assert (Er : forall x, dsubst (dcomp (dcomp s sigma) delta) x = dsubst s (dsubst (dcomp sigma delta) x))
    by (intros x; apply dsubst_dcomp2).
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Hr.
  - (* the base *)
    pose proof (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id L sigma RL))
                  (rcof_com_id_base A a0 a1 r r' a t b rho delta sigma G Hr)) as R1.
    destruct (proj1 (cid_heads_rcof _ _ R1) cf X0) as (cb & Xb & Ib).
    apply Ib; apply dim_eqb_spec in Hr.
    destruct H as [(_ & cf' & X & Sx) | (Ne & _)]; [exact (id_back_base sigma s cb cf' Xb X Sx) |].
    rewrite !Er, Hr in Ne; contradiction.
  - destruct (decide nil (csubst (dcomp sigma delta) a)) eqn:Ha.
    + (* the tube at the target *)
      set (y := dsubst (dcomp sigma delta) r').
      pose proof (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id L sigma RL))
                    (id_left_read_tube A a0 a1 r r' a t b rho delta G sigma Hr Ha)) as R1.
      destruct (proj1 (cid_heads_rcof _ _ R1) cf X0) as (ct & Xt & It).
      apply It.
      pose proof (proj1 (decide_csat _ _) Ha) as Hs.
      rewrite (Er r') in H; fold y in H.
      destruct H as [(Hr2 & cf' & X & Sx) | (_ & _ & cf' & X & Sx)]; [| exact (id_back_tube sigma s y ct cf' Hs Xt X Sx)].
      (* along a direction trivial at [s ∘ σ], the tube at the target
         is the tube at the source, whose pair is the base's *)
      pose proof (proj1 (sat_later_iff s sigma delta a) (Semantics.sat_mono _ s _ Hs)) as Hs2.
      destruct (id_tube_later sigma s y ct Hs Xt) as (cf2 & X3 & E3).
      assert (Ey : dsubst s y = dsubst (dcomp (dcomp s sigma) delta) r) by exact (eq_sym Hr2).
      rewrite Ey in X3.
      destruct (id_left_tube_base l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta G P _ cf2 Hs2 X3)
        as (cf3 & X4 & I3).
      assert (RW : creg Wc) by apply creg_eval, G.
      rewrite (cidp_unique _ (proj1 (creg_shift _ _ RW)) _ _ X4 X) in I3.
      apply id_back_sat, E3, I3, Sx.
    + (* the pair [vcom_id] reads *)
      destruct X0 as (m & p & Hm).
      pose proof (rcof_trans _ _ _ (rcof_sym _ _ (rcof_shift_id L sigma RL))
                    (rcof_com_id_off A a0 a1 r r' a t b rho delta sigma G Hr Ha)) as R2.
      destruct (proj1 R2 m) as (m' & Hle); rewrite Hm in Hle.
      destruct (ridpair_head_le rle_order _ _ _ Hle) as (p' & Eg); cbv beta in Eg.
      destruct (vcom_id_ridpair_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Eg) as (n' & cb & q & -> & Hw & HC & ->).
      assert (Xb : cidp (comp_shift sigma Wc) cb) by (exists (S n'), q; exact Hw).
      rewrite !Er in H.
      destruct H as [(Hr2 & cf' & X & Sx) | (_ & Ha2 & cf' & X & Sx)].
      * apply vidcof_base; [exact Hr2 | exact (id_back_base sigma s cb cf' Xb X Sx)].
      * set (y := dsubst s (dsubst (dcomp sigma delta) r')) in *.
        assert (Hsa : Semantics.sat s (csubst (dcomp sigma delta) a))
          by (apply Semantics.sat_csubst; exact (proj2 (sat_later_iff s sigma delta a) Ha2)).
        destruct (clauses_hit _ s y Ha Hsa) as (C & HIn & Ok & Hsc).
        unfold clauses_forall in HC; rewrite forallb_forall in HC.
        pose proof (HC C HIn) as HC1; rewrite Ok in HC1.
        destruct (is_ridpair_inv _ HC1) as (c & p0 & HT).
        pose proof (tube_clause_cidp_inv t rho delta sigma C (S n') c p0 G HT) as Xc.
        pose proof (face_stage_sat a delta sigma C HIn Ok) as HaC.
        assert (Ey : dsubst (dscons y s) (face_mgu C 0) = y)
          by exact (face_mgu_factor C (dscons y s) (dvar 0) Ok Hsc).
        assert (EQ : forall i, dsubst (dscons y s) (face_stage C sigma i) = dcomp s sigma i).
        { intros i; unfold face_stage, dcomp; rewrite dsubst_comp; apply dsubst_ext; intros j.
          exact (face_mgu_factor C (dscons y s) (dvar (S j)) Ok Hsc). }
        assert (Xs : cidp (ctube t rho delta (dcomp (dscons y s) (face_stage C sigma))
                             (dsubst (dscons y s) (face_mgu C 0))) cf').
        { rewrite Ey; refine (cidp_rrel _ _ _ _ X); intros m0.
          refine (ctube_seq t rho delta _ _ y m0 G _ _ _ (seq_refl dvar)).
          intros i; symmetry; exact (EQ i). }
        pose proof (id_back_tube _ (dscons y s) _ c cf' HaC Xc Xs Sx) as S1.
        exact (vidcof_clause s _ _ _ _ cb C c p0 HIn Ok HT (proj2 (sat_conj_iff _ _) Hsc) S1).
Qed.

(** So the cofibration of a pair the composition reads at [σ] is
    satisfied at [s] exactly where its base or its tube at the target
    reads at [s ∘ σ] a pair whose cofibration holds at the identity
    stage. *)
Theorem id_left_iff sigma s cf : cidp (comp_shift sigma L) cf ->
  Semantics.sat s cf <->
  (dsubst (dcomp (dcomp s sigma) delta) r = dsubst (dcomp (dcomp s sigma) delta) r' /\
   exists cf', cidp (comp_shift (dcomp s sigma) Wc) cf' /\ Semantics.sat dvar cf') \/
  (dsubst (dcomp (dcomp s sigma) delta) r <> dsubst (dcomp (dcomp s sigma) delta) r' /\
   Semantics.sat (dcomp (dcomp s sigma) delta) a /\
   exists cf', cidp (ctube t rho delta (dcomp s sigma) (dsubst (dcomp (dcomp s sigma) delta) r')) cf' /\
     Semantics.sat dvar cf').
Proof.
  intros X; split; [exact (id_left_at l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta G P sigma s cf X)
                   | exact (id_left_back sigma s cf X)].
Qed.

End IdBack.
