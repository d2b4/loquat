(** A composition at an identity type keeps the heads it reads, in C5's
    completeness model. Where the base of a composition at
    [TId A a0 a1] and its tube on the cofibration are related at the
    identity type, as the Kan predicate's premises give them
    ([ckan_prem]), every stage of the composition is [cstab]
    ([cstab_com_id]): it reads no injection ([stab_id_no_part]), a pair
    it reads at a stage it reads at every later stage
    ([stab_pair_later]), and the later pair's cofibration holds exactly
    where the first's shift does, since NbeIdLeftBack.v's [id_left_iff]
    says where each holds by what the base or the tube at the target
    reads at the same later stage ([id_end]). At each stage the
    composition reads its base along a trivial direction, its tube at
    the target on the cofibration, and otherwise [vcom_id], which reads
    a pair only where the base and the tube at every consistent clause
    do (NbeComId.v); their pairs persist since they are related at the
    identity type, and the tube's at a stage that stays off the
    cofibration by NbeKanIdLaws.v's [tube_pair_later]. Part (I3d) of
    C5's Norm (docs/plans/c5-norm.md), its second half.

    Source: Written here, following C5's NbeSumStab.v, whose cases it
    takes for pairs in place of injections.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeComId NbeStageCases NbeKanIcomPrem NbeShiftSumId NbeKanIdLaws NbeIdLeft NbeIdLeftBack NbeComSum NbeCperStat NbeRegularRead NbeRbSum.

(** * No injection at an identity type *)

(** A monotone computation reading a pair, or a neutral, at the
    identity stage reads no injection there. *)
Lemma cidp_no_part bp c cf m : cmono c -> cidp c cf -> is_rpart bp (c m dvar) = false.
Proof.
  intros Mc (m' & p & H); destruct (is_rpart bp (c m dvar)) eqn:Q; [exfalso | reflexivity].
  pose proof (rle_rpart bp _ _ (Mc m (max m m') (Nat.le_max_l _ _) dvar) Q) as Q'.
  pose proof (Mc m' (max m m') (Nat.le_max_r _ _) dvar) as L'; rewrite H in L'.
  destruct (ridpair_head_le rle_order _ _ _ L') as (p' & E); rewrite E in Q'; destruct bp; discriminate.
Qed.

Lemma cneut_no_part bp c e m : cmono c -> cneut c e -> is_rpart bp (c m dvar) = false.
Proof.
  intros Mc (m' & A & rho & delta & H); destruct (is_rpart bp (c m dvar)) eqn:Q; [exfalso | reflexivity].
  pose proof (rle_rpart bp _ _ (Mc m (max m m') (Nat.le_max_l _ _) dvar) Q) as Q'.
  pose proof (Mc m' (max m m') (Nat.le_max_r _ _) dvar) as L'; rewrite H in L'.
  destruct (rle_ne_inv _ _ _ _ _ L') as (rho' & delta' & E & _); rewrite E in Q'; destruct bp; discriminate.
Qed.

(** A computation related at an identity type reads no injection. *)
Lemma cper_id_no_part bp A a0 a1 E D c c' m : cereg E -> cper (TId A a0 a1) E D c c' ->
  is_rpart bp (c m dvar) = false.
Proof.
  intros G0 H; destruct (cper_reg _ _ _ _ _ H) as (Rc & _).
  pose proof (comp_eq_ren_id_dvar c Rc) as Ec.
  assert (Mu : cmono (cren (fun n => n) (comp_shift dvar c))) by apply creg_ren, creg_shift, Rc.
  destruct (is_rpart bp (c m dvar)) eqn:Q; [exfalso | reflexivity].
  pose proof (rle_rpart bp _ _ (proj2 (Ec m dvar)) Q) as Q'.
  destruct (proj1 (cper_id_elim _ _ _ _ _ _ _ G0 H) (fun n => n) dvar)
    as (_ & _ & [(cf1 & _ & Y1 & _) | (e & N1 & _)]).
  - rewrite (cidp_no_part bp _ _ m Mu Y1) in Q'; discriminate.
  - rewrite (cneut_no_part bp _ _ m Mu (cneut_id_cneut _ _ N1)) in Q'; discriminate.
Qed.

(** [vcom_id] reads no injection. *)
Lemma vcom_id_rpart bp n A a0 a1 rho d r r' a T w :
  is_rpart bp (vcom_id n A a0 a1 rho d r r' a T w) = false.
Proof.
  destruct n as [| n]; [destruct bp; reflexivity |]; cbn [vcom_id].
  destruct (w dvar); try (destruct bp; reflexivity);
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; destruct bp; reflexivity.
Qed.

(** * Pairs read at a stage *)

Lemma rcof_ridpair f g : rcof f g -> (exists m, is_ridpair (f m) = true) -> exists m, is_ridpair (g m) = true.
Proof. intros (F & _) (m & H); destruct (F m) as (m' & L); exists m'; exact (is_ridpair_le rle_order _ _ L H). Qed.

Lemma ridpair_cidp c : (exists m, is_ridpair (c m dvar) = true) -> exists cf, cidp c cf.
Proof. intros (m & H); destruct (is_ridpair_inv _ H) as (cf & p & E); exists cf, m, p; exact E. Qed.

Lemma cidp_stage c sigma : creg c ->
  (exists cf, cidp (comp_shift sigma c) cf) <-> exists m, is_ridpair (c m sigma) = true.
Proof.
  intros Rc; split.
  - intros (cf & m & p & H); exists m.
    rewrite (is_ridpair_rrel _ _ ((proj2 Rc) m _ _ (seq_sym _ _ (dcomp_id_l sigma)))).
    change (c m (dcomp dvar sigma)) with (comp_shift sigma c m dvar); rewrite H; reflexivity.
  - intros (m & H).
    rewrite (is_ridpair_rrel _ _ ((proj2 Rc) m _ _ (seq_sym _ _ (dcomp_id_l sigma)))) in H.
    destruct (is_ridpair_inv _ H) as (cf & p & E); exists cf, m, p; exact E.
Qed.

(** * The heads of a composition at an identity type persist *)

Section Stab.

Variables (l : nat) (A X' : ty) (a0 a1 : tm) (r r1 r' r1' : dim) (a a' : cof) (t t' b b' : tm)
  (rho rho' : cenv) (delta : stage).
(** The premises of the Kan predicate at the identity type. *)
Hypotheses (G : cereg rho)
  (P : ckan_prem l (TId A a0 a1) X' rho rho' delta r r1 r' r1' a a' t t' b b').

Let L := ceval (com (TId A a0 a1) r r' a t b) rho delta.
Let Wc := ceval b rho delta.

(** No injection is read, since none of the readings it is cofinal
    with is one. *)
Lemma stab_id_no_part bp sigma m : is_rpart bp (L m sigma) = false.
Proof.
  destruct (is_rpart bp (L m sigma)) eqn:Q; [exfalso | reflexivity].
  destruct P as (_ & _ & _ & _ & PB & PT & _).
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Hr.
  - destruct (rcof_com_id_base A a0 a1 r r' a t b rho delta sigma G Hr) as (F & _).
    destruct (F m) as (m' & Le); pose proof (rle_rpart bp _ _ Le Q) as Q'; cbv beta in Q'.
    rewrite (cper_id_no_part bp _ _ _ _ _ _ _ m' (cereg_shift _ _ G) (cper_shift _ _ _ _ _ sigma G PB)) in Q'.
    discriminate.
  - destruct (decide nil (csubst (dcomp sigma delta) a)) eqn:Ha.
    + destruct (id_left_read_tube A a0 a1 r r' a t b rho delta G sigma Hr Ha) as (F & _).
      destruct (F m) as (m' & Le); pose proof (rle_rpart bp _ _ Le Q) as Q'; cbv beta in Q'.
      rewrite (cper_id_no_part bp _ _ _ _ _ _ _ m' (cereg_shift _ _ G) (PT sigma _ (proj1 (decide_csat _ _) Ha))) in Q'.
      discriminate.
    + destruct (rcof_com_id_off A a0 a1 r r' a t b rho delta sigma G Hr Ha) as (F & _).
      destruct (F m) as (m' & Le); pose proof (rle_rpart bp _ _ Le Q) as Q'; cbv beta in Q'.
      rewrite vcom_id_rpart in Q'; discriminate.
Qed.

(** The composition reads a pair at a stage where, in the case the
    stage falls in, what it reads there does. *)
Lemma stab_id_finish tau :
  (dim_eqb (dsubst (dcomp tau delta) r) (dsubst (dcomp tau delta) r') = true ->
   exists cf, cidp (comp_shift tau Wc) cf) ->
  (dim_eqb (dsubst (dcomp tau delta) r) (dsubst (dcomp tau delta) r') = false ->
   decide nil (csubst (dcomp tau delta) a) = true ->
   exists cf, cidp (ctube t rho delta tau (dsubst (dcomp tau delta) r')) cf) ->
  (dim_eqb (dsubst (dcomp tau delta) r) (dsubst (dcomp tau delta) r') = false ->
   decide nil (csubst (dcomp tau delta) a) = false ->
   (exists cb, cidp (comp_shift tau Wc) cb) /\
   forall C, In C (stuck_clauses (csubst (dcomp tau delta) a)) -> clause_ok C = true ->
     exists cf, cidp (ctube t rho delta (face_stage C tau) (face_mgu C 0)) cf) ->
  exists m, is_ridpair (L m tau) = true.
Proof.
  intros H1 H2 H3.
  assert (Hc : forall c cf, cidp c cf -> exists m, is_ridpair (c m dvar) = true)
    by (intros c cf (m & p & E); exists m; rewrite E; reflexivity).
  destruct (dim_eqb (dsubst (dcomp tau delta) r) (dsubst (dcomp tau delta) r')) eqn:Hr.
  - apply (rcof_ridpair _ _ (rcof_sym _ _ (rcof_com_id_base A a0 a1 r r' a t b rho delta tau G Hr))).
    destruct (H1 eq_refl) as (cf & X); exact (Hc _ _ X).
  - destruct (decide nil (csubst (dcomp tau delta) a)) eqn:Ha.
    + apply (rcof_ridpair _ _ (rcof_sym _ _ (id_left_read_tube A a0 a1 r r' a t b rho delta G tau Hr Ha))).
      destruct (H2 eq_refl eq_refl) as (cf & X); exact (Hc _ _ X).
    + destruct (H3 eq_refl eq_refl) as ((cb & Xb) & HC).
      destruct (com_id_pair_fuel a t b rho delta tau G cb Xb) as (M & p & Hw & HT).
      { intros C HIn Ok; destruct (HC C HIn Ok) as (cf & X).
        exact (tube_clause_ridpair t rho delta tau C cf G X). }
      apply (rcof_ridpair _ _ (rcof_sym _ _ (rcof_com_id_pair A a0 a1 r r' a t b rho delta tau G M cb p Hr Ha Hw HT))).
      exists 0; reflexivity.
Qed.

(** A pair read at a stage is read at every later stage: along a
    trivial direction from the base, on the cofibration from the tube
    at the target, and otherwise from the base and the tube at the
    clauses, at the later stage by cases on it. *)
Lemma stab_pair_later sigma s : (exists m, is_ridpair (L m sigma) = true) ->
  exists m, is_ridpair (L m (dcomp s sigma)) = true.
Proof.
  intros H0.
  assert (RW : creg Wc) by apply creg_eval, G.
  assert (RL : creg L) by apply creg_eval, G.
  assert (BP : forall cb, cidp (comp_shift sigma Wc) cb -> exists cf, cidp (comp_shift (dcomp s sigma) Wc) cf).
  { intros cb Xb; destruct (proj2 (proj2 (id_left_base l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta G P sigma s)) cb Xb)
      as (cf2 & X2 & _).
    exists cf2; exact (cidp_shift_comp s sigma Wc cf2 RW X2). }
  assert (Er : forall x, dsubst (dcomp (dcomp s sigma) delta) x = dsubst s (dsubst (dcomp sigma delta) x))
    by (intros x; apply dsubst_dcomp2).
  assert (Hr' : dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = true ->
     dim_eqb (dsubst (dcomp (dcomp s sigma) delta) r) (dsubst (dcomp (dcomp s sigma) delta) r') = true).
  { intros E; apply dim_eqb_spec in E; apply dim_eqb_spec; rewrite !Er, E; reflexivity. }
  assert (Ha' : decide nil (csubst (dcomp sigma delta) a) = true ->
     Semantics.sat (dcomp (dcomp s sigma) delta) a).
  { intros E; apply (proj1 (sat_later_iff s sigma delta a)), decide_csat, decide_dcomp, E. }
  pose proof (id_left_tube_stab l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta G P) as St.
  destruct (dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r')) eqn:Hr.
  - (* the base *)
    destruct (ridpair_cidp (comp_shift sigma Wc) (rcof_ridpair _ _ (rcof_com_id_base A a0 a1 r r' a t b rho delta sigma G Hr) H0))
      as (cb & Xb).
    apply stab_id_finish; [intros _; exact (BP cb Xb) | intros F; rewrite (Hr' eq_refl) in F; discriminate
      | intros F; rewrite (Hr' eq_refl) in F; discriminate].
  - destruct (decide nil (csubst (dcomp sigma delta) a)) eqn:Ha.
    + (* the tube at the target *)
      set (y := dsubst (dcomp sigma delta) r').
      pose proof (proj1 (decide_csat _ _) Ha) as Hs.
      destruct (rcof_ridpair _ _ (id_left_read_tube A a0 a1 r r' a t b rho delta G sigma Hr Ha) H0) as (m & Hm).
      destruct (is_ridpair_inv _ Hm) as (ct & p & Ect).
      destruct (id_tube_later l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta G P sigma s y ct Hs
                  (ex_intro _ m (ex_intro _ p Ect))) as (cf2 & X2 & _).
      pose proof (Ha' eq_refl) as Hs'.
      assert (Ey : dsubst s y = dsubst (dcomp (dcomp s sigma) delta) r') by exact (eq_sym (Er r')).
      apply stab_id_finish.
      * intros Hr2; apply dim_eqb_spec in Hr2.
        rewrite Ey, <- Hr2 in X2.
        destruct (id_left_tube_base l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta G P _ cf2 Hs' X2)
          as (cf3 & X3 & _).
        exists cf3; exact X3.
      * intros _ _; rewrite <- Ey; exists cf2; exact X2.
      * intros _ F; apply (proj2 (decide_csat _ _)) in Hs'; rewrite Hs' in F; discriminate.
    + destruct (rcof_ridpair _ _ (rcof_com_id_off A a0 a1 r r' a t b rho delta sigma G Hr Ha) H0) as (m & Hm).
      destruct (is_ridpair_inv _ Hm) as (cf & p & Ecf).
      destruct (vcom_id_ridpair_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Ecf) as (n' & cb & q & -> & Hw & HC & _).
      assert (Xb : cidp (comp_shift sigma Wc) cb) by (exists (S n'), q; exact Hw).
      assert (Na : ~ Semantics.sat (dcomp sigma delta) a)
        by (intros S1; apply (proj2 (decide_csat _ _)) in S1; rewrite S1 in Ha; discriminate).
      assert (HC' : forall C, In C (stuck_clauses (csubst (dcomp sigma delta) a)) -> clause_ok C = true ->
        exists cf, cidp (ctube t rho delta (face_stage C sigma) (face_mgu C 0)) cf).
      { intros C HIn Ok; unfold clauses_forall in HC; rewrite forallb_forall in HC.
        pose proof (HC C HIn) as HC1; rewrite Ok in HC1.
        destruct (is_ridpair_inv _ HC1) as (c & p0 & HT).
        exists c; exact (tube_clause_cidp_inv t rho delta sigma C (S n') c p0 G HT). }
      apply stab_id_finish.
      * intros _; exact (BP cb Xb).
      * intros _ Ha2; exact (tube_pair_later a t rho delta G St sigma Na HC' s _ (proj1 (decide_csat _ _) Ha2)).
      * intros _ _; split; [exact (BP cb Xb) |].
        intros C HIn Ok; exact (tube_clauses_pair_later a t rho delta G St sigma Na HC' s C HIn Ok).
Qed.

(** * The pair's cofibration at a later stage *)

(** What NbeIdLeftBack.v's [id_left_iff] asks of a stage [τ]: the base
    along a trivial direction, or the tube at the target on the
    cofibration, reads a pair whose cofibration holds at the identity
    stage. *)
Definition id_end (tau : stage) : Prop :=
  (dsubst (dcomp tau delta) r = dsubst (dcomp tau delta) r' /\
   exists cf', cidp (comp_shift tau (ceval b rho delta)) cf' /\ Semantics.sat dvar cf') \/
  (dsubst (dcomp tau delta) r <> dsubst (dcomp tau delta) r' /\
   Semantics.sat (dcomp tau delta) a /\
   exists cf', cidp (ctube t rho delta tau (dsubst (dcomp tau delta) r')) cf' /\ Semantics.sat dvar cf').

(** It asks the same of stages that agree. *)
Lemma id_end_seq tau tau' : seq tau tau' -> id_end tau -> id_end tau'.
Proof.
  intros Q H.
  assert (RW : creg Wc) by apply creg_eval, G.
  assert (Qd : seq (dcomp tau delta) (dcomp tau' delta)) by exact (dcomp_seq _ _ _ _ Q (seq_refl delta)).
  assert (Eq : forall x, dsubst (dcomp tau delta) x = dsubst (dcomp tau' delta) x)
    by (intros x; exact (dsubst_seq _ _ x Qd)).
  unfold id_end; rewrite <- !Eq.
  destruct H as [(E & cf & X & S1) | (E & Ha & cf & X & S1)]; [left | right].
  - split; [exact E |]; exists cf; split; [| exact S1].
    refine (cidp_rrel _ _ _ _ X); intros m.
    exact ((proj2 RW) m _ _ (dcomp_seq _ _ _ _ (seq_refl dvar) Q)).
  - split; [exact E | split; [exact (proj1 (Semantics.sat_ext _ _ _ Qd) Ha) |]].
    exists cf; split; [| exact S1].
    refine (cidp_rrel _ _ _ _ X); intros m.
    exact (ctube_seq t rho delta tau tau' _ m G Q _ _ (seq_refl dvar)).
Qed.

(** The cofibration of a pair read at [σ] holds at [s] exactly where
    [id_end] holds at [s ∘ σ]. *)
Lemma id_end_iff sigma s cf : cidp (comp_shift sigma L) cf -> Semantics.sat s cf <-> id_end (dcomp s sigma).
Proof. exact (id_left_iff l A X' a0 a1 r r1 r' r1' a a' t t' b b' rho rho' delta G P sigma s cf). Qed.

(** So the composition keeps its heads at every stage: it reads no
    injection, and a pair it reads persists, its cofibration
    shifted. *)
Theorem cstab_com_id sigma : cstab (comp_shift sigma L).
Proof.
  assert (RL : creg L) by apply creg_eval, G.
  intros s; split; [| split].
  - intros (m & Hm); exfalso.
    pose proof (stab_id_no_part true (dcomp dvar sigma) m) as N; cbn [is_rpart spart] in N.
    change (comp_shift sigma L m dvar) with (L m (dcomp dvar sigma)) in Hm; rewrite Hm in N; discriminate.
  - intros (m & Hm); exfalso.
    pose proof (stab_id_no_part false (dcomp dvar sigma) m) as N; cbn [is_rpart spart] in N.
    change (comp_shift sigma L m dvar) with (L m (dcomp dvar sigma)) in Hm; rewrite Hm in N; discriminate.
  - intros cf X.
    destruct (proj2 (cidp_stage _ _ RL) (stab_pair_later sigma s (proj1 (cidp_stage _ _ RL) (ex_intro _ cf X))))
      as (cf' & Y').
    exists cf'; split.
    + apply (cidp_ext _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp s sigma L RL))), Y'.
    + intros x; rewrite (id_end_iff _ x cf' Y'), Semantics.sat_csubst, (id_end_iff _ (dcomp x s) cf X).
      split; apply id_end_seq; [apply seq_sym |]; apply (dcomp_assoc_seq _ _ _ _ (seq_refl _)).
Qed.

End Stab.
